import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part049

open IntermediateField

namespace Tree322
open Set Polynomial
open scoped unitInterval
variable {k M : Type} [Field k] [Field M] [Algebra k M] [Algebra k (RatFunc M)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tree_above [CharZero k]
    (ht : ∀ a:k, algebraMap k (RatFunc M) a = RatFunc.C (algebraMap k M a))
    {P : Fin 4 → M[X]} (hp : climbs P) (hthin : Thin k M) :
    Nonempty (UpTree (Space k (emb ∘ P))) := by
  let o : Space k (emb ∘ P) := ⟨degV P,degV_point_of_eq ht hp⟩
  have hpt (x : Space k (emb ∘ P)) (t : I) : IsPoint k (emb ∘ P) (runRay P x.val t) := by
    rw [runRay]
    split
    · exact o.property
    · exact pushR_point ht hp x.property (rad_nonneg t)
  let γ (x : Space k (emb ∘ P)) : Path x o := {
    toFun := fun t => ⟨runRay P x.val t, hpt x t⟩
    continuous_toFun := (continuous_runRay hp x.property).subtype_mk _
    source' := Subtype.ext (by
      change runRay P x.val 0 = x.val
      rw [runRay, ite_eq_right zero_ne_one]
      simpa [rad] using pushR_zero hp x.property)
    target' := Subtype.ext (by simp [runRay, o]) }
  refine rays_upTree o γ ?_ ?_
  · intro x r s
    apply Subtype.ext
    change runRay P (runRay P x.val r) s = runRay P x.val (max r s)
    have hr1 : r ≤ 1 := r.property.2
    have hs1 : s ≤ 1 := s.property.2
    by_cases hs : s = 1
    · subst s
      rw [max_eq_right hr1]
      simp [runRay]
    by_cases hr : r = 1
    · subst r
      rw [max_eq_left hs1]
      simp [runRay, hs, pushR_of_no_up P (degV_no_up P)]
    have hm : max r s ≠ 1 := ne_of_lt (max_lt (lt_of_le_of_ne hr1 hr) (lt_of_le_of_ne hs1 hs))
    simp only [runRay, ite_eq_right hr, ite_eq_right hs, ite_eq_right hm,
      pushR_comp ht x.property (rad_nonneg r) (rad_nonneg s), rad_max hr hs]
  · intro x r hx ho
    have hr : r ≠ 1 := fun h => ho (h.symm ▸ (γ x).target)
    have eq (z : Space k (emb ∘ P)) :
        (γ z r).val = pushR P z.val (rad r) := by
      change runRay P z.val r = _
      rw [runRay, ite_eq_right hr]
    obtain ⟨U, hu, hxu, hc, hy⟩ := pushR_cut ht hp hthin x (rad_nonneg r)
      (fun he => hx (Subtype.ext (he.trans (eq x).symm)))
      (fun he => ho (Subtype.ext ((eq x).trans he)))
    refine ⟨U,hu,hxu,?_,?_⟩
    · intro y hym
      rcases hc y hym with h | h
      · exact Or.inr h
      · exact Or.inl (Subtype.ext (h.trans (eq x).symm))
    · intro y hym
      exact ⟨r, Subtype.ext ((eq y).trans ((hy y hym).trans (eq x).symm))⟩
end Tree322
namespace Tree322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem spaceAut_recurrent {C K : Type} [Field C] [Field K] [Algebra C K]
    (x : Fin 4 → K) (g : K ≃+* K) (hfix : ∀ i, g (x i) = x i)
    (hbase : ∀ a, g a ∈ Set.range (algebraMap C K) ↔ a ∈ Set.range (algebraMap C K))
    (hfin : ∀ a, (Set.range (fun n : ℕ => g^[n] a)).Finite) :
    ∀ v : Space C x, ∀ U : Set (Space C x), IsOpen U → v ∈ U →
      ∃ n : ℕ, 0 < n ∧ (spaceAut C x g hfix hbase)^[n] v ∈ U := by
  intro v U hU hv
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hV v.val hv
  let F (n : ℕ) (a : ↥I) := g^[n] a.val
  let t (a : ↥I) := Set.range (fun n : ℕ => g^[n] a.val)
  have hf := Set.Finite.pi' (t := t) (fun a => hfin a.val)
  have hF : ∀ j, F j ∈ {w : ↥I → K | ∀ a, w a ∈ t a} := fun j a => ⟨j, rfl⟩
  obtain ⟨m, n, hmn, he⟩ := hf.exists_lt_map_eq_of_forall_mem (f := F) hF
  have hper (a : K) (ha : a ∈ I) : g^[n - m] a = a := by
    apply g.injective.iterate m
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hmn.le]
    exact (congrFun he ⟨a, ha⟩).symm
  have hval (j : ℕ) (a : K) :
      ((spaceAut C x g hfix hbase)^[j] v).val a = v.val (g^[j] a) := by
    induction j generalizing a with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', spaceAut_val, ih, Function.iterate_succ_apply]
  refine ⟨n - m, Nat.sub_pos_of_lt hmn, hsub ?_⟩
  intro a ha
  rw [hval, hper a ha]
  exact (hu a ha).2
end Tree322
namespace Tree322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_finite_normalized_orbit {C K : Type} [Field C] [Field K] [Algebra C K]
    (x : Fin 4 → K) (j : Fin 4) (S : IntermediateField C K)
    (hne : Nonempty (Space S (fun _ : Fin 4 => x j)))
    (hfi : Finite (Space S (fun _ : Fin 4 => x j))) :
    ∃ v : Space C x, Set.Finite {w : Space C x | ∃ g : K ≃+* K,
      (∀ i, g (x i) = x i) ∧ (∀ a, g a ∈ S ↔ a ∈ S) ∧ w.val = v.val ∘ g} := by
  obtain ⟨u⟩ := hne
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun k => u.val (x k)) Finset.univ_nonempty
  obtain ⟨_, hj⟩ := u.property.sat
  have hi : 1 < u.val (x i) :=
    one_lt_two.trans_le (hj.ge.trans (hmax j (Finset.mem_univ _)))
  let e := Real.log 2 / Real.log (u.val (x i))
  have he : 0 < e := div_pos (Real.log_pos one_lt_two) (Real.log_pos hi)
  have hs : u.val (x i) ^ e = 2 :=
    (Real.mul_log_eq_log_iff (zero_lt_one.trans hi) zero_lt_two).mp
      (div_mul_cancel₀ _ (Real.log_pos hi).ne')
  have hv : IsPoint C x (scaleV u.val e) := by
    refine ⟨u.property.law.scale he, ?_, ?_, i, hs⟩
    · intro a ha
      have ht := u.property.triv (algebraMap C S a) ((map_ne_zero (algebraMap C S)).mpr ha)
      change u.val (algebraMap C K a) = 1 at ht
      rw [scaleV, ht, Real.one_rpow]
    · intro k
      have hn : 0 ≤ u.val (x k) := (av u).nonneg _ |>.trans_eq (av_eq u (x k))
      exact (Real.rpow_le_rpow hn (hmax k (Finset.mem_univ _)) he.le).trans_eq hs
  refine ⟨⟨scaleV u.val e, hv⟩, ?_⟩
  let F (t : Space S (fun _ : Fin 4 => x j)) := scaleV t.val e
  have hf : Set.Finite {w : Space C x | w.val ∈ Set.range F} :=
    (Set.finite_range F).preimage Subtype.val_injective.injOn
  apply hf.subset
  rintro w ⟨g, hfix, hS, hw⟩
  have hr (a : K) : a ∈ Set.range (algebraMap S K) ↔ a ∈ S := by
    constructor
    · rintro ⟨b, rfl⟩
      exact b.property
    · exact fun ha => ⟨⟨a, ha⟩, rfl⟩
  have hg : IsPoint S (fun _ : Fin 4 => x j) (u.val ∘ g) :=
    isPoint_comp_aut g (fun _ => hfix j)
      (fun a => (hr (g a)).trans ((hS a).trans (hr a).symm)) u
  exact ⟨⟨u.val ∘ g, hg⟩, hw.symm⟩
end Tree322
namespace Tree322
open IntermediateField
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_transcendental_last {C K : Type} [Field C] [Field K] [Algebra C K]
    (x : Fin 4 → K) (hg : adjoin C (Set.range x) = ⊤)
    (hn : ∃ i, Transcendental C (x i)) :
    ∃ (S : Set K) (_ : S ⊆ Set.range x) (j : Fin 4),
      Transcendental (adjoin C S) (x j) ∧
      FiniteDimensional (adjoin (adjoin C S) {x j}) K := by
  let U := {S : Set K | S ⊆ Set.range x ∧ ∃ i, Transcendental (adjoin C S) (x i)}
  have hfin : U.Finite :=
    (Set.finite_range x).powerset.subset fun _ h ↦ h.1
  have hne : U.Nonempty := by
    obtain ⟨i, hi⟩ := hn
    refine ⟨∅, Set.empty_subset _, i, ?_⟩
    rw [adjoin_empty]
    exact hi.extendScalars _
  obtain ⟨S, ⟨hS, j, hj⟩, hmax⟩ := hfin.exists_maximal hne
  refine ⟨S, hS, j, hj, ?_⟩
  have hout : x j ∉ S := by
    intro h
    exact hj (isAlgebraic_algebraMap (A := K) (⟨x j, subset_adjoin C S h⟩ : adjoin C S))
  let L := adjoin C (S ∪ {x j})
  have halg : ∀ y ∈ Set.range x, IsAlgebraic L y := by
    rintro _ ⟨i, rfl⟩
    by_contra hi
    have hmem : S ∪ {x j} ∈ U :=
      ⟨Set.union_subset hS (Set.singleton_subset_iff.mpr (Set.mem_range_self j)), i, hi⟩
    exact hout (hmax hmem Set.subset_union_left (Or.inr rfl))
  have ht : adjoin L (Set.range x) = ⊤ := adjoin_eq_top_of_adjoin_eq_top C hg
  have hd : FiniteDimensional L (adjoin L (Set.range x)) :=
    finiteDimensional_adjoin (fun y hy ↦ (halg y hy).isIntegral)
  rw [ht] at hd
  change FiniteDimensional ((adjoin (adjoin C S) {x j}).restrictScalars C) K
  rw [adjoin_adjoin_left]
  exact topEquiv.toLinearEquiv.finiteDimensional
end Tree322
namespace Tree322
open Polynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_level {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
    {a : K} (ha : Transcendental k a) [FiniteDimensional (IntermediateField.adjoin k {a}) K] :
    Nonempty (Space k (fun _ : Fin 4 => a)) ∧ Finite (Space k (fun _ : Fin 4 => a)) := by
  let F := IntermediateField.adjoin k {a}
  let x : Fin 4 → F := fun _ => IntermediateField.AdjoinSimple.gen k a
  let e : F →ₐ[k] RatFunc k := (RatFunc.algEquivOfTranscendental a ha).symm.toAlgHom
  let P : Fin 4 → k[X] := fun _ => X
  have hp : climbs P := ⟨0, by simp [P]⟩
  have hx : e ∘ x = emb ∘ P := by
    funext j
    exact (RatFunc.algEquivOfTranscendental_symm_gen a ha).trans RatFunc.algebraMap_X.symm
  have hu : IsPoint k (e ∘ x) (degV P) := by
    rw [hx]
    exact degV_point P hp
  let u := res x e ⟨degV P, hu⟩
  let i := IsScalarTower.toAlgHom k F K
  have h := covering (k := k) (L := K) x
  obtain ⟨v, _⟩ := h.onto u
  refine ⟨⟨v⟩, Finite.of_finite_univ ?_⟩
  refine (h.fin (res x i v)).subset ?_
  intro w _
  change res x i w = res x i v
  exact Subtype.ext (funext fun y => chart_point_eq w v y.val y.property)
end Tree322
namespace Tree322
open Set Polynomial
variable {C F K : Type} [Field C] [Field F] [Field K] [Algebra F K] [Algebra C K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem alg_iterate_finite [Algebra.IsAlgebraic F K] (g : K ≃ₐ[F] K) (a : K) :
    (range (fun n : ℕ => g.toRingEquiv^[n] a)).Finite := by
  classical
  obtain ⟨p,hp,he⟩ := (Algebra.IsAlgebraic.isAlgebraic a : IsAlgebraic F a)
  apply (p.aroots K).toFinset.finite_toSet.subset
  rintro _ ⟨n,rfl⟩
  rw [Finset.mem_coe,Multiset.mem_toFinset,mem_aroots]
  refine ⟨hp,?_⟩
  change aeval (g.toRingEquiv^[n] a) p = 0
  induction n with
  | zero => exact he
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change aeval (g.toAlgHom (g.toRingEquiv^[n] a)) p = 0
    rw [aeval_algHom_apply,ih,map_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem aut_mem_adjoin {x : Fin 4 → K} (g : K ≃ₐ[F] K)
    (hfix : ∀ i, g (x i) = x i)
    (hc : ∀ a, g a ∈ range (algebraMap C K) ↔ a ∈ range (algebraMap C K))
    {S : Set K} (hs : S ⊆ range x) (a : K) (ha : a ∈ IntermediateField.adjoin C S) :
    g a ∈ IntermediateField.adjoin C S := by
  induction ha using IntermediateField.adjoin_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := hs ha
    rw [hfix]
    exact IntermediateField.subset_adjoin C S ha
  | algebraMap a =>
    obtain ⟨b,hb⟩ := (hc _).mpr ⟨a,rfl⟩
    rw [← hb]
    exact IntermediateField.algebraMap_mem _ _
  | add x y _ _ h k => rw [map_add]; exact add_mem h k
  | inv x _ h => rw [map_inv₀]; exact inv_mem h
  | mul x y _ _ h k => rw [map_mul]; exact mul_mem h k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fixed_in_space [CharZero C] [Algebra.IsAlgebraic F K] (x : Fin 4 → K)
    (hg : IntermediateField.adjoin C (range x) = ⊤) (hn : ∃ i, Transcendental C (x i))
    (hfix : ∀ (g : K ≃ₐ[F] K) i, g (x i) = x i)
    (hc : ∀ (g : K ≃ₐ[F] K) a, g a ∈ range (algebraMap C K) ↔ a ∈ range (algebraMap C K))
    {X : Type} [TopologicalSpace X] [T2Space X] (T : UpTree X)
    {f : X → Space C x} (hf : Covering f) :
    ∃ v : Space C x, ∀ (g : K ≃ₐ[F] K) a, av v (g a) = av v a := by
  let act (g : K ≃ₐ[F] K) := spaceAut C x g.toRingEquiv (hfix g) (hc g)
  let A : Motion (Space C x) := {
    G := range act
    ident := ⟨AlgEquiv.refl,by ext v a; rfl⟩
    mul := by
      rintro _ _ ⟨g,rfl⟩ ⟨h,rfl⟩
      exact ⟨h.trans g,by ext v a; rfl⟩
    inv := by
      rintro _ ⟨g,rfl⟩
      exact ⟨g.symm,by ext v a; rfl⟩
    recurrent := by
      rintro _ ⟨g,rfl⟩
      exact spaceAut_recurrent x g.toRingEquiv (hfix g) (hc g) (alg_iterate_finite g) }
  obtain ⟨S,hs,j,hj,hfd⟩ := exists_transcendental_last x hg hn
  let _ := hfd
  obtain ⟨hne,hfi⟩ := finite_level hj
  obtain ⟨v,hv⟩ := exists_finite_normalized_orbit x j (IntermediateField.adjoin C S) hne hfi
  have hf' : Set.Finite {w | ∃ e ∈ A.G, e v = w} := by
    apply hv.subset
    rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
    refine ⟨g.toRingEquiv,hfix g,fun a => ⟨?_,aut_mem_adjoin g (hfix g) (hc g) hs a⟩,rfl⟩
    intro ha
    simpa using aut_mem_adjoin g.symm (hfix _) (hc _) hs (g a) ha
  obtain ⟨w,hw⟩ := tree_fixed T hf A v hf'
  refine ⟨w,fun g a => ?_⟩
  rw [av_eq, av_eq]
  exact congrArg (fun y : Space C x => y.val a) (hw (act g) ⟨g,rfl⟩)
end Tree322
namespace Desc322
section
variable {C K : Type} [Field C] [Field K] [Algebra C K]
variable {ι : Type} [Fintype ι]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tensorFree_clear (z : ι → RatFunc C) (d : RatFunc C) (hd : d ≠ 0)
    (p : ι → Polynomial C)
    (hp : ∀ j, algebraMap (Polynomial C) (RatFunc C) (p j) = d * z j)
    (a : ι → C) :
    (∑ j, Polynomial.C (a j) * p j) = 0 ↔ (∑ j, a j • z j) = 0 := by
  rw [← (RatFunc.algebraMap_injective C).eq_iff, map_zero, map_sum]
  simp only [map_mul, RatFunc.algebraMap_C, hp, RatFunc.smul_eq_C_mul]
  simp_rw [mul_left_comm _ d]
  rw [← Finset.mul_sum, mul_eq_zero, or_iff_right hd]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tensorFree_project (p : ι → Polynomial C) (a : ι → K)
    (h : (∑ j, Polynomial.C (a j) * (p j).map (algebraMap C K)) = 0)
    (f : Module.Dual C K) :
    (∑ j, Polynomial.C (f (a j)) * p j) = 0 := by
  have hf (u : K) (v : C) : f (u * algebraMap C K v) = f u * v := by
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  ext n
  have hn := congrArg (fun q : Polynomial K => q.coeff n) h
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_map,
    Polynomial.coeff_zero] at hn ⊢
  simpa only [map_sum, hf, map_zero] using congrArg f hn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tensorFree_independent (g : RatFunc C →+* RatFunc K)
    (hg : ∀ p : Polynomial C, g (algebraMap (Polynomial C) (RatFunc C) p) =
      algebraMap (Polynomial K) (RatFunc K) (p.map (algebraMap C K)))
    (z : ι → RatFunc C) (hz : LinearIndependent C z) :
    LinearIndependent K (g ∘ z) := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Polynomial C)) z
  let b := algebraMap (Polynomial C) (RatFunc C) d.val
  have hb : b ≠ 0 := RatFunc.algebraMap_ne_zero (nonZeroDivisors.ne_zero d.prop)
  have hclear (j : ι) : ∃ q : Polynomial C,
      algebraMap (Polynomial C) (RatFunc C) q = b * z j := by
    obtain ⟨q, hq⟩ := hd j
    exact ⟨q, hq.trans (Algebra.smul_def d.val (z j))⟩
  choose p hp using hclear
  have hp' (j : ι) : algebraMap (Polynomial K) (RatFunc K)
      ((p j).map (algebraMap C K)) = g b * (g ∘ z) j := by
    rw [← hg, hp, map_mul, Function.comp_apply]
  refine Fintype.linearIndependent_iff.mpr fun a ha i =>
    (Module.forall_dual_apply_eq_zero_iff C (a i)).mp fun f => ?_
  have h := (tensorFree_clear (g ∘ z) (g b) ((map_ne_zero g).mpr hb)
    (fun j => (p j).map (algebraMap C K)) hp' a).mpr ha
  have hf := (tensorFree_clear z b hb p hp (fun j => f (a j))).mp
    (tensorFree_project p a h f)
  exact Fintype.linearIndependent_iff.mp hz _ hf i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tensorFree_lift (C K : Type) [Field C] [Field K] [Algebra C K] :
    ∃ g : RatFunc C →+* RatFunc K,
      ∀ p : Polynomial C, g (algebraMap (Polynomial C) (RatFunc C) p) =
        algebraMap (Polynomial K) (RatFunc K) (p.map (algebraMap C K)) := by
  let u := (algebraMap (Polynomial K) (RatFunc K)).comp
    (Polynomial.mapRingHom (algebraMap C K))
  have hu : Function.Injective u :=
    (RatFunc.algebraMap_injective K).comp
      (Polynomial.map_injective _ (algebraMap C K).injective)
  exact ⟨IsFractionRing.lift hu, fun p => IsFractionRing.lift_algebraMap hu p⟩
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tensorFree_algebraic {L K T : Type} [Field L] [Field K] [Field T]
    [Algebra L K] [Algebra K T] [Algebra L T] [IsScalarTower L K T] [IsAlgClosed K]
    (w : Fin 3 → T) (hw : LinearIndependent K w) (α β γ : T)
    (hα : IsAlgebraic L α) (hβ : IsAlgebraic L β) (hγ : IsAlgebraic L γ)
    (h : α * w 0 + β * w 1 + γ * w 2 = 0) :
    α = 0 ∧ β = 0 ∧ γ = 0 := by
  have liftCoeff (x : T) (hx : IsAlgebraic L x) : ∃ k : K, algebraMap K T k = x :=
    hx.isIntegral.mem_range_algebraMap_of_minpoly_splits (IsAlgClosed.splits _)
  obtain ⟨a, rfl⟩ := liftCoeff α hα
  obtain ⟨b, rfl⟩ := liftCoeff β hβ
  obtain ⟨c, rfl⟩ := liftCoeff γ hγ
  have hz := Fintype.linearIndependent_iff.mp hw ![a,b,c] (by
    simpa [Fin.sum_univ_three, Algebra.smul_def] using h)
  have ha : a = 0 := hz 0
  have hb : b = 0 := hz 1
  have hc : c = 0 := hz 2
  simp [ha, hb, hc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scalarExtension {D C R L : Type} [Field D] [Field C] [Field R] [Field L]
    [Algebra D C] [Algebra C R] [Algebra.IsAlgebraic D C]
    (φ : D →+* L) (t : R) (ht : Transcendental C t)
    (hg : IntermediateField.adjoin C {t} = ⊤)
    (z : Fin 3 → R) (hz : LinearIndependent C z) :
    ∃ (T : Type) (_ : Field T) (_ : Algebra L T) (i : R →+* T),
      (∀ a : D, i (algebraMap C R (algebraMap D C a)) = algebraMap L T (φ a)) ∧
      ∀ α β γ : T, IsAlgebraic L α → IsAlgebraic L β → IsAlgebraic L γ →
        α * i (z 0) + β * i (z 1) + γ * i (z 2) = 0 →
          α = 0 ∧ β = 0 ∧ γ = 0 := by
  let K := AlgebraicClosure L
  let : Algebra D K := ((algebraMap L K).comp φ).toAlgebra
  let j : C →ₐ[D] K := IsAlgClosed.lift
  let : Algebra C K := j.toRingHom.toAlgebra
  let e : R ≃ₐ[C] RatFunc C :=
    ((RatFunc.algEquivOfTranscendental t ht).trans
      ((IntermediateField.equivOfEq hg).trans IntermediateField.topEquiv)).symm
  obtain ⟨g, hg'⟩ := tensorFree_lift C K
  let i := g.comp e.toRingEquiv.toRingHom
  refine ⟨RatFunc K, inferInstance, inferInstance, i, ?_, ?_⟩
  · intro a
    change g (e (algebraMap C R (algebraMap D C a))) = _
    rw [e.commutes]
    have hconst (x : C) : g (algebraMap C (RatFunc C) x) =
        algebraMap K (RatFunc K) (j x) := by
      have h := hg' (Polynomial.C x)
      rw [Polynomial.map_C] at h
      exact h
    rw [hconst, j.commutes]
    exact (IsScalarTower.algebraMap_apply L K (RatFunc K) (φ a)).symm
  · have hze : LinearIndependent C (e ∘ z) :=
      hz.map' e.toLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
    exact tensorFree_algebraic (g ∘ e ∘ z) (tensorFree_independent g hg' _ hze)
end Desc322
namespace Desc322
section ConicSlope
variable {L R : Type} [Field L] [Field R] [Algebra L R]
open Polynomial in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conicSlopeCoeffs (b f c : L) (s : R) (hs : Transcendental L s)
    (h : algebraMap L R b + algebraMap L R f * s + algebraMap L R c * s ^ 2 = 0) :
    b = 0 ∧ f = 0 ∧ c = 0 := by
  have hp : C b + C f * X + C c * X ^ 2 = (0 : L[X]) :=
    (transcendental_iff.mp hs) _ (by simpa using h)
  have hc (n : ℕ) := congrArg (fun P : L[X] => P.coeff n) hp
  refine ⟨?_, ?_, ?_⟩
  · simpa [coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow] using hc 0
  · simpa [coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow] using hc 1
  · simpa [coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow] using hc 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conicSlopeDiff (a b c d e f Q T u s : R)
    (hu : u ≠ 0)
    (he : a + b * Q ^ 2 + c * T ^ 2 + d * Q + e * T + f * Q * T = 0)
    (hq : a + b * (Q + u) ^ 2 + c * (T + s * u) ^ 2 + d * (Q + u) +
      e * (T + s * u) + f * (Q + u) * (T + s * u) = 0) :
    u * (b + f * s + c * s ^ 2) =
      -(b * (Q + Q) + c * (T + T) * s + d + e * s + f * (T + Q * s)) := by
  apply eq_neg_of_add_eq_zero_left
  apply (mul_eq_zero.mp (show u * _ = 0 from ?_)).resolve_left hu
  linear_combination hq - he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conicSlopeAffine (Y Z : R)
    (hz : ∀ α β γ : R, IsAlgebraic L α → IsAlgebraic L β → IsAlgebraic L γ →
      α + β * Y + γ * Z = 0 → α = 0 ∧ β = 0 ∧ γ = 0)
    (a b c d e f q r : L)
    (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0)
    (he : a + b * q ^ 2 + c * r ^ 2 + d * q + e * r + f * q * r = 0)
    (hq : algebraMap L R a + algebraMap L R b * Y ^ 2 + algebraMap L R c * Z ^ 2 +
      algebraMap L R d * Y + algebraMap L R e * Z + algebraMap L R f * Y * Z = 0) :
    ∃ s : R, Transcendental L s ∧ Y ∈ IntermediateField.adjoin L {s} ∧
      Z ∈ IntermediateField.adjoin L {s} := by
  let ι := algebraMap L R
  let u := Y - ι q
  let s := (Z - ι r) / u
  let A := algebraicClosure L R
  have hu : u ≠ 0 := by
    intro h
    have hQ : IsAlgebraic L (-(ι q)) :=
      mem_algebraicClosure_iff.mp (A.neg_mem (A.algebraMap_mem q))
    apply one_ne_zero (α := R)
    exact (hz _ _ _ hQ isAlgebraic_one isAlgebraic_zero (by
      change Y - ι q = 0 at h
      linear_combination h)).2.1
  have hsZ : s * u = Z - ι r := div_mul_cancel₀ _ hu
  have hy : Y = ι q + u := by unfold u; ring
  have hz' : Z = ι r + s * u := by rw [hsZ]; ring
  have hs : Transcendental L s := by
    intro hs'
    have hsa : s ∈ A := mem_algebraicClosure_iff.mpr hs'
    have hα : IsAlgebraic L (s * ι q - ι r) :=
      mem_algebraicClosure_iff.mp
        (A.sub_mem (A.mul_mem hsa (A.algebraMap_mem q)) (A.algebraMap_mem r))
    have hβ : IsAlgebraic L (-s) := mem_algebraicClosure_iff.mp (A.neg_mem hsa)
    apply one_ne_zero (α := R)
    exact (hz _ _ _ hα hβ isAlgebraic_one (by
      rw [hy, hz']
      ring)).2.2
  have hD : ι b + ι f * s + ι c * s ^ 2 ≠ 0 := by
    intro h
    obtain ⟨hb, hf, hc⟩ := conicSlopeCoeffs b f c s hs h
    have hlin : ι a + ι d * Y + ι e * Z = 0 := by
      simpa [hb, hc, hf, ι] using hq
    obtain ⟨ha, hd, he'⟩ := hz _ _ _ (isAlgebraic_algebraMap a)
      (isAlgebraic_algebraMap d) (isAlgebraic_algebraMap e) hlin
    have ha0 : a = 0 := (algebraMap L R).injective (by simpa using ha)
    have hd0 : d = 0 := (algebraMap L R).injective (by simpa using hd)
    have he0 : e = 0 := (algebraMap L R).injective (by simpa using he')
    simp [ha0, hb, hc, hd0, he0, hf] at hn
  let K := IntermediateField.adjoin L ({s} : Set R)
  have hsK : s ∈ K := IntermediateField.mem_adjoin_simple_self L s
  have hK (w : L) : ι w ∈ K := K.algebraMap_mem w
  have huK : u ∈ K := by
    have he' : ι a + ι b * ι q ^ 2 + ι c * ι r ^ 2 + ι d * ι q + ι e * ι r +
        ι f * ι q * ι r = 0 := by
      simpa only [map_add, map_mul, map_pow, map_zero] using congrArg ι he
    rw [hy, hz'] at hq
    have h := conicSlopeDiff (ι a) (ι b) (ι c) (ι d) (ι e) (ι f) (ι q) (ι r) u s hu he' hq
    rw [(eq_div_iff hD).mpr h]
    exact K.div_mem (K.neg_mem (K.add_mem (K.add_mem (K.add_mem (K.add_mem
      (K.mul_mem (hK b) (K.add_mem (hK q) (hK q)))
      (K.mul_mem (K.mul_mem (hK c) (K.add_mem (hK r) (hK r))) hsK))
      (hK d)) (K.mul_mem (hK e) hsK)) (K.mul_mem (hK f)
      (K.add_mem (hK r) (K.mul_mem (hK q) hsK)))))
      (K.add_mem (K.add_mem (hK b) (K.mul_mem (hK f) hsK)) (K.mul_mem (hK c) (pow_mem hsK 2)))
  exact ⟨s, hs, hy.symm ▸ K.add_mem (hK q) huK,
    hz'.symm ▸ K.add_mem (hK r) (K.mul_mem hsK huK)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conicSlopeNormalize (a b c d e f x y z : R)
    (hx : x ≠ 0)
    (h : a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + d * x * y + e * x * z + f * y * z = 0) :
    a + b * (y / x) ^ 2 + c * (z / x) ^ 2 + d * (y / x) + e * (z / x) +
      f * (y / x) * (z / x) = 0 := by
  field_simp
  linear_combination h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conicSlopeChart (x y z : R)
    (hz : ∀ α β γ : R, IsAlgebraic L α → IsAlgebraic L β → IsAlgebraic L γ →
      α * x + β * y + γ * z = 0 → α = 0 ∧ β = 0 ∧ γ = 0)
    (a b c d e f p q r : L)
    (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0)
    (hp : p ≠ 0)
    (he : a * p ^ 2 + b * q ^ 2 + c * r ^ 2 + d * p * q + e * p * r + f * q * r = 0)
    (hq : algebraMap L R a * x ^ 2 + algebraMap L R b * y ^ 2 + algebraMap L R c * z ^ 2 +
      algebraMap L R d * x * y + algebraMap L R e * x * z + algebraMap L R f * y * z = 0) :
    ∃ s : R, Transcendental L s ∧ x ≠ 0 ∧ x / x ∈ IntermediateField.adjoin L {s} ∧
      y / x ∈ IntermediateField.adjoin L {s} ∧ z / x ∈ IntermediateField.adjoin L {s} := by
  have hx : x ≠ 0 := by
    intro h
    exact one_ne_zero (hz 1 0 0 isAlgebraic_one isAlgebraic_zero isAlgebraic_zero
      (by simp [h])).1
  have hz' : ∀ α β γ : R, IsAlgebraic L α → IsAlgebraic L β → IsAlgebraic L γ →
      α + β * (y / x) + γ * (z / x) = 0 → α = 0 ∧ β = 0 ∧ γ = 0 := by
    intro α β γ ha hb hc h
    apply hz α β γ ha hb hc
    field_simp at h
    linear_combination h
  obtain ⟨s, hs, hy, hw⟩ := conicSlopeAffine (y / x) (z / x) hz' a b c d e f (q / p) (r / p)
    hn (conicSlopeNormalize _ _ _ _ _ _ _ _ _ hp he) (conicSlopeNormalize _ _ _ _ _ _ _ _ _ hx hq)
  exact ⟨s, hs, hx, by rw [div_self hx]; exact one_mem _, hy, hw⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conicSlopeBack (z : Fin 3 → R) (x : R) (hx : x ≠ 0) (K : IntermediateField L R)
    (h₀ : z 0 / x ∈ K) (h₁ : z 1 / x ∈ K) (h₂ : z 2 / x ∈ K) :
    ∀ i, z i / z 0 ∈ K := by
  intro i
  rw [← div_div_div_cancel_right₀ hx]
  apply K.div_mem _ h₀
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conicSlope (z : Fin 3 → R)
    (hzAC : ∀ α β γ : R, IsAlgebraic L α → IsAlgebraic L β → IsAlgebraic L γ →
      α * z 0 + β * z 1 + γ * z 2 = 0 → α = 0 ∧ β = 0 ∧ γ = 0)
    (a b c d e f p q r : L)
    (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0)
    (hp : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0)
    (he : a * p ^ 2 + b * q ^ 2 + c * r ^ 2 + d * p * q + e * p * r + f * q * r = 0)
    (hq : algebraMap L R a * (z 0) ^ 2 + algebraMap L R b * (z 1) ^ 2 +
      algebraMap L R c * (z 2) ^ 2 + algebraMap L R d * z 0 * z 1 +
      algebraMap L R e * z 0 * z 2 + algebraMap L R f * z 1 * z 2 = 0) :
    ∃ s : R, Transcendental L s ∧ ∀ i, z i / z 0 ∈ IntermediateField.adjoin L {s} := by
  rcases hp with hp | hq' | hr
  · obtain ⟨s, hs, hx, h₀, h₁, h₂⟩ :=
      conicSlopeChart (z 0) (z 1) (z 2) hzAC a b c d e f p q r hn hp he hq
    exact ⟨s, hs, conicSlopeBack z (z 0) hx _ h₀ h₁ h₂⟩
  · have hz' : ∀ α β γ : R, IsAlgebraic L α → IsAlgebraic L β → IsAlgebraic L γ →
        α * z 1 + β * z 0 + γ * z 2 = 0 → α = 0 ∧ β = 0 ∧ γ = 0 := by
      intro α β γ ha hb hc h
      obtain ⟨h₁, h₂, h₃⟩ := hzAC β α γ hb ha hc (by linear_combination h)
      exact ⟨h₂, h₁, h₃⟩
    obtain ⟨s, hs, hx, h₁, h₀, h₂⟩ :=
      conicSlopeChart (z 1) (z 0) (z 2) hz' b a c d f e q p r
        (by simpa only [or_assoc, or_left_comm, or_comm] using hn) hq'
        (by linear_combination he) (by linear_combination hq)
    exact ⟨s, hs, conicSlopeBack z (z 1) hx _ h₀ h₁ h₂⟩
  · have hz' : ∀ α β γ : R, IsAlgebraic L α → IsAlgebraic L β → IsAlgebraic L γ →
        α * z 2 + β * z 0 + γ * z 1 = 0 → α = 0 ∧ β = 0 ∧ γ = 0 := by
      intro α β γ ha hb hc h
      obtain ⟨h₁, h₂, h₃⟩ := hzAC β γ α hb hc ha (by linear_combination h)
      exact ⟨h₃, h₁, h₂⟩
    obtain ⟨s, hs, hx, h₂, h₀, h₁⟩ :=
      conicSlopeChart (z 2) (z 0) (z 1) hz' c a b e f d r p q
        (by simpa only [or_assoc, or_left_comm, or_comm] using hn) hr
        (by linear_combination he) (by linear_combination hq)
    exact ⟨s, hs, conicSlopeBack z (z 2) hx _ h₀ h₁ h₂⟩
end ConicSlope
end Desc322
namespace Geo322
open Polynomial in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem QuarticFree.adjoin_transcendental
    {L R : Type} [Field L] [Field R] [Algebra L R] [CharZero L]
    (h : QuarticFree L) {s : R} (hs : Transcendental L s)
    (y : Fin 4 → R) (hm : ∀ i, y i ∈ IntermediateField.adjoin L {s})
    (hy : (∑ i, y i ^ 4) = 0) : ∀ i, y i = 0 := by
  have hf : ∀ i, ∃ p q : L[X], aeval s q ≠ 0 ∧ aeval s p = y i * aeval s q := by
    intro i
    obtain ⟨p, q, he⟩ := (IntermediateField.mem_adjoin_simple_iff L (y i)).mp (hm i)
    by_cases hq : aeval s q = 0
    · rw [hq, div_zero] at he
      exact ⟨0, 1, by simp, by simp [he]⟩
    · exact ⟨p, q, hq, ((eq_div_iff hq).mp he).symm⟩
  choose p q hq hp using hf
  let d : R := aeval s (∏ i, q i)
  have hd : d ≠ 0 := by
    unfold d
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hq i
  let z : Fin 4 → L[X] := fun i => p i * ∏ j ∈ Finset.univ.erase i, q j
  have hz (i : Fin 4) : aeval s (z i) = y i * d := by
    unfold z d
    rw [map_mul, hp i, mul_assoc, ← map_mul,
      Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hpoly : (∑ i, z i ^ 4) = 0 := by
    apply (transcendental_iff.mp hs)
    simp only [map_sum, map_pow, hz, mul_pow, ← Finset.sum_mul, hy, zero_mul]
  intro i
  have hi : z i = 0 := by
    apply Polynomial.funext
    intro x
    rw [eval_zero]
    apply h (fun j => (z j).eval x) _ i
    simpa only [eval_finsetSum, eval_pow, eval_zero] using
      congrArg (Polynomial.eval x) hpoly
  apply (mul_eq_zero.mp _).resolve_right hd
  rw [← hz, hi, map_zero]
end Geo322
namespace Desc322
open scoped Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem quad_dependent_of_span {C R : Type} [Field C] [Field R] [Algebra C R]
    (z : Fin 3 → R) (f t : R) (hz : LinearIndependent C z)
    (h : ∀ i, z i ∈ Submodule.span C ({f, t * f, t ^ 2 * f} : Set R)) :
    ¬LinearIndependent C
      (![z 0 ^ 2, z 1 ^ 2, z 2 ^ 2, z 0 * z 1, z 0 * z 2, z 1 * z 2] : Fin 6 → R) := by
  clear hz
  let s : Set R := {f, t * f, t ^ 2 * f}
  let w : Fin 5 → R := fun i => t ^ (i : ℕ) * f ^ 2
  have hs (x : R) (hx : x ∈ s) : ∃ i : ℕ, i ≤ 2 ∧ x = t ^ i * f := by
    simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by decide, by simp⟩
    · exact ⟨1, by decide, by simp⟩
    · exact ⟨2, le_rfl, rfl⟩
  have hm : Submodule.span C s * Submodule.span C s ≤
      Submodule.span C (Set.range w) := by
    rw [Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨i, hi, rfl⟩ := hs x hx
    obtain ⟨j, hj, rfl⟩ := hs y hy
    refine ⟨⟨i + j, by omega⟩, ?_⟩
    change t ^ (i + j) * f ^ 2 = t ^ i * f * (t ^ j * f)
    rw [pow_add, sq, mul_mul_mul_comm (t ^ i) (t ^ j) f f]
  have hp (i j : Fin 3) : z i * z j ∈ Submodule.span C (Set.range w) :=
    hm (Submodule.mul_mem_mul (h i) (h j))
  have hq (i : Fin 3) : z i ^ 2 ∈ Submodule.span C (Set.range w) := by
    rw [sq]
    exact hp i i
  intro hv
  have hle := (linearIndependent_iff_card_le_finrank_span.mp hv)
  have hsub : Set.range
      (![z 0 ^ 2, z 1 ^ 2, z 2 ^ 2, z 0 * z 1, z 0 * z 2, z 1 * z 2] : Fin 6 → R) ⊆
      Submodule.span C (Set.range w) := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [hq 0, hq 1, hq 2, hp 0 1, hp 0 2, hp 1 2]
  have := Module.Finite.span_of_finite C (Set.finite_range w)
  have hdim := hle.trans ((Submodule.finrank_mono (Submodule.span_le.mpr hsub)).trans
    (finrank_range_le_card w))
  norm_num at hdim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem quad_relation_of_dependent {C R : Type} [Field C] [Field R] [Algebra C R]
    (z : Fin 3 → R)
    (h : ¬LinearIndependent C
      (![z 0 ^ 2, z 1 ^ 2, z 2 ^ 2, z 0 * z 1, z 0 * z 2, z 1 * z 2] : Fin 6 → R)) :
    ∃ a b c d e g : C,
      (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ g ≠ 0) ∧
      algebraMap C R a * (z 0) ^ 2 + algebraMap C R b * (z 1) ^ 2 +
      algebraMap C R c * (z 2) ^ 2 + algebraMap C R d * z 0 * z 1 +
      algebraMap C R e * z 0 * z 2 + algebraMap C R g * z 1 * z 2 = 0 := by
  obtain ⟨u, hu, hn⟩ := Fintype.not_linearIndependent_iff.mp h
  refine ⟨u 0, u 1, u 2, u 3, u 4, u 5, ?_, ?_⟩
  · simpa [Fin.exists_fin_succ] using hn
  · simpa [Fin.sum_univ_succ, Algebra.smul_def, add_assoc, mul_assoc] using hu
end Desc322
namespace Desc322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem quartic_of_quad_dependent {D C R : Type} [Field D] [Field C] [Field R]
    [Algebra D C] [Algebra C R] [Algebra D R] [IsScalarTower D C R]
    [Algebra.IsAlgebraic D C] (hs : Geo322.Safe D)
    (t : R) (ht : Transcendental C t) (hg : IntermediateField.adjoin C {t} = ⊤)
    (z : Fin 3 → R) (hz : LinearIndependent C z)
    (hd : ¬LinearIndependent D
      (![z 0 ^ 2, z 1 ^ 2, z 2 ^ 2, z 0 * z 1, z 0 * z 2, z 1 * z 2] : Fin 6 → R))
    (y : Fin 4 → R)
    (hm : ∀ k, y k ∈ IntermediateField.adjoin D (Set.range (fun j => z j / z 0)))
    (hy : (∑ k, y k ^ 4) = 0) : ∀ k, y k = 0 := by
  obtain ⟨L, _, _, φ, hL, hsplit⟩ := hs
  obtain ⟨T, _, _, i, hi, hAC⟩ := scalarExtension φ t ht hg z hz
  have hic (a : D) : i (algebraMap D R a) = algebraMap L T (φ a) := by
    rw [IsScalarTower.algebraMap_apply D C R, hi]
  obtain ⟨a, b, c, d, e, f, hn, hq⟩ := quad_relation_of_dependent z hd
  obtain ⟨p, q, r, hp, he⟩ := hsplit a b c d e f
  have hn' : φ a ≠ 0 ∨ φ b ≠ 0 ∨ φ c ≠ 0 ∨ φ d ≠ 0 ∨ φ e ≠ 0 ∨ φ f ≠ 0 := by
    simpa only [ne_eq, map_eq_zero_iff φ φ.injective] using hn
  have hq' := congrArg i hq
  simp only [map_add, map_mul, map_pow, hic, map_zero] at hq'
  obtain ⟨s, hs', hz'⟩ := conicSlope (i ∘ z) hAC
    (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) p q r hn' hp he hq'
  let K := IntermediateField.adjoin L ({s} : Set T)
  have hm' (k : Fin 4) : i (y k) ∈ K := by
    refine IntermediateField.adjoin_induction D (motive := fun x _ => i x ∈ K)
      ?_ ?_ ?_ ?_ ?_ (hm k)
    · rintro _ ⟨j, rfl⟩
      rw [map_div₀]
      exact hz' j
    · intro x
      rw [hic]
      exact K.algebraMap_mem (φ x)
    · intro x u _ _ hx hu
      rw [map_add]
      exact K.add_mem hx hu
    · intro x _ hx
      rw [map_inv₀]
      exact K.inv_mem hx
    · intro x u _ _ hx hu
      rw [map_mul]
      exact K.mul_mem hx hu
  have hy' : (∑ k, i (y k) ^ 4) = 0 := by
    simpa only [map_sum, map_pow, map_zero] using congrArg i hy
  intro k
  exact (map_eq_zero_iff i i.injective).mp
    (hL.adjoin_transcendental hs' (i ∘ y) hm' hy' k)
end Desc322
namespace Desc322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fixed_coord {C R G I : Type} [Field C] [Field R] [Algebra C R]
    (σ : G → R ≃+* R) (τ : G → C ≃+* C)
    (hc : ∀ g c, σ g (algebraMap C R c) = algebraMap C R (τ g c))
    (b : Module.Basis I C R) (hb : ∀ g i, σ g (b i) = b i)
    (g : G) (i : I) (r : R) :
    b.coord i (σ g r) = τ g (b.coord i r) := by
  classical
  refine Submodule.span_induction
    (p := fun t _ => b.coord i (σ g t) = τ g (b.coord i t)) ?_ ?_ ?_ ?_ (b.mem_span r)
  · rintro _ ⟨j, rfl⟩
    rw [hb, b.coord_apply, b.repr_self_apply]
    split <;> simp
  · simp
  · intro s t _ _ hs ht
    rw [map_add, map_add, hs, ht, map_add, map_add]
  · intro c t _ ht
    have h : σ g (c • t) = τ g c • σ g t := by
      rw [Algebra.smul_def, map_mul, hc, Algebra.smul_def]
    rw [h, map_smul, ht, map_smul, smul_eq_mul, smul_eq_mul, map_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fixed_basis {C R G ι : Type} [Field C] [Field R] [Algebra C R]
    (σ : G → R ≃+* R) (τ : G → C ≃+* C)
    (hc : ∀ g c, σ g (algebraMap C R c) = algebraMap C R (τ g c))
    {x : ι → R} (hx : ∀ g i, σ g (x i) = x i)
    (hspan : Submodule.span C (Set.range x) = ⊤)
    (W : Submodule C R) (hW : Module.finrank C W = 3) [FiniteDimensional C W]
    (hst : ∀ g r, r ∈ W → σ g r ∈ W) :
    ∃ z : Fin 3 → R, LinearIndependent C z ∧ Submodule.span C (Set.range z) = W ∧
      ∀ g i, σ g (z i) = z i := by
  classical
  obtain ⟨I, u, _, hu, liu⟩ := exists_linearIndependent' C x
  let b := Module.Basis.mk liu (hu.trans hspan).ge
  have hb (g : G) (i : I) : σ g (b i) = b i := by
    rw [show b i = x (u i) from Module.Basis.mk_apply _ _ i]
    exact hx g (u i)
  let f : I → Module.Dual C W := fun i => (b.coord i).comp W.subtype
  have hf : Submodule.span C (Set.range f) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro w hw
    have hn : ¬ ∀ i, b.coord i (w : R) = 0 :=
      fun h => hw (Subtype.ext (b.forall_coord_eq_zero_iff.mp h))
    obtain ⟨i, hi⟩ := not_forall.mp hn
    exact ⟨f i, ⟨i, rfl⟩, hi⟩
  obtain ⟨J, v, _, hv, liv⟩ := exists_linearIndependent' C f
  let d := Module.Basis.mk liv (hv.trans hf).ge
  let : Fintype J := FiniteDimensional.fintypeBasisIndex d
  let a := d.dualBasis.map (Module.evalEquiv C W).symm
  have ha (g : G) (i : J) : σ g (a i) = (a i : R) := by
    let y : W := ⟨σ g (a i), hst g _ (a i).property⟩
    suffices y = a i from congrArg Subtype.val this
    apply (Module.evalEquiv C W).injective
    apply d.ext
    intro j
    change d j y = d j (a i)
    have hj : d j y = τ g (d j (a i)) := by
      rw [show d j = f (v j) from Module.Basis.mk_apply _ _ j]
      exact fixed_coord σ τ hc b hb g (v j) (a i)
    rw [hj]
    change τ g (d j ((Module.evalEquiv C W).symm (d.dualBasis i))) =
      d j ((Module.evalEquiv C W).symm (d.dualBasis i))
    rw [Module.apply_evalEquiv_symm_apply, d.dualBasis_apply_self]
    split <;> simp
  let e : J ≃ Fin 3 := Fintype.equivFinOfCardEq ((Module.finrank_eq_card_basis a).symm.trans hW)
  let z := a.reindex e
  refine ⟨W.subtype ∘ z, z.linearIndependent.map' W.subtype (Submodule.ker_subtype _), ?_, ?_⟩
  · rw [Set.range_comp, Submodule.span_image, z.span_eq, Submodule.map_subtype_top]
  · intro g i
    change σ g (a.reindex e i) = (a.reindex e i : R)
    rw [Module.Basis.reindex_apply]
    exact ha g (e.symm i)
end Desc322
namespace Desc322
open Polynomial
variable {C R : Type} [Field C] [Field R] [Algebra C R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dcalc_lift (t : R) (ht : Transcendental C t)
    (hg : IntermediateField.adjoin C {t} = ⊤) :
    ∃ φ : R →ₐ[C] TrivSqZeroExt R R, φ t = (t, 1) := by
  let z : TrivSqZeroExt R R := (t, 1)
  let f : C[X] →ₐ[C] TrivSqZeroExt R R := aeval z
  have hu : ∀ q : nonZeroDivisors C[X], IsUnit (f q) := by
    intro q
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]
    change (TrivSqZeroExt.fstHom C R R) (aeval z (q : C[X])) ≠ 0
    rw [← aeval_algHom_apply]
    exact fun h => ht ⟨q, mem_nonZeroDivisors_iff_ne_zero.mp q.property, h⟩
  let ψ : RatFunc C →ₐ[C] TrivSqZeroExt R R := IsLocalization.liftAlgHom hu
  have hx : ψ RatFunc.X = z := by
    rw [← RatFunc.algebraMap_X]
    change IsLocalization.lift (g := f.toRingHom) hu (algebraMap C[X] (RatFunc C) X) = z
    rw [IsLocalization.lift_eq]
    exact aeval_X z
  let e : RatFunc C ≃ₐ[C] R :=
    (RatFunc.algEquivOfTranscendental t ht).trans
      ((IntermediateField.equivOfEq hg).trans IntermediateField.topEquiv)
  have he : e RatFunc.X = t := RatFunc.algEquivOfTranscendental_X t ht
  refine ⟨ψ.comp e.symm.toAlgHom, ?_⟩
  change ψ (e.symm t) = z
  rw [e.symm_apply_eq.mpr he.symm, hx]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dcalc_base (t : R) (ht : Transcendental C t)
    (hg : IntermediateField.adjoin C {t} = ⊤) :
    ∃ D : Derivation C R R, D t = 1 := by
  obtain ⟨φ, hφ⟩ := dcalc_lift t ht hg
  let π := (TrivSqZeroExt.fstHom C R R).comp φ
  have hπt : π t = t := by
    change (φ t).fst = t
    rw [hφ]
    rfl
  have hπ (x : R) : (φ x).fst = x := by
    have hmem : x ∈ IntermediateField.adjoin C {t} := by rw [hg]; trivial
    obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff C x).mp hmem
    change π (aeval t p / aeval t q) = aeval t p / aeval t q
    rw [map_div₀, ← aeval_algHom_apply, ← aeval_algHom_apply, hπt]
  let D : Derivation C R R :=
    { toFun := fun x => (φ x).snd
      map_add' := by intro x y; rw [map_add, TrivSqZeroExt.snd_add]
      map_smul' := by intro c x; simp
      map_one_eq_zero' := by simp
      leibniz' := by
        intro x y
        change (φ (x * y)).snd = x • (φ y).snd + y • (φ x).snd
        rw [map_mul, TrivSqZeroExt.snd_mul, hπ, hπ]
        change x * (φ y).snd + (φ x).snd * y = x * (φ y).snd + y * (φ x).snd
        rw [mul_comm (φ x).snd] }
  exact ⟨D, congrArg TrivSqZeroExt.snd hφ⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dcalc_vanish [CharZero C] (t y : R) (ht : Transcendental C t)
    (hg : IntermediateField.adjoin C {t} = ⊤) (hy : Transcendental C y)
    (D : Derivation C R R) (hDy : D y = 0) : D t = 0 := by
  let K := IntermediateField.adjoin C {y}
  have h1 : IsAlgebraic (IntermediateField.adjoin C {t}) y := by
    have hmem : y ∈ IntermediateField.adjoin C {t} := by rw [hg]; trivial
    exact isAlgebraic_algebraMap (⟨y, hmem⟩ : IntermediateField.adjoin C {t})
  have ha : IsAlgebraic K t :=
    IntermediateField.isAlgebraic_adjoin_iff.mpr
      (IsAlgebraic.adjoin_singleton ht hy (IntermediateField.isAlgebraic_adjoin_iff.mp h1))
  have hz (c : K) : D (algebraMap K R c) = 0 := by
    obtain ⟨p, q, h⟩ := (IntermediateField.mem_adjoin_simple_iff C (c : R)).mp c.property
    change D (c : R) = 0
    rw [h, D.leibniz_div, D.map_aeval, D.map_aeval, hDy]
    simp
  let E : Derivation K R R :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := by
        intro c x
        change D (c • x) = c • D x
        rw [Algebra.smul_def, Algebra.smul_def, D.leibniz, hz, smul_zero, add_zero, smul_eq_mul]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  have hp := (minpoly.irreducible ha.isIntegral).separable.aeval_derivative_ne_zero
    (minpoly.aeval K t)
  have h := E.map_aeval (minpoly K t) t
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dcalc_ext [CharZero C] (t y : R) (ht : Transcendental C t)
    (hg : IntermediateField.adjoin C {t} = ⊤) (hy : Transcendental C y)
    (D E : Derivation C R R) (h : D y = E y) : D = E := by
  have h0 := dcalc_vanish t y ht hg hy (D - E) (by rw [Derivation.sub_apply, h, sub_self])
  rw [Derivation.sub_apply, sub_eq_zero] at h0
  apply Derivation.ext
  intro x
  have hmem : x ∈ IntermediateField.adjoin C {t} := by rw [hg]; trivial
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff C x).mp hmem
  simp only [Derivation.leibniz_div, Derivation.map_aeval, h0]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dcalc_conj [CharZero C] (t y : R) (ht : Transcendental C t)
    (hg : IntermediateField.adjoin C {t} = ⊤) (hy : Transcendental C y)
    (D : Derivation C R R) (hD : D y = 1) (σ : R ≃+* R) (τ : C ≃+* C)
    (hc : ∀ c, σ (algebraMap C R c) = algebraMap C R (τ c)) (hs : σ y = y) :
    ∀ r, D (σ r) = σ (D r) := by
  let E : Derivation C R R :=
    { toFun := fun x => σ.symm (D (σ x))
      map_add' := by intro x y; simp
      map_smul' := by
        intro c x
        change σ.symm (D (σ (c • x))) = c • σ.symm (D (σ x))
        apply σ.injective
        rw [Algebra.smul_def, Algebra.smul_def, σ.apply_symm_apply, map_mul σ, map_mul σ,
          hc, σ.apply_symm_apply, D.leibniz, D.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
      map_one_eq_zero' := by simp
      leibniz' := by
        intro x z
        change σ.symm (D (σ (x * z))) = x • σ.symm (D (σ z)) + z • σ.symm (D (σ x))
        simp only [map_mul, D.leibniz, smul_eq_mul, map_add, RingEquiv.symm_apply_apply] }
  have he : E y = D y := by
    change σ.symm (D (σ y)) = D y
    rw [hs, hD, map_one]
  intro r
  exact σ.symm_apply_eq.mp (Derivation.congr_fun (dcalc_ext t y ht hg hy E D he) r)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_equivariant_derivation {C R G : Type} [Field C] [Field R] [CharZero C]
    [Algebra C R] [IsAlgClosed C] (t y : R) (ht : Transcendental C t)
    (hg : IntermediateField.adjoin C {t} = ⊤) (hy : Transcendental C y)
    (σ : G → R ≃+* R) (τ : G → C ≃+* C)
    (hc : ∀ g c, σ g (algebraMap C R c) = algebraMap C R (τ g c))
    (hs : ∀ g, σ g y = y) :
    ∃ D : Derivation C R R, D t ≠ 0 ∧ ∀ g r, D (σ g r) = σ g (D r) := by
  obtain ⟨D, htD⟩ := dcalc_base t ht hg
  have hne : D y ≠ 0 := by
    intro h0
    exact one_ne_zero (htD.symm.trans (dcalc_vanish t y ht hg hy D h0))
  let E := (D y)⁻¹ • D
  have he : E y = 1 := by
    rw [show E = (D y)⁻¹ • D from rfl, Derivation.smul_apply, smul_eq_mul, inv_mul_cancel₀ hne]
  refine ⟨E, ?_, fun g => dcalc_conj t y ht hg hy E he (σ g) (τ g) (hc g) (hs g)⟩
  rw [show E = (D y)⁻¹ • D from rfl, Derivation.smul_apply, smul_eq_mul, htD, mul_one]
  exact inv_ne_zero hne
end Desc322
namespace Desc322
open IntermediateField
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mobius_of_generators {C R : Type} [Field C] [Field R] [Algebra C R]
    (t u : R) (ht : Transcendental C t) (hg : IntermediateField.adjoin C {t} = ⊤)
    (hu : IntermediateField.adjoin C {u} = ⊤) :
    ∃ a b c d : C, a*d-b*c ≠ 0 ∧ algebraMap C R c * t + algebraMap C R d ≠ 0 ∧
      u = (algebraMap C R a * t + algebraMap C R b) /
          (algebraMap C R c * t + algebraMap C R d) := by
  let e : RatFunc C ≃ₐ[C] R :=
    (RatFunc.algEquivOfTranscendental t ht).trans ((equivOfEq hg).trans topEquiv)
  obtain ⟨f, rfl⟩ := e.surjective u
  have hf : IntermediateField.adjoin C {f} = ⊤ := by
    apply IntermediateField.map_injective (e : RatFunc C →ₐ[C] R)
    rw [adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map, e.fieldRange_eq_top]
    exact hu
  have hdeg : max f.num.natDegree f.denom.natDegree = 1 :=
    f.finrank_eq_max_natDegree.symm.trans (finrank_eq_one_iff_eq_top.mpr hf)
  obtain ⟨hp, hq⟩ := max_le_iff.mp hdeg.le
  obtain ⟨a, b, hab⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hp
  obtain ⟨c, d, hcd⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hq
  have hden : Polynomial.aeval t f.denom ≠ 0 :=
    fun h => f.denom_ne_zero ((transcendental_iff.mp ht) _ h)
  have heq : e f = Polynomial.aeval t f.num / Polynomial.aeval t f.denom :=
    RatFunc.algEquivOfTranscendental_apply t ht f
  rw [hcd, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C] at hden
  rw [hab, hcd] at heq
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at heq
  refine ⟨a, b, c, d, ?_, hden, heq⟩
  intro h
  obtain ⟨k, ha, hb⟩ : ∃ k : C, a = k * c ∧ b = k * d := by
    by_cases hc : c = 0
    · have hd : d ≠ 0 := by
        intro hd
        simp [hc, hd] at hden
      have ha : a = 0 := (mul_eq_zero.mp (by simpa [hc] using h : a * d = 0)).resolve_right hd
      exact ⟨b / d, by simp [hc, ha], (div_mul_cancel₀ _ hd).symm⟩
    · refine ⟨a / c, (div_mul_cancel₀ _ hc).symm, ?_⟩
      rw [div_mul_eq_mul_div, eq_div_iff hc]
      exact (sub_eq_zero.mp h).symm
  rw [ha, hb, map_mul, map_mul, mul_assoc, ← mul_add, mul_div_cancel_right₀ _ hden] at heq
  have hbot : (⊤ : IntermediateField C R) = ⊥ :=
    hu.symm.trans (adjoin_simple_eq_bot_iff.mpr (mem_bot.mpr ⟨k, heq.symm⟩))
  obtain ⟨x, hx⟩ := mem_bot.mp (show t ∈ (⊥ : IntermediateField C R) by rw [← hbot]; exact mem_top)
  exact ht (hx ▸ isAlgebraic_algebraMap x)
end Desc322
namespace Desc322
open IntermediateField
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mobius_adjoin_generator {C R : Type} [Field C] [Field R] [Algebra C R]
    (σ : R ≃+* R) (τ : C ≃+* C)
    (hc : ∀ c, σ (algebraMap C R c) = algebraMap C R (τ c))
    (t : R) (hg : IntermediateField.adjoin C {t} = ⊤) :
    IntermediateField.adjoin C {σ t} = ⊤ := by
  let K := IntermediateField.adjoin C {σ t}
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := σ.surjective x
  have hy : y ∈ IntermediateField.adjoin C {t} := by rw [hg]; exact mem_top
  refine adjoin_induction C (motive := fun z _ => σ z ∈ K) ?_ ?_ ?_ ?_ ?_ hy
  · rintro z (rfl : z = t)
    exact mem_adjoin_simple_self C _
  · intro c
    rw [hc]
    exact K.algebraMap_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact K.add_mem hx hy
  · intro x _ hx
    rw [map_inv₀]
    exact K.inv_mem hx
  · intro x y _ _ hx hy
    rw [map_mul]
    exact K.mul_mem hx hy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mobius_inv_derivative {C R : Type} [Field C] [Field R] [Algebra C R]
    (σ : R ≃+* R) (t : R) (D : Derivation C R R)
    (he : D (σ t) = σ (D t)) (a b c d : C)
    (hm : σ t = (algebraMap C R a * t + algebraMap C R b) /
      (algebraMap C R c * t + algebraMap C R d)) :
    σ (D t)⁻¹ = (algebraMap C R c * t + algebraMap C R d)^2 * (D t)⁻¹ /
      algebraMap C R (a*d - b*c) := by
  have hder : D (σ t) = D t * algebraMap C R (a*d - b*c) /
      (algebraMap C R c * t + algebraMap C R d)^2 := by
    rw [hm, D.leibniz_div]
    simp only [map_add, D.leibniz, D.map_algebraMap, smul_eq_mul, mul_zero, add_zero,
      inv_pow, map_sub, map_mul, div_eq_mul_inv]
    ring
  rw [map_inv₀, ← he, hder, inv_div, ← div_div, ← div_eq_mul_inv]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mobius_quad_mem {C R : Type} [Field C] [Field R] [Algebra C R]
    {t f : R} {W : Submodule C R} (hf : f ∈ W) (htf : t*f ∈ W) (httf : t^2*f ∈ W)
    (a b c d e : C) :
    (algebraMap C R a * t + algebraMap C R b) *
      (algebraMap C R c * t + algebraMap C R d) * f / algebraMap C R e ∈ W := by
  have h := W.smul_mem e⁻¹ (W.add_mem (W.add_mem (W.smul_mem (a*c) httf)
    (W.smul_mem (a*d+b*c) htf)) (W.smul_mem (b*d) hf))
  simp only [Algebra.smul_def, map_add, map_mul, map_inv₀] at h
  convert h using 1
  rw [div_eq_mul_inv]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mobius_span_stable {C R G : Type} [Field C] [Field R] [Algebra C R] [CharZero C]
    (σ : G → R ≃+* R) (τ : G → C ≃+* C)
    (hc : ∀ g c, σ g (algebraMap C R c) = algebraMap C R (τ g c))
    (t : R) (ht : Transcendental C t) (hg : IntermediateField.adjoin C {t} = ⊤)
    (D : Derivation C R R) (hd : D t ≠ 0) (he : ∀ g r, D (σ g r) = σ g (D r)) :
    let f := (D t)⁻¹
    let W := Submodule.span C ({f, t*f, t^2*f} : Set R)
    ∀ g r, r ∈ W → σ g r ∈ W := by
  intro f W g r hr
  have hu := mobius_adjoin_generator (σ g) (τ g) (hc g) t hg
  obtain ⟨a, b, c, d, _, hden, hm⟩ := mobius_of_generators t (σ g t) ht hg hu
  have hsf : σ g f = (algebraMap C R c * t + algebraMap C R d)^2 * f /
      algebraMap C R (a*d - b*c) := mobius_inv_derivative (σ g) t D (he g t) a b c d hm
  have hf : f ∈ W := Submodule.subset_span (by simp)
  have htf : t*f ∈ W := Submodule.subset_span (by simp)
  have httf : t^2*f ∈ W := Submodule.subset_span (by simp)
  have hquad := mobius_quad_mem hf htf httf
  refine Submodule.span_induction (p := fun x _ => σ g x ∈ W) ?_ ?_ ?_ ?_ hr
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · rw [hsf, sq]
      exact hquad c d c d _
    · rw [map_mul, hm, hsf, ← mul_div_assoc, ← mul_assoc, sq, ← mul_assoc,
        div_mul_cancel₀ _ hden]
      exact hquad a b c d _
    · rw [map_mul, map_pow, hm, hsf, ← mul_div_assoc, ← mul_assoc, div_pow,
        div_mul_cancel₀ _ (pow_ne_zero _ hden), sq]
      exact hquad a b a b _
  · rw [map_zero]
    exact W.zero_mem
  · intro x y _ _ hx hy
    rw [map_add]
    exact W.add_mem hx hy
  · intro a x _ hx
    rw [Algebra.smul_def, map_mul, hc, ← Algebra.smul_def]
    exact W.smul_mem _ hx
end Desc322
namespace Desc322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem twisted_quad_finrank {C R : Type} [Field C] [Field R] [Algebra C R]
    (t f : R) (ht : Transcendental C t) (hf : f ≠ 0) :
    Module.finrank C (Submodule.span C ({f, t*f, t^2*f} : Set R)) = 3 := by
  have hi : LinearIndependent C (fun n : ℕ => t ^ n) := by
    have h := (Polynomial.basisMonomials C).linearIndependent.map'
      (Polynomial.aeval t : Polynomial C →ₐ[C] R).toLinearMap
      (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp ht))
    simpa only [Polynomial.coe_basisMonomials, Function.comp_def, AlgHom.toLinearMap_apply,
      Polynomial.aeval_monomial, map_one, one_mul] using h
  have hp : LinearIndependent C (fun i : Fin 3 => t ^ i.val * f) := by
    exact (hi.comp Fin.val Fin.val_injective).map' (LinearMap.mulRight C f)
      (LinearMap.ker_eq_bot.mpr fun _ _ h => mul_right_cancel₀ hf h)
  have he : ({f, t*f, t^2*f} : Set R) = Set.range (fun i : Fin 3 => t ^ i.val * f) := by
    ext r
    simp [Fin.exists_fin_succ, eq_comm]
  rw [he, finrank_span_eq_card hp, Fintype.card_fin]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ratios_generate {C R : Type} [Field C] [Field R] [Algebra C R]
    (t f : R) (hf : f ≠ 0) (hg : IntermediateField.adjoin C {t} = ⊤)
    (z : Fin 3 → R) (h0 : z 0 ≠ 0)
    (hz : Submodule.span C (Set.range z) = Submodule.span C ({f, t*f, t^2*f} : Set R)) :
    IntermediateField.adjoin C (Set.range (fun i => z i / z 0)) = ⊤ := by
  let K := IntermediateField.adjoin C (Set.range (fun i => z i / z 0))
  have hmem (r : R) (hr : r ∈ Submodule.span C (Set.range z)) : r / z 0 ∈ K := by
    refine Submodule.span_induction (p := fun u _ => u / z 0 ∈ K) ?_ ?_ ?_ ?_ hr
    · rintro _ ⟨i, rfl⟩
      exact IntermediateField.subset_adjoin C _ ⟨i, rfl⟩
    · rw [zero_div]
      exact K.zero_mem
    · intro u v _ _ hu hv
      rw [add_div]
      exact K.add_mem hu hv
    · intro c u _ hu
      rw [Algebra.smul_def, mul_div_assoc]
      exact K.mul_mem (K.algebraMap_mem c) hu
  have ht : t ∈ K := by
    have h := K.div_mem (hmem (t*f) (by rw [hz]; exact Submodule.subset_span (by simp)))
      (hmem f (by rw [hz]; exact Submodule.subset_span (by simp)))
    rwa [mul_div_assoc, mul_div_cancel_right₀ _ (div_ne_zero hf h0)] at h
  apply top_unique
  rw [← hg]
  exact IntermediateField.adjoin_simple_le_iff.mpr ht
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fixed_basis_ratios {C R G ι : Type} [Field C] [Field R] [Algebra C R]
    [CharZero C] [IsAlgClosed C] (σ : G → R ≃+* R) (τ : G → C ≃+* C)
    (hc : ∀ g c, σ g (algebraMap C R c) = algebraMap C R (τ g c))
    {x : ι → R} (hx : ∀ g i, σ g (x i) = x i)
    (hspan : Submodule.span C (Set.range x) = ⊤)
    (t y : R) (ht : Transcendental C t) (hg : IntermediateField.adjoin C {t} = ⊤)
    (hy : Transcendental C y) (hs : ∀ g, σ g y = y) :
    ∃ (z : Fin 3 → R) (f : R), LinearIndependent C z ∧
      (∀ i, z i ∈ Submodule.span C ({f, t*f, t^2*f} : Set R)) ∧
      (∀ g i, σ g (z i) = z i) ∧
      IntermediateField.adjoin C (Set.range (fun i => z i / z 0)) = ⊤ := by
  obtain ⟨D, hd, he⟩ := exists_equivariant_derivation t y ht hg hy σ τ hc hs
  let f := (D t)⁻¹
  have hf : f ≠ 0 := inv_ne_zero hd
  let W := Submodule.span C ({f, t*f, t^2*f} : Set R)
  have hw : Module.finrank C W = 3 := twisted_quad_finrank t f ht hf
  have hfd : FiniteDimensional C W :=
    FiniteDimensional.span_of_finite C (((Set.finite_singleton _).insert _).insert _)
  have hst : ∀ g r, r ∈ W → σ g r ∈ W := mobius_span_stable σ τ hc t ht hg D hd he
  obtain ⟨z, hz, hzw, hfix⟩ := fixed_basis σ τ hc hx hspan W hw hst
  refine ⟨z, f, hz, ?_, hfix, ratios_generate t f hf hg z (hz.ne_zero 0) hzw⟩
  intro i
  change z i ∈ W
  rw [← hzw]
  exact Submodule.subset_span (Set.mem_range_self i)
end Desc322
namespace Desc322
variable {D C R G ι : Type} [Field D] [Field C] [Field R]
  [Algebra D C] [Algebra C R] [Algebra D R] [IsScalarTower D C R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem linearIndependent_fixed (σ : G → R ≃+* R) (τ : G → C ≃+* C)
    (hc : ∀ g c, σ g (algebraMap C R c) = algebraMap C R (τ g c))
    (hd : ∀ c, (∀ g, τ g c = c) ↔ c ∈ Set.range (algebraMap D C))
    {x : ι → R} (hx : ∀ g i, σ g (x i) = x i)
    (h : LinearIndependent D x) : LinearIndependent C x := by
  classical
  refine linearIndependent_iff'.mpr ?_
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro a ha i hi
    by_contra hai
    let b : ι → C := fun j => (a i)⁻¹ * a j
    have bi : b i = 1 := inv_mul_cancel₀ hai
    have hb : ∑ j ∈ s, b j • x j = 0 := by
      simp only [b, ← smul_smul, ← Finset.smul_sum, ha, smul_zero]
    have fixed : ∀ j ∈ s, ∃ d : D, algebraMap D C d = b j := by
      intro j hj
      apply (hd (b j)).mp
      intro g
      by_cases hji : j = i
      · rw [hji, bi, map_one]
      have hconj : ∑ k ∈ s, τ g (b k) • x k = 0 := by
        simpa only [map_sum, Algebra.smul_def, map_mul, hc, hx, map_zero]
          using congrArg (σ g) hb
      let f : ι → C := fun k => τ g (b k) - b k
      have hf : ∑ k ∈ s, f k • x k = 0 := by
        simp only [f, sub_smul, Finset.sum_sub_distrib, hconj, hb, sub_zero]
      have herase : ∑ k ∈ s.erase i, f k • x k = 0 := by
        simpa only [show f i = 0 by simp [f, bi], zero_smul, add_zero, hf]
          using Finset.sum_erase_add s (fun k => f k • x k) hi
      exact sub_eq_zero.mp
        (ih _ (Finset.erase_ssubset hi) f herase j (Finset.mem_erase.mpr ⟨hji, hj⟩))
    choose! d hd' using fixed
    have hdrel : ∑ j ∈ s, d j • x j = 0 := by
      refine Eq.trans (Finset.sum_congr rfl ?_) hb
      intro j hj
      rw [← hd' j hj, IsScalarTower.algebraMap_smul]
    have di := linearIndependent_iff'.mp h s d hdrel i hi
    have hi' := hd' i hi
    rw [di, map_zero, bi] at hi'
    exact zero_ne_one hi'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_span_fixed (σ : G → R ≃+* R) (τ : G → C ≃+* C)
    (hc : ∀ g c, σ g (algebraMap C R c) = algebraMap C R (τ g c))
    (hd : ∀ c, (∀ g, τ g c = c) ↔ c ∈ Set.range (algebraMap D C))
    {x : ι → R} (hx : ∀ g i, σ g (x i) = x i)
    {y : R} (hy : ∀ g, σ g y = y)
    (h : y ∈ Submodule.span C (Set.range x)) : y ∈ Submodule.span D (Set.range x) := by
  obtain ⟨b, hb, hsb, hli⟩ := exists_linearIndependent D (Set.range x)
  have eqC : Submodule.span C b = Submodule.span C (Set.range x) := by
    rw [← Submodule.span_span_of_tower D C b, hsb, Submodule.span_span_of_tower]
  rw [← eqC] at h
  rw [← hsb]
  by_contra hny
  have hnb : y ∉ b := fun hyb => hny (Submodule.subset_span hyb)
  have hind : LinearIndepOn D id b := hli
  have hins : LinearIndepOn D id (insert y b) :=
    hind.insert (by simpa only [id_eq, Set.image_id'] using hny)
  have hfix : ∀ g (z : (insert y b : Set R)), σ g z.val = z.val := by
    rintro g ⟨z, hz⟩
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact hy g
    · obtain ⟨i, rfl⟩ := hb hz
      exact hx g i
  have hindC : LinearIndepOn C id (insert y b) :=
    linearIndependent_fixed σ τ hc hd hfix hins
  exact hindC.notMem_span_of_insert hnb (by simpa only [id_eq, Set.image_id'] using h)
end Desc322
namespace Desc322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem adjoin_eq_span_of_algebraic {D C R : Type} [Field D] [Field C] [Field R]
    [Algebra D C] [Algebra C R] [Algebra D R] [IsScalarTower D C R]
    [Algebra.IsAlgebraic D C] (S : Set R) :
    (IntermediateField.adjoin C S : Set R) =
      (Submodule.span C (IntermediateField.adjoin D S : Set R) : Set R) := by
  let E := IntermediateField.adjoin D S
  have hr : Set.range (algebraMap E R) = (E : Set R) := Subtype.range_coe
  have ha : ∀ y ∈ Set.range (algebraMap C R), IsAlgebraic E y := by
    rintro _ ⟨c, rfl⟩
    apply IsAlgebraic.extendScalars (algebraMap D E).injective
    exact IsAlgebraic.algebraMap (Algebra.IsAlgebraic.isAlgebraic (R := D) c)
  calc
    (IntermediateField.adjoin C S : Set R) =
        (IntermediateField.adjoin C (E : Set R) : Set R) := by
      rw [IntermediateField.adjoin_adjoin_right]
    _ = (IntermediateField.adjoin E (Set.range (algebraMap C R)) : Set R) := by
      change (Subfield.closure (Set.range (algebraMap C R) ∪ (E : Set R)) : Set R) =
        (Subfield.closure (Set.range (algebraMap E R) ∪ Set.range (algebraMap C R)) : Set R)
      rw [hr, Set.union_comm]
    _ = (Algebra.adjoin E (Set.range (algebraMap C R)) : Set R) := by
      exact congrArg (fun K : Subalgebra E R ↦ (K : Set R))
        (IntermediateField.adjoin_toSubalgebra_of_isAlgebraic ha)
    _ = (Algebra.adjoin C (E : Set R) : Set R) := by
      ext x
      change x ∈ Algebra.adjoin E (Set.range (algebraMap C R)) ↔ x ∈ Algebra.adjoin C (E : Set R)
      rw [Algebra.mem_adjoin_iff, Algebra.mem_adjoin_iff, hr, Set.union_comm]
    _ = (Submodule.span C (E : Set R) : Set R) := by
      change ((Algebra.adjoin C (E : Set R)).toSubmodule : Set R) = _
      have hc : Submonoid.closure (E : Set R) = E.toSubalgebra.toSubmonoid :=
        E.toSubalgebra.toSubmonoid.closure_eq
      rw [Algebra.adjoin_eq_span, hc]
      rfl
end Desc322
namespace Desc322
variable {D C R G : Type} [Field D] [Field C] [Field R]
  [Algebra D C] [Algebra C R] [Algebra D R] [IsScalarTower D C R]
  [Algebra.IsAlgebraic D C]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def FixD (σ : G → R ≃+* R) : Subfield R := {
  carrier := {r | ∀ g, σ g r = r}
  zero_mem' g := map_zero (σ g)
  one_mem' g := map_one (σ g)
  , add_mem' ha hb g := by rw [map_add, ha g, hb g]
  neg_mem' ha g := by rw [map_neg, ha g]
  mul_mem' ha hb g := by rw [map_mul, ha g, hb g]
  inv_mem' _ ha g := by rw [map_inv₀, ha g] }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem adjoin_fixed_span_top (σ : G → R ≃+* R) (τ : G → C ≃+* C)
    (hc : ∀ g c, σ g (algebraMap C R c) = algebraMap C R (τ g c))
    (hd : ∀ c, (∀ g, τ g c = c) ↔ c ∈ Set.range (algebraMap D C))
    {ι : Type} {y : ι → R} (hy : ∀ g i, σ g (y i) = y i)
    (h : IntermediateField.adjoin C (Set.range y) = ⊤) :
    (IntermediateField.adjoin D (Set.range y)).toSubfield ≤ FixD σ ∧
    Submodule.span C (IntermediateField.adjoin D (Set.range y) : Set R) = ⊤ := by
  constructor
  · rw [IntermediateField.adjoin_toSubfield]
    apply Subfield.closure_le.mpr
    rintro _ (⟨d, rfl⟩ | ⟨i, rfl⟩) g
    · have hτ := (hd (algebraMap D C d)).mpr (Set.mem_range_self d) g
      rw [IsScalarTower.algebraMap_apply D C R, hc, hτ]
    · exact hy g i
  · apply top_unique
    intro r _
    change r ∈ (Submodule.span C (IntermediateField.adjoin D (Set.range y) : Set R) : Set R)
    rw [← adjoin_eq_span_of_algebraic, h]
    exact IntermediateField.mem_top
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_fixed_spanning (σ : G → R ≃+* R) (τ : G → C ≃+* C)
    (hc : ∀ g c, σ g (algebraMap C R c) = algebraMap C R (τ g c))
    (hd : ∀ c, (∀ g, τ g c = c) ↔ c ∈ Set.range (algebraMap D C))
    {y : Fin 4 → R} (hy : ∀ g i, σ g (y i) = y i)
    (h : IntermediateField.adjoin C (Set.range y) = ⊤) :
    ∃ (ι : Type) (x : ι → R), (∀ g i, σ g (x i) = x i) ∧
      Submodule.span C (Set.range x) = ⊤ := by
  obtain ⟨hf, hs⟩ := adjoin_fixed_span_top σ τ hc hd hy h
  refine ⟨↥(IntermediateField.adjoin D (Set.range y)), Subtype.val, ?_, ?_⟩
  · exact fun g i => hf i.property g
  · rw [Subtype.range_coe]
    exact hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_adjoin_ratios_fixed (σ : G → R ≃+* R) (τ : G → C ≃+* C)
    (hc : ∀ g c, σ g (algebraMap C R c) = algebraMap C R (τ g c))
    (hd : ∀ c, (∀ g, τ g c = c) ↔ c ∈ Set.range (algebraMap D C))
    {z : Fin 3 → R} (hz : ∀ g j, σ g (z j) = z j)
    (h : IntermediateField.adjoin C (Set.range (fun j => z j / z 0)) = ⊤)
    {r : R} (hr : ∀ g, σ g r = r) :
    r ∈ IntermediateField.adjoin D (Set.range (fun j => z j / z 0)) := by
  let y : Fin 3 → R := fun j => z j / z 0
  let E := IntermediateField.adjoin D (Set.range y)
  have hy : ∀ g i, σ g (y i) = y i := by
    intro g i
    unfold y
    rw [map_div₀, hz, hz]
  obtain ⟨hf, hs⟩ := adjoin_fixed_span_top σ τ hc hd hy h
  have hx : ∀ g (i : E), σ g i.val = i.val := fun g i => hf i.property g
  have hcspan : r ∈ Submodule.span C (Set.range (Subtype.val : E → R)) := by
    rw [Subtype.range_coe]
    change r ∈ Submodule.span C (IntermediateField.adjoin D (Set.range y) : Set R)
    rw [hs]
    exact Submodule.mem_top
  have hdspan := mem_span_fixed σ τ hc hd hx hr hcspan
  rw [Subtype.range_coe] at hdspan
  have hle : Submodule.span D (E : Set R) ≤ E.toSubalgebra.toSubmodule :=
    Submodule.span_le.mpr fun _ ha => ha
  exact hle hdspan
end Desc322
namespace Desc322
variable {D C R G : Type} [Field D] [Field C] [Field R]
  [Algebra D C] [Algebra C R] [Algebra D R] [IsScalarTower D C R]
  [Algebra.IsAlgebraic D C] [CharZero C] [IsAlgClosed C]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_case (σ : G → R ≃+* R) (τ : G → C ≃+* C)
    (hc : ∀ g c, σ g (algebraMap C R c) = algebraMap C R (τ g c))
    (hd : ∀ c, (∀ g, τ g c = c) ↔ c ∈ Set.range (algebraMap D C))
    (hs : Geo322.Safe D) (y : Fin 4 → R) (hy : ∀ g i, σ g (y i) = y i)
    (h : IntermediateField.adjoin C (Set.range y) = ⊤) (he : (∑ i, y i ^ 4) = 0)
    (i : Fin 4) (hi : Transcendental C (y i)) (t : R)
    (ht : Transcendental C t) (hg : IntermediateField.adjoin C {t} = ⊤) :
    ∀ k, y k = 0 := by
  obtain ⟨ι,x,hx,hspan⟩ := exists_fixed_spanning σ τ hc hd hy h
  obtain ⟨z,f,hz,hzw,hf,hzg⟩ := fixed_basis_ratios σ τ hc hx hspan t (y i) ht hg hi
    (fun g => hy g i)
  refine quartic_of_quad_dependent hs t ht hg z hz ?_ y
    (fun k => mem_adjoin_ratios_fixed σ τ hc hd hf hzg (fun g => hy g k)) he
  intro hli
  apply quad_dependent_of_span z f t hz hzw
  refine linearIndependent_fixed σ τ hc hd ?_ hli
  intro g j
  fin_cases j <;> simp [hf]
end Desc322
namespace Desc322
variable {C R G : Type} [Field C] [Field R] [Algebra C R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_mem_coordinate_field (s : R ≃+* R) (t : C ≃+* C)
    (hc : ∀ c, s (algebraMap C R c) = algebraMap C R (t c))
    {y : Fin 4 → R} (hy : ∀ i, s (y i) = y i)
    {r : R} (hr : r ∈ IntermediateField.adjoin C (Set.range y)) :
    s r ∈ IntermediateField.adjoin C (Set.range y) := by
  induction hr using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [hy]
    exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
  | algebraMap c =>
    rw [hc]
    exact IntermediateField.algebraMap_mem _ _
  | add _ _ _ _ hx hz =>
    rw [map_add]
    exact add_mem hx hz
  | inv _ _ hx =>
    rw [map_inv₀]
    exact inv_mem hx
  | mul _ _ _ _ hx hz =>
    rw [map_mul]
    exact mul_mem hx hz
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restrict_coordinate_field (σ : G → R ≃+* R) (τ : G → C ≃+* C)
    (hc : ∀ g c, σ g (algebraMap C R c) = algebraMap C R (τ g c))
    {y : Fin 4 → R} (hy : ∀ g i, σ g (y i) = y i) :
    let U := IntermediateField.adjoin C (Set.range y)
    ∃ σ' : G → U ≃+* U, ∀ g (u : U), (σ' g u).val = σ g u.val := by
  let U := IntermediateField.adjoin C (Set.range y)
  have hci (g : G) (c : C) :
      (σ g).symm (algebraMap C R c) = algebraMap C R ((τ g).symm c) := by
    apply (σ g).injective
    rw [RingEquiv.apply_symm_apply, hc, RingEquiv.apply_symm_apply]
  have hyi (g : G) (i : Fin 4) : (σ g).symm (y i) = y i := by
    apply (σ g).injective
    rw [RingEquiv.apply_symm_apply, hy]
  let σ' (g : G) : U ≃+* U :=
    { toFun := fun u => ⟨σ g u.val, map_mem_coordinate_field (σ g) (τ g)
        (hc g) (hy g) u.property⟩
      invFun := fun u => ⟨(σ g).symm u.val, map_mem_coordinate_field (σ g).symm
        (τ g).symm (hci g) (hyi g) u.property⟩
      left_inv := fun u => Subtype.ext ((σ g).symm_apply_apply u.val)
      right_inv := fun u => Subtype.ext ((σ g).apply_symm_apply u.val)
      map_mul' := fun u v => Subtype.ext (map_mul (σ g) u.val v.val)
      map_add' := fun u v => Subtype.ext (map_add (σ g) u.val v.val) }
  exact ⟨σ', fun _ _ => rfl⟩
variable [IsAlgClosed C]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coordinate_transcendental (σ : G → R ≃+* R) (τ : G → C ≃+* C)
    (hc : ∀ g c, σ g (algebraMap C R c) = algebraMap C R (τ g c))
    (hsf : Geo322.Safe (FixD τ)) (y : Fin 4 → R) (hy : ∀ g i, σ g (y i) = y i)
    (he : (∑ i, y i ^ 4) = 0) (hn : ∃ j, y j = 1) :
    ∃ i, Transcendental C (y i) := by
  by_contra h
  have hconst : ∀ i, ∃ c : C, algebraMap C R c = y i := by
    intro i
    have ha : IsAlgebraic C (y i) := by
      by_contra ht
      exact h ⟨i, ht⟩
    exact ha.isIntegral.mem_range_algebraMap_of_minpoly_splits (K := C) (IsAlgClosed.splits _)
  choose c hcy using hconst
  have hfix (i : Fin 4) : c i ∈ FixD τ := by
    intro g
    apply (algebraMap C R).injective
    rw [← hc, hcy, hy]
  let d : Fin 4 → FixD τ := fun i => ⟨c i, hfix i⟩
  let f := (algebraMap C R).comp (algebraMap (FixD τ) C)
  have hfd (i : Fin 4) : f (d i) = y i := hcy i
  have hd : (∑ i, d i ^ 4) = 0 := by
    apply f.injective
    rw [map_sum, map_zero]
    simpa only [map_pow, hfd] using he
  obtain ⟨j, hj⟩ := hn
  have hj' := hfd j
  rw [hsf.free d hd j, map_zero, hj] at hj'
  exact zero_ne_one hj'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exclude_rational_coordinate_field [CharZero C]
    (σ : G → R ≃+* R) (τ : G → C ≃+* C)
    (hc : ∀ g c, σ g (algebraMap C R c) = algebraMap C R (τ g c))
    (hsf : Geo322.Safe (FixD τ)) (ha : Algebra.IsAlgebraic (FixD τ) C)
    (y : Fin 4 → R) (hy : ∀ g i, σ g (y i) = y i)
    (he : (∑ i, y i ^ 4) = 0) (hn : ∃ j, y j = 1) :
    let U := IntermediateField.adjoin C (Set.range y)
    (∃ i, Transcendental C (y i)) ∧
      ¬∃ t : U, Transcendental C t ∧ IntermediateField.adjoin C {t} = ⊤ := by
  let U := IntermediateField.adjoin C (Set.range y)
  have htcoord := coordinate_transcendental σ τ hc hsf y hy he hn
  refine ⟨htcoord, ?_⟩
  rintro ⟨t, ht, hg⟩
  obtain ⟨i, hi⟩ := htcoord
  obtain ⟨σ', hσ⟩ := restrict_coordinate_field σ τ hc hy
  let z : Fin 4 → U := fun j =>
    ⟨y j, IntermediateField.subset_adjoin _ _ (Set.mem_range_self j)⟩
  have hc' : ∀ g c, σ' g (algebraMap C U c) = algebraMap C U (τ g c) := by
    intro g c
    apply Subtype.ext
    rw [hσ]
    exact hc g c
  have hd : ∀ c, (∀ g, τ g c = c) ↔ c ∈ Set.range (algebraMap (FixD τ) C) := by
    intro c
    constructor
    · exact fun h => ⟨⟨c, h⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      exact u.property
  have hz : ∀ g j, σ' g (z j) = z j := by
    intro g j
    apply Subtype.ext
    rw [hσ]
    exact hy g j
  have hgen : IntermediateField.adjoin C (Set.range z) = ⊤ := by
    apply IntermediateField.map_injective U.val
    rw [IntermediateField.adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
    rfl
  have he' : (∑ j, z j ^ 4) = 0 := by
    apply U.val.injective
    rw [map_sum, map_zero]
    simp only [map_pow]
    exact he
  have hi' : Transcendental C (z i) :=
    (transcendental_algebraMap_iff (algebraMap U R).injective).mp hi
  have hz0 := rational_case σ' τ hc' hd hsf z hz hgen he' i hi' t ht hg
  obtain ⟨j, hj⟩ := hn
  have hj' : y j = 0 := congrArg U.val (hz0 j)
  exact zero_ne_one (hj'.symm.trans hj)
end Desc322
namespace Param322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_safe_fixed_action {C F K : Type} [Field C] [Field F] [Field K]
    [CharZero F] [Algebra C K] [Algebra F K] [Normal F K]
    (h : Geo322.Safe F) (hc : ∀ (g : K ≃ₐ[F] K) a,
      g a ∈ Set.range (algebraMap C K) ↔ a ∈ Set.range (algebraMap C K)) :
    ∃ τ : (K ≃ₐ[F] K) → C ≃+* C,
      (∀ (g : K ≃ₐ[F] K) c, g (algebraMap C K c) = algebraMap C K (τ g c)) ∧
      Geo322.Safe (Desc322.FixD τ) := by
  choose f hf using fun (g : K ≃ₐ[F] K) (c : C) =>
    (hc g (algebraMap C K c)).mpr (Set.mem_range_self c)
  let τ : (K ≃ₐ[F] K) → C ≃+* C := fun g =>
    { toFun := f g
      invFun := f g.symm
      left_inv := by
        intro c
        apply (algebraMap C K).injective
        rw [hf, hf, g.symm_apply_apply]
      right_inv := by
        intro c
        apply (algebraMap C K).injective
        rw [hf, hf, g.apply_symm_apply]
      map_mul' := by
        intro c d
        apply (algebraMap C K).injective
        rw [hf, map_mul, map_mul, map_mul, hf, hf]
      map_add' := by
        intro c d
        apply (algebraMap C K).injective
        rw [hf, map_add, map_add, map_add, hf, hf] }
  have he : ∀ (g : K ≃ₐ[F] K) c, g (algebraMap C K c) = algebraMap C K (τ g c) :=
    fun g c => (hf g c).symm
  refine ⟨τ, he, ?_⟩
  letI : IsGalois F K := ⟨⟩
  let j := (algebraMap C K).comp (Desc322.FixD τ).subtype
  have hj : ∀ c, j c ∈ (algebraMap F K).fieldRange := by
    intro c
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (j c)).mpr
    intro g
    change g (algebraMap C K c.val) = algebraMap C K c.val
    rw [he, c.property g]
  let e := (algebraMap F K).rangeRestrictFieldEquiv.symm.toRingHom.comp
    (j.codRestrict _ hj)
  obtain ⟨L, _, _, φ, hfree, hs⟩ := h
  refine ⟨L, inferInstance, inferInstance, φ.comp e, hfree, ?_⟩
  exact fun a b c d u v => hs (e a) (e b) (e c) (e d) (e u) (e v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem algebraic_over_fixed {G C D : Type} [Field C] [Field D]
    [Algebra D C] [Algebra.IsAlgebraic D C] (τ : G → C ≃+* C)
    (hd : ∀ g a, τ g (algebraMap D C a) = algebraMap D C a) :
    Algebra.IsAlgebraic (Desc322.FixD τ) C := by
  let i := (algebraMap D C).codRestrict (Desc322.FixD τ) (fun a g => hd g a)
  exact Algebra.IsAlgebraic.ringHom_of_comp_eq i (RingHom.id C)
    i.injective Function.surjective_id rfl
end Param322
namespace Param322
open IntermediateField
variable {D C K : Type} [Field D] [Field C] [Field K]
  [Algebra D C] [Algebra C K] [Algebra D K] [IsScalarTower D C K]
  [IsAlgClosed C] [Algebra.IsAlgebraic D C]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normal_param_adjoin (x : Fin 4 → K) (hg : adjoin C (Set.range x) = ⊤) :
    Normal (adjoin D (Set.range x)) K := by
  let V := adjoin D (Set.range x)
  let S := Set.range (algebraMap C K)
  have hsub : (adjoin C (Set.range x) : Set K) ⊆ adjoin V S := by
    refine (adjoin_subset_adjoin_iff C).mpr ⟨subset_adjoin V S, ?_⟩
    intro a ha
    exact (adjoin V S).algebraMap_mem ⟨a, subset_adjoin D _ ha⟩
  have hs : ∀ a ∈ S, IsIntegral V a ∧ ((minpoly V a).map (algebraMap V K)).Splits := by
    rintro _ ⟨c, rfl⟩
    have hi : IsIntegral D (algebraMap C K c) :=
      (Algebra.IsIntegral.isIntegral (R := D) c).map (IsScalarTower.toAlgHom D C K)
    refine ⟨hi.tower_top, hi.minpoly_splits_tower_top ?_⟩
    rw [IsScalarTower.algebraMap_eq D C K, ← Polynomial.map_map]
    exact (IsAlgClosed.splits _).map _
  haveI : Algebra.IsAlgebraic V (adjoin V S) := isAlgebraic_adjoin fun a ha ↦ (hs a ha).1
  apply normal_iff.mpr
  intro b
  have hb : b ∈ adjoin V S := hsub (by rw [hg]; exact mem_top)
  exact ⟨IntermediateField.isIntegral_iff.mp
    (Algebra.IsIntegral.isIntegral (R := V) (⟨b, hb⟩ : adjoin V S)),
    splits_of_mem_adjoin V K hs hb⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem param_const_iff (x : Fin 4 → K) (g : K ≃ₐ[adjoin D (Set.range x)] K) (b : K) :
    g b ∈ Set.range (algebraMap C K) ↔ b ∈ Set.range (algebraMap C K) := by
  letI : IsAlgClosure D C := ⟨inferInstance, inferInstance⟩
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨(g.symm.restrictScalars D).restrictNormal C c, ?_⟩
    rw [AlgEquiv.restrictNormal_commutes, hc]
    exact g.symm_apply_apply b
  · rintro ⟨c, rfl⟩
    exact ⟨_, (g.restrictScalars D).restrictNormal_commutes C c⟩
end Param322
namespace Tree322
variable {K R : Type} [Field K] [Field R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Red (w : AbsoluteValue K ℝ) (ρ : K → R) : Prop where
  zero : ρ 0 = 0
  one : ρ 1 = 1
  add : ∀ {a b : K}, w a ≤ 1 → w b ≤ 1 → ρ (a+b) = ρ a + ρ b
  sub : ∀ {a b : K}, w a ≤ 1 → w b ≤ 1 → ρ (a-b) = ρ a - ρ b
  mul : ∀ {a b : K}, w a ≤ 1 → w b ≤ 1 → ρ (a*b) = ρ a * ρ b
  ker : ∀ {a : K}, w a ≤ 1 → (ρ a = 0 ↔ w a < 1)
  onto : ∀ z : R, ∃ a : K, w a ≤ 1 ∧ ρ a = z
end Tree322
namespace Tree322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reduced_quartic {C K R : Type} [Field C] [Field K] [Field R] [Algebra C K]
    (x : Fin 4 → K) (v : Space C x) (ρ : K → R) (hr : Red (av v) ρ)
    (n : C) (hs : (∑ i, x i ^ 4) = algebraMap C K n) :
    ∃ j : Fin 4, (∀ i, av v (x i / x j) ≤ 1) ∧ ρ (x j / x j) = 1 ∧
      (∑ i, ρ (x i / x j) ^ 4) = 0 := by
  obtain ⟨j, hj⟩ := v.property.sat
  have hjv : av v (x j) = 2 := (av_eq v _).trans hj
  have hj0 : x j ≠ 0 := by
    intro h
    norm_num [h] at hjv
  let y (i : Fin 4) := x i / x j
  have hy (i : Fin 4) : av v (y i) ≤ 1 := by
    unfold y
    rw [map_div₀, hjv, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), one_mul, av_eq]
    exact v.property.cap i
  refine ⟨j, hy, by rw [div_self hj0, hr.one], ?_⟩
  have hb (i : Fin 4) (d : ℕ) : av v (y i ^ d) ≤ 1 := by
    rw [map_pow]
    exact pow_le_one₀ ((av v).nonneg _) (hy i)
  have hp (i : Fin 4) (d : ℕ) : ρ (y i ^ d) = ρ (y i) ^ d := by
    induction d with
    | zero => rw [pow_zero, pow_zero, hr.one]
    | succ d ih => rw [pow_succ, hr.mul (hb i d) (hy i), ih, pow_succ]
  have hsum (s : Finset (Fin 4)) :
      av v (∑ i ∈ s, y i ^ 4) ≤ 1 ∧
      ρ (∑ i ∈ s, y i ^ 4) = ∑ i ∈ s, ρ (y i) ^ 4 := by
    induction s using Finset.induction_on with
    | empty => simp [hr.zero]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      refine ⟨(av_nonarch v _ _).trans (max_le (hb i 4) ih.1), ?_⟩
      rw [hr.add (hb i 4) ih.1, ih.2, hp]
  have hn : av v (algebraMap C K n) ≤ 1 := by
    by_cases h : n = 0
    · simp [h]
    · rw [av_eq, v.property.triv n h]
  change (∑ i, ρ (y i) ^ 4) = 0
  rw [← (hsum Finset.univ).2]
  apply (hr.ker (hsum Finset.univ).1).mpr
  simp only [y, div_pow, ← Finset.sum_div, hs, map_div₀, map_pow, hjv]
  exact (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 4)).mpr (hn.trans_lt (by norm_num))
end Tree322
namespace Tree322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_red {C K : Type} [Field C] [Field K] [Algebra C K]
    (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    (ht : ∀ c : C, c ≠ 0 → w (algebraMap C K c) = 1) :
    ∃ (R : Type) (_ : Field R) (_ : Algebra C R) (ρ : K → R),
      Red w ρ ∧ ∀ c : C, ρ (algebraMap C K c) = algebraMap C R c := by
  classical
  let v : Valuation K NNReal :=
    { toFun := fun x => ⟨w x, w.nonneg x⟩
      map_zero' := Subtype.ext (map_zero w)
      map_one' := Subtype.ext (map_one w)
      map_mul' := fun x y => Subtype.ext (map_mul w x y)
      map_add_le_max' := by
        intro x y
        rcases le_max_iff.mp (hw x y) with h | h
        · exact le_max_iff.mpr (Or.inl h)
        · exact le_max_iff.mpr (Or.inr h) }
  let A := v.valuationSubring
  let r := IsLocalRing.residue A
  have hc (c : C) : algebraMap C K c ∈ A := by
    change w (algebraMap C K c) ≤ 1
    by_cases h : c = 0
    · simp [h]
    · exact (ht c h).le
  let ι : C →+* A := (algebraMap C K).codRestrict A.toSubring hc
  let ρ : K → IsLocalRing.ResidueField A :=
    fun a => if ha : a ∈ A then r ⟨a, ha⟩ else 0
  have hρ (x : A) : ρ x = r x := dif_pos x.property
  refine ⟨IsLocalRing.ResidueField A, inferInstance, (r.comp ι).toAlgebra, ρ,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun c => hρ (ι c)⟩
  · exact (hρ 0).trans (map_zero r)
  · exact (hρ 1).trans (map_one r)
  · intro a b ha hb
    let x : A := ⟨a, ha⟩
    let y : A := ⟨b, hb⟩
    exact (hρ (x + y)).trans ((map_add r x y).trans
      (congrArg₂ (· + ·) (hρ x).symm (hρ y).symm))
  · intro a b ha hb
    let x : A := ⟨a, ha⟩
    let y : A := ⟨b, hb⟩
    exact (hρ (x - y)).trans ((map_sub r x y).trans
      (congrArg₂ (· - ·) (hρ x).symm (hρ y).symm))
  · intro a b ha hb
    let x : A := ⟨a, ha⟩
    let y : A := ⟨b, hb⟩
    exact (hρ (x * y)).trans ((map_mul r x y).trans
      (congrArg₂ (· * ·) (hρ x).symm (hρ y).symm))
  · intro a ha
    let x : A := ⟨a, ha⟩
    change ρ x = 0 ↔ v x < 1
    rw [hρ x]
    exact (IsLocalRing.residue_eq_zero_iff x).trans (v.mem_maximalIdeal_iff (a := x))
  · intro z
    obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective z
    exact ⟨x, x.property, (hρ x).trans hx⟩
end Tree322
namespace Tree322
variable {K L R T : Type} [Field K] [Field L] [Field R] [Field T]
  {w : AbsoluteValue K ℝ} {v : AbsoluteValue L ℝ} {ρ : K → R} {π : L → T}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Red.exists_ringHom (hw : IsNonarchimedean w) (hv : IsNonarchimedean v)
    (hr : Red w ρ) (hp : Red v π) (i : K →+* L) (he : ∀ a, v (i a) = w a) :
    ∃ j : R →+* T, ∀ a, w a ≤ 1 → j (ρ a) = π (i a) := by
  have hi {a : K} (ha : w a ≤ 1) : v (i a) ≤ 1 := (he a).le.trans ha
  have same {a b : K} (ha : w a ≤ 1) (hb : w b ≤ 1) (hab : ρ a = ρ b) :
      π (i a) = π (i b) := by
    have hd : v (i a - i b) ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (hv _ _).trans (sup_le (hi ha) (by rw [v.map_neg]; exact hi hb))
    have hd' : w (a - b) ≤ 1 := by rw [← he, map_sub]; exact hd
    apply sub_eq_zero.mp
    rw [← hp.sub (hi ha) (hi hb), hp.ker hd, ← map_sub, he, ← hr.ker hd',
      hr.sub ha hb, hab, sub_self]
  choose σ hσ hρ using hr.onto
  let f : R → T := fun x => π (i (σ x))
  have hf (a : K) (ha : w a ≤ 1) : f (ρ a) = π (i a) :=
    same (hσ (ρ a)) ha (hρ (ρ a))
  have hadd (x y : R) : f (x + y) = f x + f y := by
    obtain ⟨a, ha, rfl⟩ := hr.onto x
    obtain ⟨b, hb, rfl⟩ := hr.onto y
    have h : w (a + b) ≤ 1 := (hw a b).trans (sup_le ha hb)
    rw [← hr.add ha hb, hf _ h, map_add, hp.add (hi ha) (hi hb), hf a ha, hf b hb]
  have hmul (x y : R) : f (x * y) = f x * f y := by
    obtain ⟨a, ha, rfl⟩ := hr.onto x
    obtain ⟨b, hb, rfl⟩ := hr.onto y
    have h : w (a * b) ≤ 1 := by
      rw [w.map_mul]
      exact (mul_le_of_le_one_left (w.nonneg b) ha).trans hb
    rw [← hr.mul ha hb, hf _ h, map_mul, hp.mul (hi ha) (hi hb), hf a ha, hf b hb]
  exact ⟨{ toFun := f
           map_zero' := by rw [← hr.zero, hf 0 (by simp), map_zero, hp.zero]
           map_one' := by rw [← hr.one, hf 1 (by simp), map_one, hp.one]
           map_add' := hadd
           map_mul' := hmul }, hf⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Red.exists_ringEquiv (hw : IsNonarchimedean w) (hv : IsNonarchimedean v)
    (hr : Red w ρ) (hp : Red v π) (i : K ≃+* L) (he : ∀ a, v (i a) = w a) :
    ∃ j : R ≃+* T, ∀ a, w a ≤ 1 → j (ρ a) = π (i a) := by
  obtain ⟨j, hj⟩ := Red.exists_ringHom hw hv hr hp i.toRingHom he
  have hsurj : Function.Surjective j := by
    intro t
    obtain ⟨b, hb, rfl⟩ := hp.onto t
    obtain ⟨a, rfl⟩ := i.surjective b
    exact ⟨ρ a, hj a ((he a).ge.trans hb)⟩
  exact ⟨RingEquiv.ofBijective j ⟨j.injective, hsurj⟩, hj⟩
end Tree322
namespace Curve322
variable {C R : Type} [Field C] [Field R] [Algebra C R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Place (C : Type) [Field C] [Algebra C R] (v : AbsoluteValue R ℝ) : Prop :=
  IsNonarchimedean v ∧ ∀ a : C, a ≠ 0 → v (algebraMap C R a) = 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def FinPart (C : Type) [Field C] [Algebra C R] (b z : R) : Prop :=
  ∀ v : AbsoluteValue R ℝ, Place C v → v b ≤ 1 → v z ≤ 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def InfPart (C : Type) [Field C] [Algebra C R] (b z : R) : Prop :=
  ∀ v : AbsoluteValue R ℝ, Place C v → 1 < v b → v z ≤ 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Regular (C : Type) [Field C] [Algebra C R] (b h : R) : Prop :=
  ∀ v : AbsoluteValue R ℝ, Place C v →
    (1 < v b → v (b*h) < 1) ∧
    (∀ a : C, v (b-algebraMap C R a) < 1 → v ((b-algebraMap C R a)*h) < 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Irrat (C R : Type) [Field C] [Field R] [Algebra C R] : Prop :=
  ¬ ∃ t : R, Transcendental C t ∧ IntermediateField.adjoin C {t} = ⊤
end Curve322
namespace Param322
open IntermediateField Tree322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_irrational_reduction {D C K : Type} [Field D] [Field C] [Field K]
    [CharZero C] [CharZero K] [Algebra D C] [Algebra C K] [Algebra D K]
    [IsScalarTower D C K] [IsAlgClosed C] [Algebra.IsAlgebraic D C]
    (x : Fin 4 → K) (hg : adjoin C (Set.range x) = ⊤)
    (hs : Geo322.Safe (adjoin D (Set.range x)))
    (n : C) (hsum : (∑ i, x i ^ 4) = algebraMap C K n)
    (v : Space C x)
    (hv : ∀ (g : K ≃ₐ[adjoin D (Set.range x)] K) a, av v (g a) = av v a) :
    ∃ (R : Type) (_ : Field R) (_ : Algebra C R) (ρ : K → R) (j : Fin 4),
      Red (av v) ρ ∧ (∀ c, ρ (algebraMap C K c) = algebraMap C R c) ∧
      (∀ i, av v (x i / x j) ≤ 1) ∧ (∃ i, Transcendental C (ρ (x i / x j))) ∧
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
  refine ⟨R, inferInstance, inferInstance, ρ, j, hr, hρ, hj, ?_⟩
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
namespace Curve322
open IntermediateField
open scoped NNReal
variable {C R : Type} [Field C] [Field R] [Algebra C R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ratFunc_place_two (C : Type) [Field C] :
    ∃ u : AbsoluteValue (RatFunc C) ℝ, Place C u ∧ u RatFunc.X = 2 := by
  classical
  have h₂ : 1 < (2 : ℝ≥0) := by norm_num
  let f (x : RatFunc C) := WithZeroMulInt.toNNReal h₂.ne_zero (RatFunc.inftyValuation C x)
  have hf : IsNonarchimedean f := by
    intro x y
    unfold f
    have hm := (WithZeroMulInt.toNNReal_strictMono h₂).monotone
    rw [← hm.map_max]
    exact hm ((RatFunc.inftyValuation C).map_add x y)
  let u : AbsoluteValue (RatFunc C) ℝ :=
    { toFun := fun x => f x
      map_mul' := by intro x y; simp [f]
      nonneg' := fun _ => NNReal.zero_le_coe
      eq_zero' := by intro x; simp [f]
      , add_le' := fun _ _ => hf.add_le fun _ => bot_le }
  refine ⟨u, ⟨hf, ?_⟩, ?_⟩
  · intro c hc
    change (f (algebraMap C (RatFunc C) c) : ℝ) = 1
    rw [RatFunc.algebraMap_eq_C]
    simp [f, RatFunc.inftyValuation.C C hc]
  · change (f RatFunc.X : ℝ) = 2
    unfold f
    rw [RatFunc.inftyValuation.X, WithZeroMulInt.toNNReal_neg_apply _ (by simp)]
    simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_place_two (a : R) (ha : Transcendental C a)
    [Algebra.IsAlgebraic C⟮a⟯ R] :
    ∃ v : AbsoluteValue R ℝ, Place C v ∧ v a = 2 := by
  obtain ⟨u, ⟨hu, hC⟩, hX⟩ := ratFunc_place_two C
  let e := (RatFunc.algEquivOfTranscendental a ha).symm
  let w : AbsoluteValue C⟮a⟯ ℝ := u.comp e.toRingEquiv.toRingHom.injective
  have hw : IsNonarchimedean w := by
    intro x y
    change u (e (x + y)) ≤ max (u (e x)) (u (e y))
    rw [map_add]
    exact hu _ _
  obtain ⟨v, hv, he⟩ := Tree322.norm_extends C⟮a⟯ R w hw
  refine ⟨v, ⟨hv, ?_⟩, ?_⟩
  · intro c hc
    rw [IsScalarTower.algebraMap_apply C C⟮a⟯ R, he]
    change u (e (algebraMap C C⟮a⟯ c)) = 1
    rw [e.commutes]
    exact hC c hc
  · change v (algebraMap C⟮a⟯ R (AdjoinSimple.gen C a)) = 2
    rw [he]
    change u (e (AdjoinSimple.gen C a)) = 2
    rw [RatFunc.algEquivOfTranscendental_symm_gen]
    exact hX
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem algebraic_change_generator (b : R) (hb : Transcendental C b)
    [Algebra.IsAlgebraic C⟮b⟯ R] (a : R) (ha : Transcendental C a) :
    Algebra.IsAlgebraic C⟮a⟯ R := by
  have hab : IsAlgebraic C⟮b⟯ a := Algebra.IsAlgebraic.isAlgebraic a
  have hba : IsAlgebraic C⟮a⟯ b :=
    isAlgebraic_adjoin_iff.mpr (IsAlgebraic.adjoin_singleton hb ha
      (isAlgebraic_adjoin_iff.mp hab))
  have hle : C⟮b⟯ ≤ C⟮a⟯⟮b⟯.restrictScalars C :=
    adjoin_simple_le_iff.mpr (mem_adjoin_simple_self C⟮a⟯ b)
  haveI : Algebra.IsAlgebraic C⟮a⟯ C⟮a⟯⟮b⟯ := isAlgebraic_adjoin_simple hba.isIntegral
  haveI : Algebra.IsAlgebraic C⟮a⟯⟮b⟯ R :=
    ⟨fun x => IsAlgebraic.tower_top_of_subalgebra_le hle
      (Algebra.IsAlgebraic.isAlgebraic (R := C⟮b⟯) x)⟩
  exact Algebra.IsAlgebraic.trans C⟮a⟯ C⟮a⟯⟮b⟯ R
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem constant_of_bounded [IsAlgClosed C] (b : R) (hb : Transcendental C b)
    [Algebra.IsAlgebraic C⟮b⟯ R] (a : R)
    (h : ∀ v : AbsoluteValue R ℝ, Place C v → v a ≤ 1) :
    ∃ c : C, algebraMap C R c = a := by
  apply IntermediateField.mem_bot.mp
  rw [← IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure C R),
    mem_algebraicClosure_iff]
  by_contra ha
  haveI := algebraic_change_generator b hb a ha
  obtain ⟨v, hv, h₂⟩ := exists_place_two (C := C) a ha
  exact (by norm_num : ¬(2 : ℝ) ≤ 1) (h₂ ▸ h v hv)
end Curve322
namespace Curve322
open Polynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_residue {C R : Type} [Field C] [Field R] [Algebra C R] [IsAlgClosed C]
    (hthin : ∀ a : R, Transcendental C a → Algebra.IsAlgebraic (IntermediateField.adjoin C {a}) R)
    (v : AbsoluteValue R ℝ) (hv : Place C v) (hn : ∃ u, 1 < v u) (x : R) (hx : v x ≤ 1) :
    ∃ c : C, v (x - algebraMap C R c) < 1 := by
  by_contra! h
  have hlin (a : C) : v (x - algebraMap C R a) = 1 := by
    apply le_antisymm _ (h a)
    rw [sub_eq_add_neg]
    refine (hv.1 _ _).trans (max_le hx ?_)
    rw [v.map_neg]
    by_cases ha : a = 0
    · simp [ha]
    exact (hv.2 a ha).le
  have hprod (s : Multiset C) :
      v (aeval x (s.map (X - Polynomial.C ·)).prod) = 1 := by
    induction s using Multiset.induction_on with
    | empty => rw [Multiset.map_zero, Multiset.prod_zero, map_one, map_one]
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_mul, map_sub, aeval_X,
        aeval_C, hlin, ih, one_mul]
  have hpoly (p : C[X]) (hp : p ≠ 0) : v (aeval x p) = 1 := by
    rw [(IsAlgClosed.splits p).eq_prod_roots, map_mul, map_mul, aeval_C,
      hv.2 _ (leadingCoeff_ne_zero.mpr hp), hprod, one_mul]
  have htr : Transcendental C x := by
    rintro ⟨p, hp, hz⟩
    have he := hpoly p hp
    rw [hz, map_zero] at he
    exact zero_ne_one he
  let L := IntermediateField.adjoin C {x}
  have hrat (y : L) : v (algebraMap L R y) ≤ 1 := by
    obtain ⟨p, q, he⟩ := (IntermediateField.mem_adjoin_simple_iff C y.val).mp y.property
    change v y.val ≤ 1
    rw [he, map_div₀]
    by_cases hp : p = 0
    · simp [hp]
    by_cases hq : q = 0
    · simp [hq]
    rw [hpoly p hp, hpoly q hq, div_one]
  let _ : Algebra.IsAlgebraic L R := hthin _ htr
  obtain ⟨u, hu⟩ := hn
  have hi : IsIntegral L u := (Algebra.IsAlgebraic.isAlgebraic (R := L) u).isIntegral
  obtain ⟨i, _, hm⟩ := Tree322.av_monic_bound u hi v hv.1 hu
  exact hu.not_ge (hm.trans (hrat _))
end Curve322
namespace Curve322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pole_cancel {C R : Type} [Field C] [Field R] [Algebra C R] [IsAlgClosed C]
    (hthin : ∀ a : R, Transcendental C a → Algebra.IsAlgebraic (IntermediateField.adjoin C {a}) R)
    (hconst : ∀ a : R, (∀ w, Place C w → w a ≤ 1) → ∃ c : C, algebraMap C R c = a)
    (v : AbsoluteValue R ℝ) (hv : Place C v) (t : R) (ht : 1 < v t)
    (hmin : ∀ z : R, 1 < v z → v t ≤ v z)
    (hone : ∀ w, Place C w → 1 < w t → AbsoluteValue.IsEquiv v w)
    (x : R) (hx : FinPart C t x) : x ∈ IntermediateField.adjoin C {t} := by
  let L := IntermediateField.adjoin C {t}
  have htpos : 0 < v t := zero_lt_one.trans ht
  have ht0 : t ≠ 0 := by
    intro he
    rw [he, map_zero] at htpos
    exact lt_irrefl _ htpos
  have aux (n : ℕ) (y : R) (hy : FinPart C t y) (h : v y ≤ v t ^ n) : y ∈ L := by
    induction n generalizing y with
    | zero =>
      rw [pow_zero] at h
      have hall (w : AbsoluteValue R ℝ) (hw : Place C w) : w y ≤ 1 := by
        rcases le_or_gt (w t) 1 with hw' | hw'
        · exact hy w hw hw'
        exact (hone w hw hw').le_one_iff.mp h
      obtain ⟨c, hc⟩ := hconst y hall
      rw [← hc]
      exact L.algebraMap_mem c
    | succ n ih =>
      have hdiv : v (y / t ^ (n + 1)) ≤ 1 := by
        rw [map_div₀, map_pow, div_le_one₀ (pow_pos htpos _)]
        exact h
      obtain ⟨c, hc⟩ := exists_residue hthin v hv ⟨t, ht⟩ _ hdiv
      let r := y / t ^ (n + 1) - algebraMap C R c
      have hrt : v (r * t) ≤ 1 := by
        by_contra! hgt
        have hle := hmin _ hgt
        rw [map_mul] at hle
        exact (mul_lt_of_lt_one_left htpos hc).not_ge hle
      let a := algebraMap C R c * t ^ (n + 1)
      have he : y - a = r * t * t ^ n := by
        rw [mul_assoc, ← pow_succ']
        unfold r a
        rw [sub_mul, div_mul_cancel₀ _ (pow_ne_zero _ ht0)]
      have hsmall : v (y - a) ≤ v t ^ n := by
        rw [he, map_mul, map_pow]
        exact mul_le_of_le_one_left (pow_nonneg (v.nonneg t) n) hrt
      have hfin : FinPart C t (y - a) := by
        intro w hw hw'
        rw [sub_eq_add_neg]
        refine (hw.1 _ _).trans (max_le (hy _ hw hw') ?_)
        unfold a
        rw [w.map_neg, map_mul, map_pow]
        by_cases hc0 : c = 0
        · simp [hc0]
        rw [hw.2 c hc0, one_mul]
        exact pow_le_one₀ (w.nonneg t) hw'
      have ha : a ∈ L := L.mul_mem (L.algebraMap_mem c)
        (pow_mem (IntermediateField.mem_adjoin_simple_self C t) (n + 1))
      exact (sub_add_cancel y a) ▸ L.add_mem (ih _ hfin hsmall) ha
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (v x) ht
  exact aux n x hx hn.le
end Curve322
namespace Curve322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem factorial_value_in_base (K : Type) {R : Type} [Field K] [Field R] [Algebra K R]
    [FiniteDimensional K R] (v : AbsoluteValue R ℝ) (hv : IsNonarchimedean v)
    (x : R) (hx : x ≠ 0) :
    ∃ y : K, y ≠ 0 ∧ v x ^ (Module.finrank K R).factorial = v (algebraMap K R y) := by
  let p := minpoly K x
  have hp : p ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  let f (i : ℕ) := algebraMap K R (p.coeff i) * x ^ i
  have hsum : ∑ i ∈ p.support, f i = 0 := by
    have hr : Polynomial.aeval x p = 0 := minpoly.aeval K x
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hr
    exact hr
  have hc (i : ℕ) (hi : i ∈ p.support) : algebraMap K R (p.coeff i) ≠ 0 :=
    (map_ne_zero (algebraMap K R)).mpr (Polynomial.mem_support_iff.mp hi)
  have hpair : ∃ i ∈ p.support, ∃ j ∈ p.support, i < j ∧ v (f i) = v (f j) := by
    obtain ⟨j, hj, hmax⟩ := p.support.exists_max_image (fun i => v (f i))
      (Polynomial.support_nonempty.mpr hp)
    by_contra hn
    have hstrict : ∀ i ∈ p.support, i ≠ j → v (f i) < v (f j) := by
      intro i hi hne
      refine lt_of_le_of_ne (hmax i hi) ?_
      intro he
      rcases lt_or_gt_of_ne hne with h | h
      · exact hn ⟨i, hi, j, hj, h, he⟩
      · exact hn ⟨j, hj, i, hi, h, he.symm⟩
    have he := hv.apply_sum_eq_of_lt (g := f) v.map_neg hj hstrict
    rw [hsum, map_zero] at he
    exact (v.ne_zero_iff.mpr (mul_ne_zero (hc j hj) (pow_ne_zero j hx))) he.symm
  obtain ⟨i, hi, j, hj, hij, he⟩ := hpair
  have heq : v (x ^ (j - i)) = v (algebraMap K R (p.coeff i / p.coeff j)) := by
    rw [pow_sub₀ x hx hij.le, ← div_eq_mul_inv, map_div₀, map_div₀, map_div₀]
    rw [div_eq_div_iff (v.ne_zero_iff.mpr (pow_ne_zero i hx))
      (v.ne_zero_iff.mpr (hc j hj)), mul_comm (v (x ^ j))]
    simpa only [f, map_mul] using he.symm
  have hjle : j ≤ Module.finrank K R :=
    (Polynomial.le_natDegree_of_mem_supp _ hj).trans (minpoly.natDegree_le x)
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hij) ((Nat.sub_le j i).trans hjle)
  refine ⟨(p.coeff i / p.coeff j) ^ k,
    pow_ne_zero k (div_ne_zero (Polynomial.mem_support_iff.mp hi)
      (Polynomial.mem_support_iff.mp hj)), ?_⟩
  rw [hk, pow_mul, ← map_pow, heq, map_pow (algebraMap K R), map_pow v]
variable {C R : Type} [Field C] [Field R] [Algebra C R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_least_pole (b : R) (_hb : Transcendental C b)
    [FiniteDimensional (IntermediateField.adjoin C {b}) R]
    (v : AbsoluteValue R ℝ) (hv : Place C v) (h : v b = 2)
    (hp : ∀ z : R, z ∈ IntermediateField.adjoin C {b} → z ≠ 0 → ∃ m : ℤ, v z = (v b)^m) :
    ∃ t : R, 1 < v t ∧ ∀ z : R, 1 < v z → v t ≤ v z := by
  classical
  let K := IntermediateField.adjoin C {b}
  let d := (Module.finrank K R).factorial
  have hd : d ≠ 0 := Nat.factorial_ne_zero _
  have h1 : 1 < v b := by rw [h]; norm_num
  have hpow (x : R) (hx : 1 < v x) : ∃ n : ℕ, v x ^ d = (v b)^n := by
    have hx0 : x ≠ 0 := v.ne_zero_iff.mp (zero_lt_one.trans hx).ne'
    obtain ⟨y, hy, he⟩ := factorial_value_in_base K v hv.1 x hx0
    obtain ⟨m, hm⟩ := hp (algebraMap K R y) y.property ((map_ne_zero _).mpr hy)
    have heq : v x ^ d = (v b)^m := he.trans hm
    have hpos : 0 < m := (one_lt_zpow_iff_right₀ h1).mp (heq ▸ one_lt_pow₀ hx hd)
    exact ⟨m.toNat, by rw [heq, ← zpow_natCast, Int.toNat_of_nonneg hpos.le]⟩
  have hex : ∃ n : ℕ, ∃ t : R, 1 < v t ∧ v t ^ d = (v b)^n := ⟨d, b, h1, rfl⟩
  obtain ⟨t, ht, he⟩ := Nat.find_spec hex
  refine ⟨t, ht, fun z hz => ?_⟩
  obtain ⟨n, hn⟩ := hpow z hz
  apply (pow_le_pow_iff_left₀ (v.nonneg t) (v.nonneg z) hd).mp
  rw [he, hn]
  exact pow_le_pow_right₀ h1.le (Nat.find_min' hex ⟨z, hz, hn⟩)
end Curve322
namespace Curve322
open Polynomial
variable {C R : Type} [Field C] [Field R] [Algebra C R] {b : R}
  {u v : AbsoluteValue R ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem inf_aeval (hv : Place C v) (h : 1 < v b) (p : C[X]) (hp : p ≠ 0) :
    v (aeval b p) = (v b) ^ p.natDegree := by
  induction p using Polynomial.recOnHorner with
  | M0 => exact (hp rfl).elim
  | MC p a h0 ha ih =>
    by_cases he : p = 0
    · rw [he, zero_add, aeval_C, hv.2 a ha, natDegree_C, pow_zero]
    have hd : p.natDegree ≠ 0 := by
      intro hd
      exact he ((eq_C_of_natDegree_eq_zero hd).trans (by rw [h0, map_zero]))
    have hlt : v (algebraMap C R a) < v (aeval b p) := by
      rw [hv.2 a ha, ih he]
      exact one_lt_pow₀ h hd
    rw [map_add, aeval_C, hv.1.add_eq_left_of_lt v.map_neg hlt, ih he, natDegree_add_C]
  | MX p he ih =>
    rw [map_mul, aeval_X, map_mul, ih he, natDegree_mul_X he, pow_succ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem inf_adjoin_zpow (hv : Place C v) (h : 1 < v b) (z : R)
    (hz : z ∈ IntermediateField.adjoin C {b}) (hne : z ≠ 0) :
    ∃ m : ℤ, v z = (v b) ^ m := by
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff C z).mp hz
  obtain ⟨hp, hq⟩ := div_ne_zero_iff.mp hne
  have hp' : p ≠ 0 := fun e => hp (e ▸ map_zero _)
  have hq' : q ≠ 0 := fun e => hq (e ▸ map_zero _)
  refine ⟨(p.natDegree : ℤ) - q.natDegree, ?_⟩
  rw [map_div₀, inf_aeval hv h p hp', inf_aeval hv h q hq',
    zpow_sub₀ (zero_lt_one.trans h).ne', zpow_natCast, zpow_natCast]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem inf_adjoin_eq (hu : Place C u) (hv : Place C v) (h : 1 < v b)
    (he : u b = v b) (z : R) (hz : z ∈ IntermediateField.adjoin C {b}) :
    u z = v z := by
  have h' : 1 < u b := he.symm ▸ h
  have hpoly (p : C[X]) : u (aeval b p) = v (aeval b p) := by
    by_cases hp : p = 0
    · rw [hp, map_zero, map_zero, map_zero]
    rw [inf_aeval hu h' p hp, inf_aeval hv h p hp, he]
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff C z).mp hz
  rw [map_div₀, map_div₀, hpoly p, hpoly q]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem inf_equiv_space (hv : Place C v) (h : 1 < v b) :
    ∃ w : Tree322.Space C (fun _ : Fin 4 => b), v.IsEquiv (Tree322.av w) := by
  let t := Real.logb (v b) 2
  have ht : 0 < t := Real.logb_pos h one_lt_two
  let f : R → ℝ := fun x => (v x) ^ t
  have hf (x : R) : 0 ≤ f x := Real.rpow_nonneg (v.nonneg x) _
  have hle (x y : R) : f x ≤ f y ↔ v x ≤ v y :=
    Real.rpow_le_rpow_iff (v.nonneg x) (v.nonneg y) ht
  have hn : IsNonarchimedean f := by
    intro x y
    rw [le_max_iff, hle, hle, ← le_max_iff]
    exact hv.1 _ _
  let a : AbsoluteValue R ℝ :=
    { toFun := f
      map_mul' := fun x y => by
        unfold f
        rw [map_mul, Real.mul_rpow (v.nonneg x) (v.nonneg y)]
      nonneg' := hf
      eq_zero' := fun x => by
        unfold f
        rw [Real.rpow_eq_zero_iff_of_nonneg (v.nonneg x), and_iff_left ht.ne', v.eq_zero]
      , add_le' := fun _ _ => IsNonarchimedean.add_le hf hn }
  have hc : f b = 2 := Real.rpow_logb (zero_lt_one.trans h) h.ne' zero_lt_two
  have htr (c : C) (hc' : c ≠ 0) : f (algebraMap C R c) = 1 := by
    unfold f
    rw [hv.2 c hc', Real.one_rpow]
  let w : Tree322.Space C (fun _ : Fin 4 => b) :=
    ⟨f, ⟨a, hn, rfl⟩, htr, fun _ => hc.le, 0, hc⟩
  refine ⟨w, ?_⟩
  intro x y
  rw [Tree322.av_eq, Tree322.av_eq]
  exact (hle x y).symm
end Curve322
namespace Curve322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_approx {R : Type} [Field R] (S : Set (AbsoluteValue R ℝ))
    (hs : S.Finite) (v : AbsoluteValue R ℝ) (hv : v ∈ S)
    (b : R) (hb : 1 < v b) (hfix : ∀ w ∈ S, w b = v b)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ e : R, v (e - 1) < ε ∧ ∀ w ∈ S, w ≠ v → w e < ε := by
  classical
  let : Fintype S := hs.fintype
  have hlarge (i : S) : 1 < i.val b := by rw [hfix _ i.property]; exact hb
  have hnt (i : S) : i.val.IsNontrivial :=
    ⟨b, i.val.pos_iff.mp (zero_lt_one.trans (hlarge i)), (hlarge i).ne'⟩
  have hp : Pairwise fun i j : S => ¬i.val.IsEquiv j.val := by
    intro i j hij he
    obtain ⟨c, _, hc⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp he
    have hc1 : c = 1 := by
      apply (Real.rpow_right_inj (zero_lt_one.trans (hlarge i)) (hlarge i).ne').mp
      rw [Real.rpow_one, funext_iff.mp hc b, hfix _ j.property, hfix _ i.property]
    apply hij
    apply Subtype.ext
    apply AbsoluteValue.ext
    intro x
    simpa only [hc1, Real.rpow_one] using funext_iff.mp hc x
  let z : (i : S) → WithAbs i.val :=
    fun i => WithAbs.toAbs i.val (if i.val = v then 1 else 0)
  obtain ⟨e, he⟩ := Metric.denseRange_iff.mp
    (AbsoluteValue.denseRange_algebraMap_pi (v := fun i : S => i.val) hnt hp) z ε hε
  have h (i : S) : i.val (e - (if i.val = v then 1 else 0)) < ε := by
    have hi := (dist_pi_lt_iff hε).mp he i
    rw [dist_comm, dist_eq_norm] at hi
    exact hi
  refine ⟨e, ?_, fun w hw hne => ?_⟩
  · simpa using h ⟨v, hv⟩
  · simpa [hne] using h ⟨w, hw⟩
end Curve322
namespace Curve322
variable {C R : Type} [Field C] [Field R] [Algebra C R] [CharZero C]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_single_pole (b : R) (hb : Transcendental C b)
    [FiniteDimensional (IntermediateField.adjoin C {b}) R] :
    ∃ (v : AbsoluteValue R ℝ) (z : R), Place C v ∧ v b = 2 ∧ 1 < v z ∧
      (∀ x : R, 1 < v x → v z ≤ v x) ∧
      ∀ w : AbsoluteValue R ℝ, Place C w → w b = 2 → w ≠ v → w z ≤ 1 := by
  let S := {w : AbsoluteValue R ℝ | Place C w ∧ w b = 2}
  obtain ⟨⟨p⟩, hfin⟩ := Tree322.finite_level hb
  let v := Tree322.av p
  have hv : Place C v := by
    refine ⟨Tree322.av_nonarch p, fun c hc => ?_⟩
    exact (Tree322.av_eq p _).trans (p.property.triv c hc)
  have h : v b = 2 := by
    obtain ⟨_, he⟩ := p.property.sat
    exact (Tree322.av_eq p b).trans he
  have hvs : v ∈ S := ⟨hv, h⟩
  have hs : S.Finite := by
    refine (Set.finite_range (fun q : Tree322.Space C (fun _ : Fin 4 => b) =>
      Tree322.av q)).subset ?_
    intro w hw
    let q : Tree322.Space C (fun _ : Fin 4 => b) :=
      ⟨w, ⟨w, hw.1.1, rfl⟩, hw.1.2, fun _ => hw.2.le, 0, hw.2⟩
    exact ⟨q, AbsoluteValue.ext (Tree322.av_eq q)⟩
  have hbv : 1 < v b := h.symm ▸ one_lt_two
  obtain ⟨t, ht, hmin⟩ := exists_least_pole b hb v hv h (inf_adjoin_zpow hv hbv)
  obtain ⟨u, _, hmax⟩ := Set.exists_max_image S (fun w => w t) hs ⟨v, hvs⟩
  have hu : 1 < u t := ht.trans_le (hmax v hvs)
  have hu0 : 0 < u t := zero_lt_one.trans hu
  obtain ⟨e, he, he'⟩ := finite_approx S hs v hvs b hbv
    (fun w hw => hw.2.trans h.symm) (u t)⁻¹ (inv_pos.mpr hu0)
  have hev : v (e - 1) < v 1 := by
    rw [map_one]
    exact he.trans (inv_lt_one_of_one_lt₀ hu)
  have heq : v e = 1 := by
    simpa only [sub_add_cancel, map_one] using hv.1.add_eq_right_of_lt v.map_neg hev
  have hval : v (t * e) = v t := by rw [map_mul, heq, mul_one]
  refine ⟨v, t * e, hv, h, hval.symm ▸ ht, fun x hx => hval.le.trans (hmin x hx), ?_⟩
  intro w hw hwb hne
  have hws : w ∈ S := ⟨hw, hwb⟩
  rw [map_mul]
  exact (mul_le_mul (hmax w hws) (he' w hws hne).le (w.nonneg e) hu0.le).trans_eq
    (mul_inv_cancel₀ hu0.ne')
end Curve322
namespace Curve322
open Filter Polynomial Tree322
variable {C R : Type} [Field C] [Field R] [Algebra C R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_infPart_div_pow [CharZero C] (b : R) (hb : Transcendental C b)
    [FiniteDimensional (IntermediateField.adjoin C {b}) R] (z : R) :
    ∀ᶠ n : ℕ in atTop, InfPart C b (z / b ^ (n + 1)) := by
  letI : Finite (Space C (fun _ : Fin 4 => b)) := (finite_level hb).2
  have bound : ∀ᶠ n : ℕ in atTop, ∀ w : Space C (fun _ : Fin 4 => b),
      av w z ≤ (2 : ℝ) ^ n := by
    apply eventually_all.mpr
    intro w
    exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually (eventually_ge_atTop _)
  filter_upwards [bound] with n hn
  intro v hv h
  obtain ⟨w, hw⟩ := inf_equiv_space hv h
  obtain ⟨_, hs⟩ := w.property.sat
  have hwb : av w b = 2 := (av_eq w b).trans hs
  apply hw.le_one_iff.mpr
  rw [map_div₀, map_pow, hwb, div_le_one (pow_pos zero_lt_two _)]
  exact (hn w).trans (pow_le_pow_right₀ one_lt_two.le (Nat.le_succ n))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_aeval_mul_div_pow {b : R} (_v0 : Space C (fun _ : Fin 4 => b))
    (p : C[X]) (hp : p ≠ 0) (z : R) (v : Space C (fun _ : Fin 4 => b)) :
    av v (aeval b p * z / b ^ p.natDegree) = av v z := by
  obtain ⟨_, hs⟩ := v.property.sat
  have hvb : av v b = 2 := (av_eq v b).trans hs
  have hv : Place C (av v) :=
    ⟨av_nonarch v, fun a ha => (av_eq v _).trans (v.property.triv a ha)⟩
  have h : 1 < av v b := hvb.symm ▸ one_lt_two
  rw [map_div₀, map_mul, map_pow, inf_aeval hv h p hp]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (zero_lt_one.trans h).ne')
end Curve322
namespace Curve322
open Polynomial
variable {R : Type} [Field R] (C : Type) [Field C] [Algebra C R] (b : R)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finPart_den_poly (p : Polynomial C) : FinPart C b (aeval b p) := by
  intro v hv hb
  have hc (c : C) : v (algebraMap C R c) ≤ 1 := by
    by_cases h : c = 0
    · simp [h]
    · exact (hv.2 c h).le
  obtain ⟨i, _, hi⟩ := hv.1.finset_image_add (fun j ↦ p.coeff j • b ^ j)
    (Finset.range (p.natDegree + 1)) (fun x ↦ by rw [map_zero]; exact v.nonneg x)
  rw [aeval_eq_sum_range]
  refine hi.trans ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact (mul_le_of_le_one_left (pow_nonneg (v.nonneg _) i) (hc _)).trans
    (pow_le_one₀ (v.nonneg _) hb)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finPart_den_integral (z : R) (hz : IsIntegral (Algebra.adjoin C {b}) z) :
    FinPart C b z := by
  intro v hv hb
  have hc (c : Algebra.adjoin C {b}) : v (algebraMap (Algebra.adjoin C {b}) R c) ≤ 1 := by
    obtain ⟨p, hp⟩ := Algebra.adjoin_eq_exists_aeval C b c
    change v (c : R) ≤ 1
    rw [← hp]
    exact finPart_den_poly C b p v hv hb
  obtain ⟨p, hp, he⟩ := hz
  change aeval z p = 0 at he
  by_contra! h
  have ht (j : ℕ) (hj : j ∈ Finset.range (p.natDegree + 1)) (hne : j ≠ p.natDegree) :
      v (p.coeff j • z ^ j) < v (p.coeff p.natDegree • z ^ p.natDegree) := by
    have hj' : j < p.natDegree := lt_of_le_of_ne (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hj)) hne
    rw [hp.coeff_natDegree, one_smul, Algebra.smul_def, map_mul, map_pow, map_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (v.nonneg z) _) (hc _)).trans_lt
      (pow_lt_pow_right₀ h hj')
  have heq := hv.1.apply_sum_eq_of_lt (fun j ↦ p.coeff j • z ^ j) v.map_neg
    (Finset.mem_range.mpr (Nat.lt_succ_self p.natDegree)) ht
  rw [← aeval_eq_sum_range, he, map_zero, hp.coeff_natDegree, one_smul, map_pow] at heq
  exact (pow_pos (zero_lt_one.trans h) p.natDegree).ne heq
open scoped IntermediateField.algebraAdjoinAdjoin in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_finPart_den [FiniteDimensional (IntermediateField.adjoin C {b}) R] (z : R) :
    ∃ p : Polynomial C, p ≠ 0 ∧ FinPart C b (aeval b p * z) := by
  have hz : IsAlgebraic (Algebra.adjoin C {b}) z :=
    (IsFractionRing.isAlgebraic_iff _ (IntermediateField.adjoin C {b}) R).mpr
      (Algebra.IsAlgebraic.isAlgebraic z)
  obtain ⟨c, hc, h⟩ := hz.exists_integral_multiple
  obtain ⟨p, hp⟩ := Algebra.adjoin_eq_exists_aeval C b c
  refine ⟨p, ?_, ?_⟩
  · intro h0
    apply hc
    apply Subtype.ext
    rw [← hp, h0, map_zero]
    rfl
  · rw [hp]
    exact finPart_den_integral C b _ h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_finPart_den_at [FiniteDimensional (IntermediateField.adjoin C {b}) R]
    (a : C) (z : R) (hz : ∀ v : AbsoluteValue R ℝ, Place C v →
      v (b - algebraMap C R a) < 1 → v z ≤ 1) :
    ∃ p : Polynomial C, p.eval a ≠ 0 ∧ FinPart C b (aeval b p * z) := by
  obtain ⟨p, hp, h⟩ := exists_finPart_den C b z
  obtain ⟨q, hq, hqa⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp a
  refine ⟨q, fun he ↦ hqa (dvd_iff_isRoot.mpr he), ?_⟩
  intro v hv hb
  rcases lt_or_ge (v (b - algebraMap C R a)) 1 with ha | ha
  · rw [map_mul]
    exact (mul_le_of_le_one_left (v.nonneg z) (finPart_den_poly C b q v hv hb)).trans
      (hz v hv ha)
  · have h' := h v hv hb
    rw [hq, map_mul (aeval b), map_pow, map_sub, aeval_X, aeval_C,
      mul_assoc, map_mul, map_pow] at h'
    exact (le_mul_of_one_le_left (v.nonneg _) (one_le_pow₀ ha)).trans h'
end Curve322

