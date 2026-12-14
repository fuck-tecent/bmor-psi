import Conjectures.Goldbach.Ogp14SecondUnion14.ScaleCusp

open OAI.NumberTheory.Transcendence Arith Local WeierstrassCurve Affine FiniteLevel ArtinTwo Polynomial Finset
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

variable {prime : Nat.Primes}

lemma avoid_residues (emb : EmbP prime) (roots : Multiset qbar) :
    ∃ val : locIntegers prime, ∀ root ∈ roots, max 1 ‖emb root‖ ≤ ‖val.val - emb root‖ := by
  obtain ⟨residue,out⟩ := Infinite.exists_notMem_finset (roots.toFinset.image (rho emb))
  obtain ⟨val,rfl⟩ := IsLocalRing.residue_surjective (R := locIntegers prime) residue
  refine ⟨val,fun root mem => ?_⟩
  by_cases low : ‖emb root‖ ≤ 1
  · rw [max_eq_left low]
    by_contra! close
    have zero : IsLocalRing.residue (locIntegers prime) (val - smallLift emb root) = 0 := by
      apply (small_residue _).mpr
      simpa [lift_eq emb low] using close
    rw [map_sub,sub_eq_zero] at zero
    exact out (mem_image.mpr ⟨root,Multiset.mem_toFinset.mpr mem,zero.symm⟩)
  · have high := lt_of_not_ge low
    have ne : ‖val.val‖ ≠ ‖-emb root‖ := by rw [norm_neg]; exact ((norm_le_one val).trans_lt high).ne
    rw [sub_eq_add_neg,IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm ne,norm_neg,max_eq_right high.le]
    exact le_max_right ..

lemma roots_prod_bound (emb : EmbP prime) (val : Qpbar prime.val) (roots : Multiset qbar)
    (chosen : Finset qbar) (inside : ∀ root ∈ chosen, root ∈ roots)
    (large : ∀ root ∈ roots, max 1 ‖emb root‖ ≤ ‖val - emb root‖) :
    ∏ root ∈ chosen, ‖emb root‖ ≤ ‖(roots.map fun root => val - emb root).prod‖ := by
  induction roots using Multiset.induction_on generalizing chosen with
  | empty =>
    have zero : chosen = ∅ := eq_empty_of_forall_notMem fun root mem => Multiset.notMem_zero _ (inside root mem)
    simp [zero]
  | cons root rest ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,norm_mul]
    have bound := large root (Multiset.mem_cons_self ..)
    have tail (other : qbar) (mem : other ∈ rest) := large other (Multiset.mem_cons_of_mem mem)
    by_cases mem : root ∈ chosen
    · rw [← mul_prod_erase chosen _ mem]
      refine mul_le_mul ((le_max_right _ _).trans bound) (ih _ ?_ tail)
        (prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
      intro other belong
      obtain ⟨diff,inSet⟩ := mem_erase.mp belong
      exact (Multiset.mem_cons.mp (inside _ inSet)).resolve_left diff
    · have subset (other : qbar) (belong : other ∈ chosen) : other ∈ rest :=
        (Multiset.mem_cons.mp (inside _ belong)).resolve_left fun eq => mem (eq ▸ belong)
      exact (ih chosen subset tail).trans (le_mul_of_one_le_left (norm_nonneg _) ((le_max_left _ _).trans bound))

lemma integral_product (emb : EmbP prime) (poly : Polynomial ℤ) (chosen : Finset qbar)
    (inside : ∀ root ∈ chosen, root ∈ (poly.map (Int.castRingHom qbar)).roots) :
    ‖emb (poly.map (Int.castRingHom qbar)).leadingCoeff‖ * ∏ root ∈ chosen, ‖emb root‖ ≤ 1 := by
  let mapped := poly.map (Int.castRingHom qbar)
  obtain ⟨val,large⟩ := avoid_residues emb mapped.roots
  have eq : mapped.map emb = (poly.map (Int.castRingHom (locIntegers prime))).map (locIntegers prime).subtype := by
    unfold mapped
    rw [Polynomial.map_map,Polynomial.map_map,RingHom.ext_int (emb.comp (Int.castRingHom qbar))
      ((locIntegers prime).subtype.comp (Int.castRingHom (locIntegers prime)))]
  have bound : ‖eval val.val (mapped.map emb)‖ ≤ 1 := by
    rw [eq]
    change ‖eval ((locIntegers prime).subtype val) _‖ ≤ 1
    rw [eval_map_apply]
    exact norm_le_one (eval val (poly.map (Int.castRingHom (locIntegers prime))))
  rw [(IsAlgClosed.splits mapped).eq_prod_roots] at bound
  rw [Polynomial.map_mul,Polynomial.map_C,eval_mul,eval_C,norm_mul] at bound
  have prod : eval val.val (Polynomial.map emb (mapped.roots.map (fun root => X - C root)).prod) =
      (mapped.roots.map fun root => val.val - emb root).prod := by
    generalize mapped.roots = roots
    induction roots using Multiset.induction_on with
    | empty => simp
    | cons root rest ih => simp only [Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,eval_mul,
        Polynomial.map_sub,Polynomial.map_C,Polynomial.map_X,eval_sub,eval_X,eval_C,ih]
  rw [prod] at bound
  exact (mul_le_mul_of_nonneg_left (roots_prod_bound emb val.val mapped.roots chosen inside large)
    (norm_nonneg _)).trans bound

lemma division_bound (emb : EmbP prime) (odd : Odd prime.val) (chosen : Finset qbar)
    (inside : ∀ absc ∈ chosen, ∃ ord, ∃ good : geometric.Nonsingular absc ord,
      prime.val • Point.some absc ord good = 0) :
    ‖(prime.val : Qpbar prime.val)‖ * ∏ absc ∈ chosen, ‖emb absc‖ ≤ 1 := by
  have eq : (model.preΨ' prime.val).map (Int.castRingHom qbar) = WeierstrassCurve.preΨ' geometric prime.val := by
    rw [geometric_eq_map,map_preΨ']
  have unit : (prime.val : qbar) ≠ 0 := Nat.cast_ne_zero.mpr prime.property.ne_zero
  have notEven := Nat.not_even_iff_odd.mpr odd
  have bound := integral_product emb (model.preΨ' prime.val) chosen
  rw [eq,leadingCoeff_preΨ' _ unit,ite_eq_right notEven,map_natCast] at bound
  apply bound
  intro absc mem
  obtain ⟨ord,good,zero⟩ := inside absc mem
  have root := (WeierstrassCurve.eval_ΨSq_eq_zero_iff_zsmul_eq_zero geometric good (prime.val : ℤ)).mpr
    (zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mpr (by rwa [natCast_zsmul]))
  rw [ΨSq_ofNat,ite_eq_right notEven,mul_one,eval_pow,sq_eq_zero_iff] at root
  exact (mem_roots (preΨ'_ne_zero geometric unit)).mpr root

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
