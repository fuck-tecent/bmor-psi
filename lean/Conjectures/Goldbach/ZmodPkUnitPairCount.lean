import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod

theorem Conjectures.Goldbach.ZmodPkUnitPairCount : (by
    classical
    exact ∀ (p k a : ℕ) [NeZero (p ^ k)], p.Prime → 1 ≤ k → a < p ^ k →
      (Finset.univ.filter (fun pq : ZMod (p ^ k) × ZMod (p ^ k) =>
        IsUnit pq.1 ∧ IsUnit pq.2 ∧ pq.1 + pq.2 = (a : ZMod (p ^ k)))).card =
        if a % p = 0 then p ^ (k - 1) * (p - 1) else p ^ (k - 1) * (p - 2)) := by
  classical
  intro p k a _ hp hk _
  let : NeZero p := ⟨hp.ne_zero⟩
  let n := p ^ (k - 1)
  let R := ZMod (p ^ k)
  let A : R := a
  let B : ZMod p := a
  have hs : p ^ k = n * p := by
    dsimp [n]
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have hdiv (m : ℕ) : m / p < n ↔ m < p ^ k := by
    rw [Nat.div_lt_iff_lt_mul hp.pos, hs]
  let reduce : R →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)
  have hreduce (x : R) : reduce x = (x.val : ZMod p) := (ZMod.castHom_apply x).trans (ZMod.cast_eq_val x)
  have hunit (x : R) : IsUnit x ↔ reduce x ≠ 0 := by
    rw [hreduce, ne_eq, ZMod.natCast_eq_zero_iff]
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)
  let D (r : ZMod p) : Prop := r ≠ 0 ∧ r ≠ B
  have hsolution (x : R) : IsUnit x ∧ IsUnit (A - x) ↔ D (reduce x) := by
    change (IsUnit x ∧ IsUnit ((a : R) - x)) ↔ reduce x ≠ 0 ∧ reduce x ≠ (a : ZMod p)
    rw [hunit, hunit, map_sub, map_natCast, sub_ne_zero]
    exact and_congr_right (fun _ => ne_comm)
  let solutions := {z : R × R // IsUnit z.1 ∧ IsUnit z.2 ∧ z.1 + z.2 = A}
  let admissible := {x : R // D (reduce x)}
  let pairEquiv : solutions ≃ admissible :=
    { toFun := fun z => ⟨z.val.1, (hsolution _).mp
        ⟨z.prop.1, by
          have hy : z.val.2 = A - z.val.1 := eq_sub_of_add_eq (by simpa [add_comm] using z.prop.2.2)
          rw [← hy]
          exact z.prop.2.1⟩⟩
      invFun := fun x => ⟨(x.val, A - x.val), (hsolution _).mpr x.prop |>.1,
        (hsolution _).mpr x.prop |>.2, by rw [add_comm x.val, sub_add_cancel]⟩
      left_inv := by
        intro z
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · change A - z.val.1 = z.val.2
          exact (eq_sub_of_add_eq (by simpa [add_comm] using z.prop.2.2)).symm
      right_inv := fun _ => rfl }
  let split : R ≃ ZMod p × Fin n := Equiv.ofBijective
    (fun x : R => (reduce x, ⟨x.val / p, (hdiv _).mpr x.val_lt⟩))
    (by
      constructor
      · intro x y hxy
        apply ZMod.val_injective (p ^ k)
        apply (Nat.residueClassesEquiv p).injective
        exact Prod.ext
          (by simpa [hreduce, Nat.residueClassesEquiv] using congrArg Prod.fst hxy)
          (congrArg (fun t : ZMod p × Fin n => t.2.val) hxy)
      · rintro ⟨r, i⟩
        let e := Nat.residueClassesEquiv p
        let m := e.symm (r, i.val)
        have hm : e m = (r, i.val) := e.apply_symm_apply _
        have hmdiv : m / p = i.val := congrArg Prod.snd hm
        have hmlt : m < p ^ k := (hdiv m).mp (by rw [hmdiv]; exact i.isLt)
        refine ⟨(m : R), Prod.ext ?_ (Fin.ext ?_)⟩
        · change reduce (m : R) = r
          rw [map_natCast]
          exact congrArg Prod.fst hm
        · change (m : R).val / p = i.val
          rw [ZMod.val_natCast_of_lt hmlt, hmdiv])
  let splitAdmissible : admissible ≃ {r : ZMod p // D r} × Fin n :=
    (split.subtypeEquiv (q := fun t => D t.1) (fun _ => Iff.rfl)).trans
      { toFun := fun t => (⟨t.val.1, t.prop⟩, t.val.2)
        invFun := fun t => ⟨(t.1.val, t.2), t.1.prop⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hcount : Fintype.card solutions = Fintype.card {r : ZMod p // D r} * n := by
    rw [Fintype.card_congr (pairEquiv.trans splitAdmissible), Fintype.card_prod, Fintype.card_fin]
  change (Finset.univ.filter (fun z : R × R =>
    IsUnit z.1 ∧ IsUnit z.2 ∧ z.1 + z.2 = A)).card = _
  rw [← Fintype.card_subtype, show Fintype.card solutions = _ from hcount, mul_comm]
  have hzero : B = 0 ↔ a % p = 0 := by
    rw [← ZMod.val_eq_zero B, show B.val = a % p from ZMod.val_natCast p a]
  have hset : (Finset.univ.filter D : Finset (ZMod p)) =
      (Finset.univ.erase 0).erase B := by
    ext r
    simp [D, and_comm]
  rw [Fintype.card_subtype, hset]
  have hone : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  by_cases hB : B = 0
  · rw [hB, Finset.erase_idem, hone, ite_eq_left (hzero.mp hB)]
  · rw [Finset.card_erase_of_mem (show B ∈ (Finset.univ : Finset (ZMod p)).erase 0 by simp [hB]), hone, ite_eq_right (mt hzero.mpr hB)]
    congr 1
