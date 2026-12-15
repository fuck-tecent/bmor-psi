import Mathlib

namespace Conjectures.Goldbach.FfsumCrt_aux
open Polynomial
abbrev R := Polynomial (ZMod 3)
abbrev M (d : ℕ) := {p : R // p.Monic ∧ p.natDegree = d}
abbrev V (d : ℕ) := Fin d → ZMod 3

lemma vc (d : ℕ) : Nat.card (V d) = 3^d := by
  rw [Nat.card_fun]
  simp [Nat.card_eq_fintype_card, ZMod.card]

lemma deg {d : ℕ} (p : M d) : p.val.degree = d := by
  rw [degree_eq_natDegree p.property.1.ne_zero, p.property.2]

lemma mc (d : ℕ) : Nat.card (M d) = 3^d := by
  let e : M d ≃ degreeLT (ZMod 3) d := {
    toFun := fun p => ⟨p.val - X^d, mem_degreeLT.mpr (by
      have h := degree_sub_lt_left (p := p.val) (q := X^d)
        (by rw [deg, degree_X_pow]) p.property.1.ne_zero
        (p.property.1.trans (monic_X_pow (R := ZMod 3) d).symm)
      rwa [deg] at h)⟩
    invFun := fun p => by
      have h : p.val.degree < (X^d : R).degree := by
        rw [degree_X_pow]
        exact mem_degreeLT.mp p.property
      exact ⟨X^d + p.val, (monic_X_pow d).add_of_left h, by
        rw [natDegree, degree_add_eq_left_of_degree_lt h, degree_X_pow]
        rfl⟩
    left_inv := fun p => Subtype.ext (by change X^d + (p.val - X^d) = p.val; abel)
    right_inv := fun p => Subtype.ext (by change X^d + p.val - X^d = p.val; abel)
  }
  exact (Nat.card_congr (e.trans (degreeLTEquiv _ d).toEquiv)).trans (vc d)

lemma rc {P : R} (h : P.Monic) : Nat.card (AdjoinRoot P) = 3^P.natDegree :=
  (Nat.card_congr (AdjoinRoot.powerBasisAux' h).equivFun.toEquiv).trans (vc _)

abbrev B (S : Finset R) (d : ℕ) :=
  V (d - ∑ P ∈ S, P.natDegree) × ((P : S) → AdjoinRoot P.val)

noncomputable def encode {d : ℕ} (S : Finset R) (p : M d) : B S d :=
  (fun i => p.val.coeff ((∑ P ∈ S, P.natDegree) + i.val),
   fun P => AdjoinRoot.mk P.val p.val)

lemma bij {d : ℕ} (S : Finset R) (hs : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hd : (∑ P ∈ S, P.natDegree) ≤ d) : Function.Bijective (encode (d := d) S) := by
  classical
  have hc : Nat.card (B S d) = 3^d := by
    rw [Nat.card_prod, vc, Nat.card_pi]
    simp only [rc (hs _ (Subtype.property _)).1]
    rw [Finset.prod_coe_sort S (fun P => 3^P.natDegree),
      Finset.prod_pow_eq_pow_sum, ← pow_add, Nat.sub_add_cancel hd]
  have : Finite (B S d) := (Nat.card_pos_iff.mp (by rw [hc]; positivity)).2
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_, (mc d).trans hc.symm⟩
  intro p q he
  have dv : (∏ P ∈ S, P) ∣ p.val - q.val := by
    refine Finset.prod_dvd_of_coprime (fun a ha b hb h => ?_) (fun a ha => ?_)
    · exact (hs a ha).2.coprime_iff_not_dvd.mpr fun hab =>
        h (eq_of_monic_of_associated (hs a ha).1 (hs b hb).1
          ((hs a ha).2.associated_of_dvd (hs b hb).2 hab))
    · rw [← AdjoinRoot.mk_eq_zero, map_sub, sub_eq_zero]
      exact congrFun (congrArg Prod.snd he) ⟨a, ha⟩
  apply Subtype.ext
  by_contra h
  have hn := sub_ne_zero.mpr h
  have hl := natDegree_le_of_dvd dv hn
  rw [natDegree_prod_of_monic _ _ (fun a ha => (hs a ha).1)] at hl
  apply (not_lt_of_ge hl)
  rw [natDegree_lt_iff_degree_lt hn, degree_lt_iff_coeff_zero]
  intro i hi
  by_cases u : d ≤ i
  · have t := degree_sub_lt_left ((deg p).trans (deg q).symm) p.property.1.ne_zero
      (p.property.1.trans q.property.1.symm)
    rw [deg, degree_lt_iff_coeff_zero] at t
    exact t i u
  · rw [coeff_sub, sub_eq_zero]
    have t := congrFun (congrArg Prod.fst he) ⟨i - ∑ P ∈ S, P.natDegree, by omega⟩
    simpa only [encode, Nat.add_sub_of_le hi] using t

noncomputable def good (H P : R) : Set (AdjoinRoot P) := ({AdjoinRoot.mk P H, 0} : Set _)ᶜ

open scoped Classical in
lemma localCount (H P : R) (hp : P.Monic) :
    (good H P).ncard = 3^P.natDegree - (if P ∣ H then 1 else 2) := by
  classical
  unfold good
  rw [Set.ncard_compl {AdjoinRoot.mk P H, 0} (by simp), rc hp]
  by_cases h : P ∣ H
  · simp [AdjoinRoot.mk_eq_zero.mpr h, h]
  · rw [ite_eq_right h, Set.ncard_pair (mt AdjoinRoot.mk_eq_zero.mp h)]

lemma splitCard {α β : Type} (p : β → Prop) :
    Nat.card {x : α × β // p x.2} = Nat.card α * Nat.card {b // p b} := by
  rw [← Nat.card_prod]
  exact Nat.card_congr {
    toFun := fun x => (x.val.1, ⟨x.val.2, x.property⟩)
    invFun := fun x => ⟨(x.1, x.2.val), x.2.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }

end Conjectures.Goldbach.FfsumCrt_aux

open Conjectures.Goldbach.FfsumCrt_aux in
set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.FfsumCrt : (by
  classical
  exact
    let M := fun (j : ℕ) (P : Polynomial (ZMod 3)) => P.Monic ∧ P.natDegree = j
    ∀ n : ℕ, 3 ≤ n → ∀ H, M n H →
    ∀ S : Finset (Polynomial (ZMod 3)), (∀ P ∈ S, P.Monic ∧ Irreducible P) →
    (∑ P ∈ S, P.natDegree) ≤ n-1 →
    ({Q | M (n-1) Q ∧ ∀ P ∈ S, (¬ P ∣ Q) ∧ (¬ P ∣ H-Q)} : Set (Polynomial (ZMod 3))).ncard =
    3^(n-1-(∑ P ∈ S, P.natDegree)) * ∏ P ∈ S, (3^P.natDegree - (if P ∣ H then 1 else 2))) := by
  classical
  intro _ n _ H _ S hs hd
  let d := n - 1
  let f := Equiv.ofBijective _ (bij S hs hd)
  let a := fun Q : R => ∀ P ∈ S, (¬ P ∣ Q) ∧ (¬ P ∣ H-Q)
  let b := fun y : ((P : S) → AdjoinRoot P.val) => ∀ P : S, y P ∈ good H P.val
  have e : ∀ Q : M d, a Q.val ↔ b (f Q).2 := by
    intro Q
    change a Q.val ↔ ∀ P : S, AdjoinRoot.mk P.val Q.val ∈ good H P.val
    simp only [a, good, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or, Subtype.forall, ← AdjoinRoot.mk_eq_zero, map_sub, sub_eq_zero]
    exact forall_congr' fun P => forall_congr' fun _ => by grind
  rw [← Nat.card_coe_set_eq]
  change Nat.card {Q : R // (Q.Monic ∧ Q.natDegree = d) ∧ a Q} = _
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun Q : R => Q.Monic ∧ Q.natDegree = d) a)]
  rw [Nat.card_congr (Equiv.subtypeEquiv (p := fun Q => a Q.val)
    (q := fun x => b x.2) f e), splitCard b, vc]
  congr 1
  unfold b
  rw [Nat.card_congr (Equiv.subtypePiEquivPi
    (p := fun P : S => fun x : AdjoinRoot P.val => x ∈ good H P.val)), Nat.card_pi]
  rw [← Finset.prod_coe_sort S (fun P => 3^P.natDegree - (if P ∣ H then 1 else 2))]
  exact Finset.prod_congr rfl fun P _ =>
    (Nat.card_coe_set_eq (good H P.val)).trans (localCount H P.val (hs _ P.property).1)
