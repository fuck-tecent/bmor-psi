import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.OctWronskian

noncomputable section
namespace Goldbach.Octic
open OAI.NumberTheory.Vojta.Unbounded.Four

variable {F : Type} [Field F] [Algebra K F] [IsCurve F] [DivisorTheory]
variable {x y z : F} {P : Place F}

private theorem res_choice {A : Set (Place F)} (fin : A.Finite) (na : A.ncard < 3)
    (hP : P ∈ A) (supp : ∀ Q : Place F, Q.ord x ≠ 0 → Q ∈ A) :
    algebraMap K F (P.res x) = 0 ∨ algebraMap K F (P.res x) = x := by
  by_cases h : P.res x = 0
  · exact .inl (by rw [h, map_zero])
  right
  have e := (P.res_ne_zero_iff.mp h).2
  by_cases nc : Nonconstant x
  · obtain ⟨R, hR⟩ := nc.exists_pole
    obtain ⟨S, hS⟩ := nc.exists_zero
    have pr : P ≠ R := by rintro rfl; omega
    have ps : P ≠ S := by rintro rfl; omega
    have rs : R ≠ S := by rintro rfl; omega
    have hsub : ({P,R,S} : Set (Place F)) ⊆ A :=
      Set.insert_subset hP (Set.insert_subset (supp R hR.ne) (Set.singleton_subset_iff.mpr (supp S hS.ne')))
    have hle := Set.ncard_le_ncard hsub fin
    simp [Set.ncard_insert_of_notMem, pr, ps, rs] at hle
    omega
  obtain ⟨c, rfl⟩ := not_nonconstant_iff.mp nc
  rw [P.res_algebraMap]

theorem three_marks (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (nx : x ≠ 1) (ny : y ≠ 1) (nz : z ≠ 1) (e : x + y + z = 1)
    (nc : Nonconstant x ∨ Nonconstant y ∨ Nonconstant z) :
    3 ≤ (marks ![1,x,y,z]).ncard := by
  let a : Fin 4 → F := ![1,x,y,z]
  have ha : ∀ i, a i ≠ 0 := by intro i; fin_cases i <;> simp [a,hx,hy,hz]
  obtain ⟨P, j, neg⟩ : ∃ (P : Place F) (j : Fin 4), P.ord (a j) < 0 := by
    rcases nc with t|t|t
    · obtain ⟨P, hp⟩ := t.exists_pole; exact ⟨P, 1, hp⟩
    · obtain ⟨P, hp⟩ := t.exists_pole; exact ⟨P, 2, hp⟩
    · obtain ⟨P, hp⟩ := t.exists_pole; exact ⟨P, 3, hp⟩
  obtain ⟨s, ns, reg, i, hi⟩ := scale_chart P a ha
  have pos : 0 < P.ord s := by
    have h := reg j
    rw [Place.Reg, P.ord_mul ns (ha j)] at h
    omega
  by_contra! h
  have hp : P ∈ marks a := ⟨j, 0, by change _ ≠ P.ord 1; rw [P.ord_one]; exact neg.ne⟩
  have split (l : Fin 4) : algebraMap K F (P.res (s*a l)) = 0 ∨
      algebraMap K F (P.res (s*a l)) = s*a l := by
    refine res_choice (marks_finite a) h hp ?_
    intro Q t
    refine ⟨l, i, ?_⟩
    rw [Q.ord_mul ns (ha l)] at t
    have r := Q.ord_mul ns (ha i)
    rw [hi, Q.ord_one] at r
    omega
  have r : P.res s = 0 := (P.res_eq_zero_iff pos.le).mpr (.inr pos)
  have eq : s*x + s*y + s*z = s := by rw [← mul_add, ← mul_add, e, mul_one]
  have f := congrArg P.res eq
  have rx : P.Reg (s*x) := reg 1
  have ry : P.Reg (s*y) := reg 2
  have rz : P.Reg (s*z) := reg 3
  rw [P.res_add (P.reg_add rx ry) rz, P.res_add rx ry, r] at f
  have sum := congrArg (algebraMap K F) f
  rw [map_add, map_add, map_zero] at sum
  have active : ¬ (algebraMap K F (P.res (s*x)) = 0 ∧ algebraMap K F (P.res (s*y)) = 0 ∧
      algebraMap K F (P.res (s*z)) = 0) := by
    rintro ⟨u,v,w⟩
    have k : algebraMap K F (P.res (s*a i)) = 1 := by rw [hi, P.res_one, map_one]
    fin_cases i <;> simp [a,r,u,v,w] at k
  have sx := mul_ne_zero ns hx
  have sy := mul_ne_zero ns hy
  have sz := mul_ne_zero ns hz
  have sxy : s*x + s*y ≠ 0 := by
    intro b; rw [b, zero_add] at eq; exact nz (mul_left_cancel₀ ns (eq.trans (mul_one s).symm))
  have sxz : s*x + s*z ≠ 0 := by
    intro b; apply ny; apply mul_left_cancel₀ ns; rw [mul_one]; linear_combination eq - b
  have syz : s*y + s*z ≠ 0 := by
    intro b; apply nx; apply mul_left_cancel₀ ns; rw [mul_one]; linear_combination eq - b
  have u : algebraMap K F (P.res (s*x)) = 0 ∨ algebraMap K F (P.res (s*x)) = s*x := split 1
  have v : algebraMap K F (P.res (s*y)) = 0 ∨ algebraMap K F (P.res (s*y)) = s*y := split 2
  have w : algebraMap K F (P.res (s*z)) = 0 ∨ algebraMap K F (P.res (s*z)) = s*z := split 3
  rcases u with u|u <;> rcases v with v|v <;> rcases w with w|w
  · exact active ⟨u,v,w⟩
  all_goals rw [u,v,w] at sum
  all_goals simp only [zero_add,add_zero,eq] at sum; contradiction

end Goldbach.Octic
