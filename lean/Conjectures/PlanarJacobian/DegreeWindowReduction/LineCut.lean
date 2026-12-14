import Conjectures.PlanarJacobian.DegreeWindowReduction.SupportingCut
import Conjectures.PlanarJacobian.DegreeWindowReduction.ChainStop
import Conjectures.PlanarJacobian.DegreeWindowReduction.LeadingRoot

namespace DegreeWindow.Chain
open Polynomial LaurentAudit AddMonoidAlgebra
variable {k : Type*} [Field k] {P Q : L k} {s : State} {x r t ρ σ : ℤ} {b : ℕ}

def State.xcoord (s : State) : ℤ := (s.a:ℤ)+(1-(s.ell:ℤ))*s.b

def offsets (P : L k) (x : ℤ) (b : ℕ) : Finset (ℤ × ℤ) :=
  P.coeff.support.image fun e => (e.1-x,(b:ℤ)-e.2)

theorem cap_offsets :
    capped r t (r*x+t*b) P ↔ ∀ z ∈ offsets P x b, r*z.1 ≤ t*z.2 := by
  constructor
  · intro h z hz
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hz
    have le := h _ he
    unfold wt at le
    dsimp
    linear_combination le
  · intro h e he
    have le : r*(e.1-x) ≤ t*((b:ℤ)-e.2) := h _ (Finset.mem_image_of_mem _ he)
    unfold wt
    linear_combination le

def Cap (s : State) (r t : ℤ) (P Q : L k) : Prop :=
  capped r t (2*(r*s.xcoord+t*s.b)) P ∧ capped r t (3*(r*s.xcoord+t*s.b)) Q

def differences (s : State) (P Q : L k) :=
  offsets P (2*s.xcoord) (2*s.b) ∪ offsets Q (3*s.xcoord) (3*s.b)

theorem cap_differences :
    Cap s r t P Q ↔ ∀ z ∈ differences s P Q, r*z.1 ≤ t*z.2 := by
  unfold Cap differences
  rw [show 2*(r*s.xcoord+t*s.b) = r*(2*s.xcoord)+t*((2*s.b:ℕ):ℤ) by push_cast; ring,
      show 3*(r*s.xcoord+t*s.b) = r*(3*s.xcoord)+t*((3*s.b:ℕ):ℤ) by push_cast; ring,
      cap_offsets,cap_offsets,Finset.forall_mem_union]

theorem offsets_mem (hr : 0 < ρ) (hit : (σ,ρ) ∈ offsets P x b) :
    ∃ j ∈ (topRow ρ σ (ρ*x+σ*b) P).support, j < b := by
  obtain ⟨⟨i,j⟩,hm,eq⟩ := Finset.mem_image.mp hit
  change (i-x,(b:ℤ)-j) = (σ,ρ) at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  refine ⟨j,Polynomial.mem_support_iff.mpr ?_,by omega⟩
  rw [topRow_coeff (i := i) hr.ne' (by unfold wt; dsimp; ring)]
  exact Finsupp.mem_support_iff.mp hm

theorem first_cut [CharZero k] {c : k} (hb : 0 < s.b) (ha : s.a < s.b*s.ell)
    (hr : 0 < r) (prev : Cap s r t P Q)
    (hc : c ≠ 0) (hj : jac P Q = single (0,0) c) :
    (s.b < s.b*s.ell-s.a ∧ Complete s) ∨ ∃ ρ σ : ℤ, 0 < ρ ∧ r*σ ≤ t*ρ ∧
      ρ+σ < 5*(ρ*s.xcoord+σ*s.b) ∧ Cap s ρ σ P Q ∧ (σ,ρ) ∈ differences s P Q := by
  have cap := prev.1.jac prev.2
  rw [hj] at cap
  have mem : (0,0) ∈ (single (0,0) c : L k).coeff.support := by simp [hc]
  have h := cap _ mem
  rw [show wt r t (0,0) = 0 by simp [wt]] at h
  let R : ℤ := 5*s.b-1
  let T : ℤ := 1-5*s.xcoord
  have rp : 0 < R := by unfold R; omega
  have le : r*T ≤ t*R := by unfold R T; linear_combination h
  rcases supporting_cut hr rp le (cap_differences.mp prev) with done | ⟨ρ,σ,pos,ord,lt,u,v⟩
  · have d := cap_differences.mpr done
    exact Or.inl (critical_stop hb ha rp (v := R*s.xcoord+T*s.b) rfl
      (by unfold R T; ring) d.1 d.2 hc hj)
  · refine Or.inr ⟨ρ,σ,pos,ord,?_,cap_differences.mpr u,v⟩
    unfold R T at lt
    linear_combination lt

theorem cut_degree {F : L k} (hr : 0 < r) (hρ : 0 < ρ)
    (prior : capped r t (r*x+t*b) F)
    (order : r*σ < t*ρ ∨ ∀ e ∈ F.coeff.support, e.2 ≤ b)
    (nz : F.coeff (x,b) ≠ 0) : (topRow ρ σ (ρ*x+σ*b) F).natDegree = b := by
  let f := topRow ρ σ (ρ*x+σ*b) F
  have key : f.coeff b ≠ 0 := by
    unfold f
    rw [topRow_coeff hρ.ne' (show wt ρ σ (x,b) = ρ*x+σ*b from rfl)]
    exact nz
  have nf : f ≠ 0 := by intro eq; simp [eq] at key
  refine le_antisymm ?_ (le_natDegree_of_ne_zero key)
  have mem := natDegree_mem_support_of_ne_zero nf
  obtain ⟨i,eq⟩ := topRow_grid ρ σ (ρ*x+σ*b) F _ mem
  have hm : (i,f.natDegree) ∈ F.coeff.support := by
    apply Finsupp.mem_support_iff.mpr
    rw [← topRow_coeff hρ.ne' (show wt ρ σ (i,f.natDegree) = ρ*x+σ*b from eq)]
    exact Polynomial.mem_support_iff.mp mem
  rcases order with lt | ht
  · change f.natDegree ≤ b
    by_contra! hi
    have h := prior _ hm
    change r*i+t*(f.natDegree:ℤ) ≤ r*x+t*b at h
    change ρ*i+σ*(f.natDegree:ℤ) = ρ*x+σ*b at eq
    have pos := mul_pos (sub_pos.mpr lt) (show 0 < (f.natDegree:ℤ)-b by omega)
    suffices (0:ℤ) < 0 by omega
    linear_combination ρ*h - r*eq + pos
  · exact ht _ hm

end DegreeWindow.Chain
