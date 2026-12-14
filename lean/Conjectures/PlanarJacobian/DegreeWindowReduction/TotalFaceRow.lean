import Conjectures.PlanarJacobian.DegreeWindowReduction.TotalFaceMap
import Conjectures.PlanarJacobian.DegreeWindowReduction.RightCornerRow

noncomputable section
namespace DegreeWindow
open LaurentAudit Polynomial

variable {k : Type*} [Field k] {P Q : Plane k} {ρ σ d : ℤ}

theorem topRow_embed_coeff (hr : ρ ≠ 0) {e : Exp}
    (hw : ρ*(e 0 : ℤ)+σ*(e 1 : ℤ) = d) (P : Plane k) :
    (topRow ρ σ d (embed P)).coeff (e 1) = P.coeff e := by
  rw [topRow_coeff hr (show wt ρ σ ((e 0 : ℤ), e 1) = d from hw)]
  exact embed_coeff_at P e

theorem topRow_embed_mem (hr : ρ ≠ 0) {j : ℕ}
    (hj : j ∈ (topRow ρ σ d (embed P)).support) :
    ∃ e ∈ P.support, e 1 = j ∧ ρ*(e 0 : ℤ)+σ*(e 1 : ℤ) = d := by
  obtain ⟨x,hx⟩ := topRow_grid ρ σ d (embed P) j hj
  have mem : (x,j) ∈ (embed P).coeff.support := by
    apply Finsupp.mem_support_iff.mpr
    rw [← topRow_coeff hr (show wt ρ σ (x,j) = d from hx)]
    exact mem_support_iff.mp hj
  rw [support_embed_eq] at mem
  obtain ⟨e,he,eq⟩ := Finset.mem_image.mp mem
  change ((e 0 : ℤ),e 1) = (x,j) at eq
  exact ⟨e, he, (Prod.mk.inj eq).2, by rw [(Prod.mk.inj eq).1, (Prod.mk.inj eq).2]; exact hx⟩

theorem totalRow_cap (P : Plane k) : capped 1 1 P.totalDegree (embed P) := by
  intro z hz
  rw [support_embed_eq] at hz
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hz
  have h := MvPolynomial.le_totalDegree (p := P) he
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h
  change (1 : ℤ)*(e 0:ℤ)+1*(e 1:ℤ) ≤ P.totalDegree
  omega

theorem totalRow_vertex (hp : 0 < P.totalDegree) :
    ∃ e ∈ P.support, e 0 + e 1 = P.totalDegree := by
  have hn : P ≠ 0 := by intro hz; simp [hz] at hp
  obtain ⟨e,he,eq⟩ := Finset.exists_mem_eq_sup P.support
    (MvPolynomial.support_nonempty.mpr hn) (fun u => u.sum fun _ n => n)
  change P.totalDegree = e.sum (fun _ n => n) at eq
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at eq
  exact ⟨e,he,eq.symm⟩

theorem totalRow_coeff {e : Exp} (h : e 0 + e 1 = P.totalDegree) :
    (topRow 1 1 P.totalDegree (embed P)).coeff (e 1) = P.coeff e :=
  topRow_embed_coeff (e := e) (σ := 1) (d := P.totalDegree)
    (by decide : (1:ℤ) ≠ 0) (by omega) P

theorem totalRow_ne (hp : 0 < P.totalDegree) :
    topRow 1 1 P.totalDegree (embed P) ≠ 0 := by
  obtain ⟨e,he,h⟩ := totalRow_vertex hp
  have eq := totalRow_coeff (P := P) (e := e) h
  intro hz
  rw [hz, coeff_zero] at eq
  exact (MvPolynomial.mem_support_iff.mp he) eq.symm

theorem totalRow_mem {j : ℕ} (hj : j ∈ (topRow 1 1 P.totalDegree (embed P)).support) :
    ∃ e ∈ P.support, e 1 = j ∧ e 0 + e 1 = P.totalDegree := by
  obtain ⟨e,he,hj,eq⟩ := topRow_embed_mem (by decide) hj
  exact ⟨e,he,hj,by omega⟩

theorem totalRow_degree_le (P : Plane k) :
    (topRow 1 1 P.totalDegree (embed P)).natDegree ≤ P.totalDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_contra hn
  obtain ⟨e,he,eq,h⟩ := totalRow_mem (P := P) (mem_support_iff.mpr hn)
  omega

theorem MinimalPair.total_positive (s : MinimalPair P Q) : 0 < P.totalDegree := by
  apply Nat.pos_of_ne_zero
  intro hz
  have h := s.jacobian.ne_zero
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hz] at h
  simp at h

theorem MinimalPair.embed_jacobian (s : MinimalPair P Q) :
    ∃ c : k, c ≠ 0 ∧ jac (embed P) (embed Q) = AddMonoidAlgebra.single (0,0) c :=
  jac_embed_unit (P := P) (Q := Q) s.jacobian

end DegreeWindow
