import Conjectures.PlanarJacobian.DegreeWindowReduction.ShearMap

noncomputable section
namespace DegreeWindow
open LaurentAudit Polynomial AddMonoidAlgebra
variable {k : Type*} [Field k] {ρ σ d e : ℤ} {F G : L k}

def wt (ρ σ : ℤ) (p : ℤ × ℕ) : ℤ := ρ * p.1 + σ * p.2

def capped (ρ σ d : ℤ) (F : L k) : Prop :=
  ∀ p ∈ F.coeff.support, wt ρ σ p ≤ d

def topRow (ρ σ d : ℤ) (F : L k) : k[X] :=
  F.coeff.sum fun p a => if wt ρ σ p = d then monomial p.2 a else 0

theorem topRow_add (ρ σ d : ℤ) (F G : L k) :
    topRow ρ σ d (F + G) = topRow ρ σ d F + topRow ρ σ d G := by
  unfold topRow
  rw [AddMonoidAlgebra.coeff_add]
  apply Finsupp.sum_add_index'
  · simp
  · intro p a b
    split <;> simp

theorem topRow_zero (ρ σ d : ℤ) : topRow ρ σ d (0 : L k) = 0 := by simp [topRow]

theorem topRow_single (ρ σ d : ℤ) (p : ℤ × ℕ) (a : k) :
    topRow ρ σ d (single p a) = if wt ρ σ p = d then monomial p.2 a else 0 := by
  unfold topRow
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  simp

theorem topRow_coeff {i : ℤ} {j : ℕ} (hr : ρ ≠ 0)
    (hw : wt ρ σ (i, j) = d) (F : L k) :
    (topRow ρ σ d F).coeff j = F.coeff (i,j) := by
  unfold topRow Finsupp.sum
  rw [finsetSum_coeff, Finset.sum_eq_single (i,j)]
  · simp [hw]
  · rintro ⟨u,v⟩ _ ne
    by_cases h : wt ρ σ (u,v) = d
    · have hj : v ≠ j := by
        rintro rfl
        apply ne
        have he := h.trans hw.symm
        simp only [wt, add_left_inj] at he
        exact Prod.ext (mul_left_cancel₀ hr he) rfl
      simp [h, hj]
    · simp [h]
  · intro hm
    simp [Finsupp.notMem_support_iff.mp hm]

theorem topRow_grid (ρ σ d : ℤ) (F : L k) :
    ∀ j ∈ (topRow ρ σ d F).support, ∃ i : ℤ, ρ * i + σ * j = d := by
  intro j hj
  have ne := mem_support_iff.mp hj
  unfold topRow Finsupp.sum at ne
  rw [finsetSum_coeff] at ne
  obtain ⟨⟨i, t⟩, _, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  by_cases hw : wt ρ σ (i,t) = d
  · have eq : t = j := by
      by_contra he
      simp [hw, he] at hn
    exact ⟨i, eq ▸ hw⟩
  · simp [hw] at hn

theorem capped.add (hp : capped ρ σ d F) (hq : capped ρ σ d G) :
    capped ρ σ d (F + G) := by
  intro p h
  rw [AddMonoidAlgebra.coeff_add] at h
  by_cases ha : p ∈ F.coeff.support
  · exact hp p ha
  · apply hq
    by_contra hb
    apply Finsupp.mem_support_iff.mp h
    simp [Finsupp.notMem_support_iff.mp ha, Finsupp.notMem_support_iff.mp hb]

theorem capped.zero (ρ σ d : ℤ) : capped ρ σ d (0 : L k) := by simp [capped]

theorem capped.single {p : ℤ × ℕ} (a : k) (h : wt ρ σ p ≤ d) :
    capped ρ σ d (AddMonoidAlgebra.single p a) := by
  intro q hq
  by_cases he : p = q
  · exact he ▸ h
  · have ne := Finsupp.mem_support_iff.mp hq
    simp [he] at ne

theorem topRow_eq_zero_of_lt (hp : capped ρ σ d F) (hlt : d < e) :
    topRow ρ σ e F = 0 := by
  unfold topRow Finsupp.sum
  exact Finset.sum_eq_zero fun p h => by simp [ne_of_lt ((hp p h).trans_lt hlt)]

theorem capped.lower (hp : capped ρ σ d F) (hr : ρ ≠ 0) (hz : topRow ρ σ d F = 0) :
    capped ρ σ (d - 1) F := by
  rintro ⟨i,j⟩ he
  have le := hp _ he
  have ne : wt ρ σ (i,j) ≠ d := by
    intro eq
    apply Finsupp.mem_support_iff.mp he
    rw [← topRow_coeff hr eq, hz, Polynomial.coeff_zero]
  omega

theorem exists_topRow {ρ : ℤ} (σ : ℤ) {F : L k} (hr : ρ ≠ 0) (hne : F ≠ 0) :
    ∃ d, capped ρ σ d F ∧ topRow ρ σ d F ≠ 0 := by
  have nz : F.coeff ≠ 0 := by
    intro z
    apply hne
    apply AddMonoidAlgebra.coeff_injective
    simpa using z
  obtain ⟨⟨i,j⟩, mem, le⟩ :=
    Finset.exists_max_image F.coeff.support (wt ρ σ) (Finsupp.support_nonempty_iff.mpr nz)
  refine ⟨_, le, ?_⟩
  intro hz
  have eq := topRow_coeff hr (show wt ρ σ (i,j) = _ from rfl) F
  apply Finsupp.mem_support_iff.mp mem
  rw [← eq, hz, Polynomial.coeff_zero]

private theorem cap_induction {P : L k → Prop} (h : capped ρ σ d F)
    (zero : P 0) (add : ∀ A B, P A → P B → P (A+B))
    (singleTerm : ∀ p a, wt ρ σ p ≤ d → P (single p a)) : P F := by
  have sub (s : Finset (ℤ × ℕ)) (hs : s ⊆ F.coeff.support) :
      P (∑ p ∈ s, single p (F.coeff p)) := by
    induction s using Finset.induction_on with
    | empty => simpa using zero
    | @insert p s hp ih =>
      rw [Finset.sum_insert hp]
      exact add _ _ (singleTerm p _ (h _ (hs (Finset.mem_insert_self _ _))))
        (ih (fun _ hx => hs (Finset.mem_insert_of_mem hx)))
  have aux := sub _ (Finset.Subset.refl F.coeff.support)
  change P (F.coeff.sum single) at aux
  rwa [AddMonoidAlgebra.sum_coeff_single] at aux

private theorem cap_pair {B : L k → L k → Prop}
    (hf : capped ρ σ d F) (hg : capped ρ σ e G)
    (lz : ∀ A, B 0 A) (rz : ∀ A, B A 0)
    (la : ∀ A C D, B A D → B C D → B (A+C) D)
    (ra : ∀ A C D, B D A → B D C → B D (A+C))
    (atom : ∀ p q a b, wt ρ σ p ≤ d → wt ρ σ q ≤ e → B (single p a) (single q b)) :
    B F G := by
  refine cap_induction (P := fun A => B A G) hf (lz G) (fun A C => la A C G) ?_
  intro p a hp
  exact cap_induction (P := fun D => B (single p a) D) hg (rz _)
    (fun A C => ra A C _) (fun q b hq => atom p q a b hp hq)

private theorem wt_add (p q : ℤ × ℕ) : wt ρ σ (p + q) = wt ρ σ p + wt ρ σ q := by
  simp [wt]
  ring

theorem capped.mul (hp : capped ρ σ d F) (hq : capped ρ σ e G) :
    capped ρ σ (d + e) (F * G) := by
  apply cap_pair (B := fun A B => capped ρ σ (d+e) (A*B)) hp hq
  · intro A; rw [zero_mul]; exact capped.zero _ _ _
  · intro A; rw [mul_zero]; exact capped.zero _ _ _
  · intro A B C x y; rw [add_mul]; exact x.add y
  · intro A B C x y; rw [mul_add]; exact x.add y
  · intro p q a b x y
    rw [single_mul_single]
    exact capped.single _ (by rw [wt_add]; exact add_le_add x y)

theorem topRow_mul (hp : capped ρ σ d F) (hq : capped ρ σ e G) :
    topRow ρ σ (d+e) (F*G) = topRow ρ σ d F * topRow ρ σ e G := by
  apply cap_pair (B := fun A B => topRow ρ σ (d+e) (A*B) =
    topRow ρ σ d A * topRow ρ σ e B) hp hq
  · intro A; simp [topRow_zero]
  · intro A; simp [topRow_zero]
  · intro A B C x y; rw [add_mul, topRow_add, x, y, topRow_add, add_mul]
  · intro A B C x y; rw [mul_add, topRow_add, x, y, topRow_add, mul_add]
  · intro p q a b x y
    rw [single_mul_single, topRow_single, topRow_single, topRow_single, wt_add]
    by_cases h₁ : wt ρ σ p = d
    · simp [h₁, monomial_mul_monomial]
    · simp [h₁, show wt ρ σ p + wt ρ σ q ≠ d + e by omega]

private theorem jac_left (A B C : L k) : jac (A + B) C = jac A C + jac B C := by
  simp only [jac, dx_add, dy_add, add_mul]
  abel

private theorem jac_right (A B C : L k) : jac C (A + B) = jac C A + jac C B := by
  simp only [jac, dx_add, dy_add, mul_add]
  abel

private theorem wt_jac {i u : ℤ} {j v : ℕ} (hy : 0 < j + v) :
    wt ρ σ (i + u - 1, j + v - 1) = wt ρ σ (i,j) + wt ρ σ (u,v) - (ρ + σ) := by
  simp only [wt, Nat.cast_sub hy, Nat.cast_add, Nat.cast_one]
  ring

theorem capped.jac (hp : capped ρ σ d F) (hq : capped ρ σ e G) :
    capped ρ σ (d + e - (ρ + σ)) (LaurentAudit.jac F G) := by
  apply cap_pair (B := fun A B => capped ρ σ (d+e-(ρ+σ)) (LaurentAudit.jac A B)) hp hq
  · intro A; simp [LaurentAudit.jac, dx, dy, capped]
  · intro A; simp [LaurentAudit.jac, dx, dy, capped]
  · intro A B C x y; rw [jac_left]; exact x.add y
  · intro A B C x y; rw [jac_right]; exact x.add y
  · rintro ⟨i,j⟩ ⟨u,v⟩ a b x y
    rw [jac_two_terms]
    by_cases hy : 0 < j + v
    · apply capped.single
      rw [wt_jac hy]
      omega
    · obtain ⟨rfl,rfl⟩ : j = 0 ∧ v = 0 := by omega
      simp [capped]

private theorem jac_top_atom (i u : ℤ) (j v : ℕ) (a b : k)
    (x : wt ρ σ (i,j) ≤ d) (y : wt ρ σ (u,v) ≤ e) :
    C (ρ : k) * topRow ρ σ (d+e-(ρ+σ)) (jac (single (i,j) a) (single (u,v) b)) =
      rowBracket (-d) (-e) (topRow ρ σ d (single (i,j) a)) (topRow ρ σ e (single (u,v) b)) := by
  rw [jac_two_terms, topRow_single, topRow_single, topRow_single]
  by_cases hy : 0 < j + v
  · rw [wt_jac hy]
    by_cases hd : wt ρ σ (i,j) = d
    · by_cases he : wt ρ σ (u,v) = e
      · rw [← hd, ← he]
        simp only [ite_true, rowBracket_monomials, C_mul_monomial]
        congr 1
        simp only [wt]
        push_cast
        ring
      · simp [he, hd, rowBracket]
    · simp [hd, show wt ρ σ (i,j) + wt ρ σ (u,v) ≠ d + e by omega,
        rowBracket]
  · obtain ⟨rfl,rfl⟩ : j = 0 ∧ v = 0 := by omega
    split_ifs <;> simp [rowBracket]

theorem topRow_jac (hp : capped ρ σ d F) (hq : capped ρ σ e G) :
    C (ρ : k) * topRow ρ σ (d+e-(ρ+σ)) (jac F G) =
      C (d : k) * topRow ρ σ d F * (topRow ρ σ e G).derivative -
      C (e : k) * (topRow ρ σ d F).derivative * topRow ρ σ e G := by
  have formula : C (ρ : k) * topRow ρ σ (d+e-(ρ+σ)) (jac F G) =
      rowBracket (-d) (-e) (topRow ρ σ d F) (topRow ρ σ e G) := by
    apply cap_pair (B := fun A B => C (ρ : k) * topRow ρ σ (d+e-(ρ+σ)) (jac A B) =
      rowBracket (-d) (-e) (topRow ρ σ d A) (topRow ρ σ e B)) hp hq
    · intro A; simp [jac, dx, dy, topRow_zero, rowBracket]
    · intro A; simp [jac, dx, dy, topRow_zero, rowBracket]
    · intro A B E x y
      rw [jac_left, topRow_add, mul_add, x, y, topRow_add]
      simp only [rowBracket, map_add]
      ring
    · intro A B E x y
      rw [jac_right, topRow_add, mul_add, x, y, topRow_add]
      simp only [rowBracket, map_add]
      ring
    · rintro ⟨i,j⟩ ⟨u,v⟩ a b x y
      exact jac_top_atom i u j v a b x y
  rw [formula]
  simp only [rowBracket, Int.cast_neg, map_neg]
  ring

end DegreeWindow
