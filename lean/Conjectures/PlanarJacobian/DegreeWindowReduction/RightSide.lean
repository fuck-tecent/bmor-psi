import Conjectures.PlanarJacobian.DegreeWindowReduction.ShiftBounds
import Conjectures.PlanarJacobian.DegreeWindowReduction.AdjacentWeights

namespace DegreeWindow
open LaurentAudit Polynomial AddMonoidAlgebra

variable {k : Type*} [Field k] {P Q : L k} {α c : k}

theorem UpperFour.corner {d : ℕ} (q : UpperFour Q d α) :
    Q.coeff (28*d,8*d) ≠ 0 := by
  obtain ⟨a, ha, face⟩ := q.face
  have eq := face (8*d)
  rw [show 4*((8*d:ℕ):ℤ)-4*d = 28*d by omega] at eq
  have mono := ((monic_X_sub_C α).pow (7*d)).coeff_natDegree
  rw [natDegree_pow, natDegree_X_sub_C, mul_one] at mono
  rw [eq, mul_assoc, coeff_C_mul, show 8*d = 7*d+d by omega, coeff_X_pow_mul, mono, mul_one]
  exact ha

private theorem right_row {ρ σ : ℤ} {i : ℤ} {j : ℕ} {d : ℕ}
    (hr : ρ ≠ 0) (h : capped ρ σ d P) (hw : wt ρ σ (i,j) = d)
    (hc : P.coeff (i,j) ≠ 0) :
    ∃ f : k[X], RowAt ρ σ P d f ∧ j ≤ f.natDegree := by
  have nz : (topRow ρ σ d P).coeff j ≠ 0 := by rw [topRow_coeff hr hw]; exact hc
  refine ⟨_, ⟨h, rfl, ?_⟩, le_natDegree_of_ne_zero nz⟩
  intro hz
  simp [hz] at nz

theorem rowAt_of_vertex {ρ σ : ℤ} {i : ℤ} {j : ℕ} {d : ℕ}
    (hr : ρ ≠ 0) (hw : (d:ℤ) ≤ wt ρ σ (i,j)) (hc : Q.coeff (i,j) ≠ 0) :
    ∃ (n : ℕ) (g : k[X]), d ≤ n ∧ RowAt ρ σ Q n g := by
  have nz : Q ≠ 0 := by intro hz; simp [hz] at hc
  obtain ⟨u, cap, nn⟩ := exists_topRow σ hr nz
  have le := hw.trans (cap (i,j) (Finsupp.mem_support_iff.mpr hc))
  refine ⟨u.toNat, topRow ρ σ u Q, by omega, ?_, ?_, nn⟩
  · rwa [Int.toNat_of_nonneg (by omega : 0 ≤ u)]
  · rw [Int.toNat_of_nonneg (by omega : 0 ≤ u)]

theorem parallel_above {ρ σ : ℤ} {d n : ℕ} {f g : k[X]}
    (hs : ρ + σ < (d:ℤ)+n) (hp : RowAt ρ σ P d f) (hq : RowAt ρ σ Q n g)
    (hj : jac P Q = single (0,0) c) : parallelRow d f n g := by
  have ne : wt ρ σ (0,0) ≠ (d:ℤ)+n-(ρ+σ) := by
    simp only [wt, Nat.cast_zero, mul_zero, add_zero]
    omega
  have eq := topRow_jac hp.cap hq.cap
  rw [hj, topRow_single, ite_eq_right ne, mul_zero, hp.row, hq.row,
      Int.cast_natCast, Int.cast_natCast] at eq
  exact eq.symm

/-- A nonconstant row of weight zero precludes any positive weight in Q. -/
theorem right_zero [CharZero k] {ρ σ i : ℤ} {j : ℕ}
    (hr : ρ ≠ 0) (hs : ρ + σ < 0) (hp : capped ρ σ 0 P)
    (hw : wt ρ σ (i,j) = 0) (hc : P.coeff (i,j) ≠ 0) (hj : 0 < j)
    (jac_eq : jac P Q = single (0,0) c) : capped ρ σ 0 Q := by
  obtain ⟨f, hf, deg⟩ := right_row (d := 0) hr hp hw hc
  rintro ⟨u,v⟩ hv
  by_contra! bad
  obtain ⟨n,g,hn,hg⟩ := rowAt_of_vertex (d := 1) (ρ := ρ) (σ := σ) hr
    (show (↑(1:ℕ) : ℤ) ≤ wt ρ σ (u,v) by omega) (Finsupp.mem_support_iff.mp hv)
  have eq := homogeneous_degree hf.nz hg.nz (parallel_above (by omega) hf hg jac_eq)
  rw [zero_mul] at eq
  exact (Nat.mul_pos (hj.trans_le deg) hn).ne eq

private theorem three_support {d j : ℕ} {f : k[X]}
    (h : RowAt 1 (-3) P d f) (mem : j ∈ f.support) :
    ((d:ℤ)+3*j,j) ∈ P.coeff.support := by
  apply Finsupp.mem_support_iff.mpr
  rw [← topRow_coeff (show (1:ℤ) ≠ 0 by decide)
    (show wt 1 (-3) ((d:ℤ)+3*j,j) = d by dsimp only [wt]; omega), h.row]
  exact mem_support_iff.mp mem

private theorem three_degree {d b : ℕ} {f : k[X]}
    (h : RowAt 1 (-3) P d f) (p : UpperFour P b α) :
    f.natDegree ≤ d + 4*b := by
  have hle := p.upper _ (three_support h (natDegree_mem_support_of_ne_zero h.nz))
  dsimp only at hle
  omega

variable [CharZero k]

/-- The opposite bound gives deg g ≤ n+12. The bracket gives deg g = 2n.
    The order at zero then recovers the additional vertex. -/
private theorem right_three (p : UpperFour P 2 α) (q : UpperFour Q 3 α)
    (hp : capped 1 (-3) 8 P) (he : P.coeff (32,8) ≠ 0)
    (hq : capped 1 (-4) 0 Q) (hj : jac P Q = single (0,0) c) :
    capped 1 (-3) 12 Q ∧ Q.coeff (48,12) ≠ 0 := by
  obtain ⟨f,hf,degree⟩ := right_row (d := 8) (i := 56) (j := 16) (by decide) hp
    (by decide) p.corner
  obtain ⟨n,g,hn,hg⟩ := rowAt_of_vertex (ρ := 1) (σ := -3) (d := 12) (i := 84) (j := 24)
    (by decide) (by decide) q.corner
  have par := parallel_above (by omega) hf hg hj
  have balance := homogeneous_degree hf.nz hg.nz par
  have df : f.natDegree = 16 := by have := three_degree hf p; omega
  rw [df] at balance
  have dn : n = 12 := by have := three_degree hg q; omega
  subst n
  refine ⟨hg.cap, ?_⟩
  have mem : 8 ∈ f.support := by
    apply mem_support_iff.mpr
    rw [← hf.row, topRow_coeff (show (1:ℤ) ≠ 0 by decide)
      (show wt 1 (-3) (32,8) = (↑(8:ℕ) : ℤ) by decide)]
    exact he
  have ord : f.rootMultiplicity 0 ≤ 8 := by
    rw [rootMultiplicity_eq_natTrailingDegree']
    exact natTrailingDegree_le_of_mem_supp _ mem
  have bal := par.multiplicity (by decide) hf.nz hg.nz 0
  have bot := hq _ (three_support hg (row_ord_mem hg.nz))
  dsimp only [wt] at bot
  have og : g.rootMultiplicity 0 = 12 := by omega
  have key := row_ord_mem hg.nz
  rw [og] at key
  exact Finsupp.mem_support_iff.mp (three_support hg key)

theorem BeforeFour.right {split : Bool} (p : BeforeFour P 2 split α)
    (q : UpperFour Q 3 α) (hj : jac P Q = single (0,0) c) : BeforeFour Q 3 split α := by
  have u : UpperFour P 2 α := ⟨p.upper, p.face⟩
  cases split
  · have h : capped 2 (-7) 0 P := by
      intro e he
      have le := p.side e he
      simp only [Bool.false_eq_true, ite_false] at le
      unfold wt
      omega
    have hq := right_zero (i := 56) (j := 16) (by decide) (by decide) h
      (by decide) u.corner (by decide) hj
    refine ⟨q.upper, ?_, q.face, by simp⟩
    intro e he
    have le := hq e he
    simp only [Bool.false_eq_true, ite_false]
    unfold wt at le
    omega
  · have a : capped 1 (-4) 0 P := by
      intro e he
      have le := p.side e he
      simp only [ite_true] at le
      unfold wt
      omega
    have b : capped 1 (-3) 8 P := by
      intro e he
      have le := p.side e he
      simp only [ite_true] at le
      unfold wt
      omega
    have extra : P.coeff (32,8) ≠ 0 := p.extra rfl
    have qa := right_zero (i := 32) (j := 8) (by decide) (by decide) a
      (by decide) extra (by decide) hj
    obtain ⟨qb,vertex⟩ := right_three u q b extra qa hj
    refine ⟨q.upper, ?_, q.face, fun _ => vertex⟩
    intro e he
    have l := qa e he
    have r := qb e he
    simp only [ite_true]
    unfold wt at l r
    omega

end DegreeWindow
