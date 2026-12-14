import Mathlib
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Group104

/- Based on andrewli06's discriminant -164 proof, Goldbach commit
1473f4907f8dd76f7c09fd1cc7ca7a9f5de3ceac (Apache-2.0).
Here the sieve is refined for the six ideal classes of discriminant -104. -/

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField Mine41 Real FineCert
open scoped Classical nonZeroDivisors

variable {B L M : ℝ} {p I J : Idl} {j : ℕ}

open UniqueFactorizationMonoid
variable {a : Bool}

structure Good (a : Bool) (L : ℝ) (I : Idl) : Prop where
  rich : Rich L I
  allowed : ∀ p ∈ poolP L, p ∣ I → start a ≤ bucket L p ∧ cl p ∉ neutral a
  minimal : ∀ J, J ∣ I → J ≠ 1 → J ≠ I → cl J ∉ neutral a

theorem Good.dvd (h : Good a L I) (hd : J ∣ I) : Good a L J := by
  refine ⟨h.rich.dvd hd,fun p hp he => h.allowed p hp (dvd_trans he hd),?_⟩
  intro K hk hn hm
  apply h.minimal K (dvd_trans hk hd) hn
  rintro rfl
  exact hm (associated_iff_eq.mp (associated_of_dvd_dvd hk hd))

theorem Good.rank_ge (h : Good a L I) (hl : 0 < L) (hne : I ≠ 1) :
    start a ≤ rankOf L I := by
  obtain ⟨p,hp⟩ := Multiset.card_pos_iff_exists_mem.mp (h.rich.card_pos hne)
  have hpool := h.rich.factors hl p hp
  have hd := ((mem_normalizedFactors_iff h.rich.1.1).mp hp).2
  have hm := (h.allowed _ hpool hd).1
  obtain ⟨A,rfl⟩ := hd
  have hA := (h.rich.dvd (dvd_mul_left A p)).1.1
  rw [rank_mul L (mem_band.mp hpool).1.ne_zero hA,rank_prime hpool]
  omega

def lot (a : Bool) (L : ℝ) :=
  (ball (exp (53/10*L))).filter (Good a L)

def pile (a : Bool) (L : ℝ) (j : ℕ) (C : Cl) :=
  (lot a L).filter (fun I => rankOf L I = j ∧ cl I = C)

def massSum (a : Bool) (L : ℝ) (j : ℕ) (C : Cl) :=
  ∑ I ∈ pile a L j C, invN I

theorem mem_lot : I ∈ lot a L ↔ Good a L I := by
  rw [lot,mem_filter,mem_ball (exp_pos _).le]
  exact ⟨fun h => h.2,fun h => ⟨⟨h.rich.1.1,(ell_le h.rich.1.1).mp h.rich.2⟩,h⟩⟩

theorem mem_pile {C : Cl} : I ∈ pile a L j C ↔ Good a L I ∧ rankOf L I = j ∧ cl I = C := by
  rw [pile,mem_filter,mem_lot]

variable (a) in
theorem massSum_nonneg (L : ℝ) (j : ℕ) (C : Cl) :
    0 ≤ massSum a L j C := sum_nonneg fun _ _ => invN_nonneg _

theorem trivial_rank (hl : 0 < L) (hi : Good a L I) (hj : rankOf L I < start a) :
    I = 1 := by
  by_contra he
  exact hj.not_ge (hi.rank_ge hl he)

theorem tiny_mass (hl : 0 < L) (C : Cl) (hj : 0 < j) (hj' : j < start a) :
    massSum a L j C = 0 := by
  have he : pile a L j C = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro I hi
    obtain ⟨h₁,h₂,_⟩ := mem_pile.mp hi
    rw [trivial_rank hl h₁ (by omega),rank_one] at h₂
    omega
  rw [massSum,he,sum_empty]

variable (a) in
theorem zero_pile (hl : 0 < L) (C : Cl) : pile a L 0 C ⊆ {1} := by
  intro I hi
  obtain ⟨h₁,h₂,_⟩ := mem_pile.mp hi
  exact mem_singleton.mpr (trivial_rank hl h₁ (by have := start_range a;omega))

def pieces (a : Bool) (L : ℝ) (j : ℕ) (C : Cl) (I : Idl) :=
  (pile a L j C).filter (I ∣ ·)

def contribution (a : Bool) (L : ℝ) (j : ℕ) (C : Cl) (q : Atom) : ℝ :=
  (q.2:ℝ) * (rankOf L (value q):ℝ) * ∑ J ∈ pieces a L j C (value q), invN J

variable {C : Cl} {q : Atom} {r : ℕ}

theorem piece_factor (h : J ∈ pieces a L j C I) :
    rankOf L I ≤ j ∧ ∃ A ∈ pile a L (j-rankOf L I) ((cl I)⁻¹ * C), J = I*A := by
  obtain ⟨h₀,⟨A,rfl⟩⟩ := mem_filter.mp h
  obtain ⟨h₁,h₂,h₃⟩ := mem_pile.mp h₀
  have hA := h₁.dvd (dvd_mul_left A I)
  have hI := h₁.dvd (dvd_mul_right I A)
  rw [rank_mul L hI.rich.1.1 hA.rich.1.1] at h₂
  rw [cl_mul hI.rich.1.1 hA.rich.1.1] at h₃
  exact ⟨by omega,A,mem_pile.mpr ⟨hA,by omega,eq_inv_mul_iff_mul_eq.mpr h₃⟩,rfl⟩

theorem pieces_le (hi : I ≠ 0) :
    (∑ J ∈ pieces a L j C I, invN J) ≤
      invN I * massSum a L (j-rankOf L I) ((cl I)⁻¹ * C) := by
  let t := pile a L (j-rankOf L I) ((cl I)⁻¹ * C)
  have hs : pieces a L j C I ⊆ t.image (fun A => I*A) := by
    intro J hJ
    obtain ⟨A,hA,he⟩ := (piece_factor hJ).2
    exact mem_image.mpr ⟨A,hA,he.symm⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg hs fun J _ _ => invN_nonneg _)
  rw [sum_image (mul_right_injective₀ hi).injOn,massSum,mul_sum]
  exact le_of_eq (sum_congr rfl (fun A _ => invN_mul I A))

theorem pieces_end (hl : 0 < L) (hr : rankOf L I = j) (h : J ∈ pieces a L j C I) :
    J = I ∧ cl I = C := by
  obtain ⟨A,hA,rfl⟩ := (piece_factor h).2
  rw [hr,Nat.sub_self] at hA
  have he := mem_singleton.mp (zero_pile a hl _ hA)
  have h₃ := (mem_pile.mp (mem_filter.mp h).1).2.2
  rw [he,mul_one] at h₃ ⊢
  exact ⟨rfl,h₃⟩

theorem pieces_cut (a : Bool) (hl : 0 < L) (hr : rankOf L I = j) (C : Cl) :
    (∑ J ∈ pieces a L j C I, invN J) ≤ if cl I = C then invN I else 0 := by
  split
  · have hu : pieces a L j C I ⊆ {I} := fun _ he => mem_singleton.mpr (pieces_end hl hr he).1
    exact le_trans (sum_le_sum_of_subset_of_nonneg hu (fun J _ _ => invN_nonneg J))
      (sum_singleton _ _).le
  next hn =>
    have he : pieces a L j C I = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun J hj => hn (pieces_end hl hr hj).2)
    rw [he,sum_empty]

theorem atom_total (a : Bool) (hl : 0 < L) (C : Cl) (j : ℕ) :
    (j:ℝ) * massSum a L j C ≤ ∑ q ∈ atoms L, contribution a L j C q := by
  have he (q : Atom) : contribution a L j C q =
      ∑ I ∈ pile a L j C, (if value q ∣ I then (q.2:ℝ) * (rankOf L (value q):ℝ) else 0) * invN I := by
    rw [contribution,pieces,mul_sum,sum_filter]
    exact sum_congr rfl fun _ _ => by rw [ite_mul,zero_mul]
  simp_rw [he]
  rw [sum_comm,massSum,mul_sum]
  refine sum_le_sum fun I hi => ?_
  rw [← sum_mul]
  obtain ⟨h₁,h₂,_⟩ := mem_pile.mp hi
  apply mul_le_mul_of_nonneg_right _ (invN_nonneg I)
  rw [← h₂]
  exact rank_cover hl h₁.rich

theorem atom_range (a : Bool) (hl : 0 < L) (C : Cl) (j : ℕ) :
    (j:ℝ) * massSum a L j C ≤
      ∑ r ∈ Icc (start a) j, ∑ q ∈ sliceQ L r, contribution a L j C q := by
  unfold sliceQ
  rw [sum_fibers]
  apply (atom_total a hl C j).trans
  apply le_of_eq
  symm
  apply sum_subset (filter_subset _ _)
  intro q hq hn
  have hx : pieces a L j C (value q) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun I hI => hn (mem_filter.mpr ⟨hq,?_⟩)
    have hv := (mem_pile.mp (mem_filter.mp hI).1).1.dvd (mem_filter.mp hI).2
    have hn : value q ≠ 1 := by
      have ht := atom_rank_min hl hq
      intro he
      rw [he,rank_one] at ht
      omega
    exact mem_Icc.mpr ⟨hv.rank_ge hl hn,(piece_factor hI).1⟩
  rw [contribution,hx,sum_empty,mul_zero]


end Disc104.Fine
end
