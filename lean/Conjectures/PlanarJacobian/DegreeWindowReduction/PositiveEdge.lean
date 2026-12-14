import Conjectures.PlanarJacobian.DegreeWindowReduction.LargeRoot

namespace DegreeWindow
open Polynomial
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
variable {ρ σ d a b j n : ℕ} {i : ℤ} {f w : k[X]} {c : k}

/-- Two ordinates on the same primitive weight line differ by a multiple of ρ. -/
theorem ordinate_gap {x y D : ℤ} (cop : Nat.Coprime ρ σ) (le : j ≤ n)
    (lo : (ρ : ℤ)*x + σ*j = D) (hi : (ρ : ℤ)*y + σ*n = D) : ρ ∣ n-j := by
  have div : (ρ : ℤ) ∣ (σ : ℤ)*((n-j : ℕ) : ℤ) := by
    refine ⟨x-y, ?_⟩
    rw [Nat.cast_sub le]
    linear_combination hi - lo
  exact cop.dvd_of_dvd_mul_left (by exact_mod_cast div)

/-- A missing penultimate coefficient rules out a single nonzero root.
    A lower term rules out a pure power of X. -/
theorem two_roots_of_gap (deg : f.natDegree = b) (low : ∃ j ∈ f.support, j < b)
    (gap : f.coeff (b-1) = 0) :
    ∃ x y : k, f.IsRoot x ∧ f.IsRoot y ∧ x ≠ y := by
  classical
  obtain ⟨j,hj,lt⟩ := low
  have hb : 0 < b := by omega
  have hf : f ≠ 0 := by intro z; simp [z] at hj
  have card : f.roots.card = b := (IsAlgClosed.splits f).natDegree_eq_card_roots.symm.trans deg
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < f.roots.card by omega)
  by_contra bad
  have all : f.roots = Multiset.replicate b x := by
    rw [← card]
    apply Multiset.eq_replicate_card.mpr
    intro y hy
    by_contra ne
    exact bad ⟨x, y, (mem_roots hf).mp hx, (mem_roots hf).mp hy, Ne.symm ne⟩
  have hn : f.nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by omega), deg]
    exact gap
  have s := (IsAlgClosed.splits f).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  rw [hn, all, Multiset.sum_replicate, nsmul_eq_mul] at s
  have hx0 : x = 0 := by
    simpa [leadingCoeff_ne_zero.mpr hf, (Nat.cast_ne_zero.mpr hb.ne' : (b:k) ≠ 0)] using s.symm
  have total : f.rootMultiplicity 0 = b := by rw [← count_roots, all, hx0]; simp
  have bound := natTrailingDegree_le_of_mem_supp j hj
  rw [← rootMultiplicity_eq_natTrailingDegree'] at bound
  omega

theorem positive_weight_arithmetic (hs : 0 < σ) (hr : 0 < ρ) (hb : 0 < b)
    (hd : d = ρ*a + σ*b) (hn : 2 ≤ n) (gap : ρ ∣ n-1)
    (bal : d*n = b*(ρ+σ)) : a = 0 ∧ σ = 1 ∧ n = ρ+1 := by
  have high := Nat.le_of_dvd (by omega : 0 < n-1) gap
  have lo : σ*n ≤ ρ+σ := by
    apply Nat.le_of_mul_le_mul_left _ hb
    rw [← bal, ← Nat.mul_assoc, Nat.mul_comm b σ]
    exact Nat.mul_le_mul_right n (by omega)
  have h₁ := Nat.mul_le_mul_left σ (show ρ+1 ≤ n by omega)
  rw [Nat.mul_add, Nat.mul_one] at h₁
  have h₂ : σ ≤ 1 := Nat.le_of_mul_le_mul_right (by rw [Nat.one_mul]; omega) hr
  have one : σ = 1 := by omega
  subst σ
  rw [Nat.one_mul] at lo hd
  have eq : n = ρ+1 := by omega
  rw [eq] at bal
  have db := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos ρ) bal
  have az := (Nat.mul_eq_zero.mp (show ρ*a = 0 by omega)).resolve_left hr.ne'
  exact ⟨az, rfl, eq⟩

/-- At the first positive face the companion has at least two roots.
    Its grid then forces its degree to be at least ρ+1. -/
theorem positive_edge_degree (hs : 0 < σ) (hlt : σ < ρ) (cop : Nat.Coprime ρ σ)
    (hd : d = ρ*a + σ*b) (deg : f.natDegree = b) (low : ∃ j ∈ f.support, j < b)
    (grid : ∀ j ∈ f.support, ∃ x : ℤ, (ρ:ℤ)*x + σ*j = d)
    (hc : c ≠ 0)
    (eqn : C (d:k)*f*w.derivative - C ((ρ+σ:ℕ):k)*f.derivative*w = C c*f)
    (hw : (ρ:ℤ)*i + σ*w.natDegree = ((ρ+σ:ℕ):ℤ)) :
    a = 0 ∧ σ = 1 ∧ w.natDegree = ρ+1 := by
  classical
  have hb : 0 < b := by obtain ⟨_,_,lt⟩ := low; omega
  have hf : f ≠ 0 := by intro z; simp [z] at deg; omega
  have top : b ∈ f.support := deg ▸ natDegree_mem_support_of_ne_zero hf
  have missing : f.coeff (b-1) = 0 := by
    by_contra nz
    obtain ⟨x,hx⟩ := grid _ (mem_support_iff.mpr nz)
    obtain ⟨y,hy⟩ := grid b top
    have h := ordinate_gap cop (Nat.sub_le b 1) hx hy
    rw [show b-(b-1) = 1 by omega] at h
    have := Nat.eq_one_of_dvd_one h
    omega
  obtain ⟨x,y,hx,hy,ne⟩ := two_roots_of_gap deg low missing
  have hD : 0 < ρ+σ := by omega
  have nw : w ≠ 0 := by intro z; simp [z,hc,hf] at eqn
  have sub : ({x,y} : Finset k).val ⊆ w.roots := by
    intro u hu
    apply (mem_roots nw).mpr
    refine companion_root hf hD ?_ eqn
    simp only [Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  have hn : 2 ≤ w.natDegree := by simpa [ne] using card_le_degree_of_subset_roots sub
  have base : (ρ:ℤ)*1 + σ*((1:ℕ):ℤ) = ((ρ+σ:ℕ):ℤ) := by simp
  have gap := ordinate_gap cop (by omega : 1 ≤ w.natDegree) base hw
  have bal := companion_balance hf hD hc hx hy ne eqn
  rw [deg] at bal
  exact positive_weight_arithmetic hs (by omega) hb hd hn gap bal

end DegreeWindow
