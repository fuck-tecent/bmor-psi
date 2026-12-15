import Conjectures.Goldbach.PcSphericalMobiusParity.SphCharacters

open Finset SpherePC
noncomputable section
namespace CheckDD

variable {α β : Type} [DecidableEq β] {h T : ℕ} {s : Finset α} {z : α → Fin h → ℤ}

theorem one_bound (hz : ∀ x ∈ s, z x ∈ pat h T) (f : α → ℂ) {v} (hv : v ∈ pat h T) :
    let L := 2*T+1
    (((L^h:ℕ):ℝ)) * ‖∑ x ∈ s.filter (fun x => z x = v), f x‖ ≤
      ∑ j ∈ freq h L, ‖∑ x ∈ s, f x * chi L j (z x)‖ := by
  intro L
  have he : ((L^h:ℕ):ℂ) * ∑ x ∈ s.filter (fun x => z x = v), f x =
      ∑ j ∈ freq h L, (∑ x ∈ s, f x * chi L j (z x)) * Dp.e (-arg L j v) := by
    simp only [sum_mul,sum_filter,mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    simp only [mul_assoc,← mul_sum,orth (hz x hx) hv,L]
    split <;> ring
  rw [← Complex.norm_natCast,← norm_mul,he]
  refine (norm_sum_le _ _).trans_eq ?_
  exact sum_congr rfl (fun j _ => by rw [norm_mul,Dp.e_norm',mul_one])

theorem invert_mass (k : α → β) (hz : ∀ x ∈ s, z x ∈ pat h T) (f : α → ℂ) {M : ℝ}
    (hm : ∀ j ∈ freq h (2*T+1),
      mass s k (fun x => f x * chi (2*T+1) j (z x)) ≤ M) :
    mass s (fun x => (k x,z x)) f ≤ (((2*T+1)^h:ℕ):ℝ) * M := by
  let L := 2*T+1
  have hs : s.image (fun x => (k x,z x)) ⊆ s.image k ×ˢ pat h T := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact mem_product.mpr ⟨mem_image_of_mem _ hx,hz x hx⟩
  unfold mass
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => norm_nonneg _)).trans ?_
  rw [sum_product]
  calc
    _ ≤ ∑ u ∈ s.image k, ∑ j ∈ freq h L, ‖∑ x ∈ s.filter (fun x => k x = u),
        f x * chi L j (z x)‖ := by
      refine sum_le_sum fun u _ => ?_
      have hp : 0 < ((L^h:ℕ):ℝ) := by unfold L;positivity
      apply le_of_mul_le_mul_left _ hp
      rw [mul_sum]
      conv_rhs =>
        lhs
        rw [show (((L^h:ℕ):ℝ)) = ((pat h T).card:ℝ) by rw [pat_card]]
      rw [← nsmul_eq_mul,← sum_const]
      refine sum_le_sum fun v hv => ?_
      have h1 := one_bound (s := s.filter fun x => k x = u) (z := z)
        (fun x hx => hz x (mem_filter.mp hx).1) f hv
      simpa only [filter_filter,Prod.mk.injEq,L] using h1
    _ ≤ _ := by
      rw [sum_comm]
      exact (sum_le_sum (s := freq h L) (g := fun _ => M) hm).trans_eq (by
        rw [sum_const,nsmul_eq_mul,freq_card])

end CheckDD
