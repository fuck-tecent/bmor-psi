import Conjectures.Goldbach.PcSphericalMobiusParity.SphCombine
import Conjectures.Goldbach.PcParityFiberConditionalBound

open Finset SpherePC
noncomputable section
namespace CheckDD

variable {α β γ δ : Type} [DecidableEq β] [DecidableEq δ]
def mass (s : Finset α) (k : α → β) (f : α → ℂ) : ℝ :=
  ∑ v ∈ s.image k, ‖∑ x ∈ s.filter (fun x => k x = v), f x‖

theorem mass_le_iff (s : Finset α) (k : α → β) (f : α → ℂ) (M : ℝ) :
    mass s k f ≤ (s.card:ℝ) * M ↔
    ∑ x ∈ s, (((fiber s k x).card:ℝ)⁻¹ * ‖∑ y ∈ fiber s k x, f y‖) ≤ (s.card:ℝ)*M := by
  rw [← partition_sum s k]
  have he (v : β) (hv : v ∈ s.image k) :
      ∑ x ∈ s.filter (fun x => k x = v), (((fiber s k x).card:ℝ)⁻¹ * ‖∑ y ∈ fiber s k x, f y‖) =
      ‖∑ x ∈ s.filter (fun x => k x = v), f x‖ := by
    let t := s.filter (fun x => k x = v)
    have hh : t.Nonempty := by
      obtain ⟨x,hx,he⟩ := mem_image.mp hv
      exact ⟨x,mem_filter.mpr ⟨hx,he⟩⟩
    have hc : (t.card:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.card_pos.ne'
    rw [sum_congr (g := fun _ => (t.card:ℝ)⁻¹ * ‖∑ y ∈ t, f y‖) rfl
      (fun x hx => by simp only [fiber,(mem_filter.mp hx).2,t]),
      sum_const,nsmul_eq_mul,mul_inv_cancel_left₀ hc]
  rw [sum_congr rfl he]; rfl

theorem dual_mass {s : Finset α} {k : α → β} {f g : α → ℝ}
    (hf : ∀ x ∈ s, |f x| ≤ 1) (hg : stable s k g) :
    tst s f g ≤ mass s k (fun x => (f x:ℂ)) := by
  rw [tst,mass,← partition_sum s k]
  refine sum_le_sum fun v hv => ?_
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  let T := s.filter (fun x => k x = k a)
  have hh : |∑ x ∈ T, f x| ≤ (T.card:ℝ) := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    exact (sum_le_sum (g := fun _ => 1) (fun x hx => hf x (mem_filter.mp hx).1)).trans_eq
      (by simp [T])
  have he : 0 < (T.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩)
  have hh' : (∑ x ∈ T, f x)^2 ≤ (T.card:ℝ)*|∑ x ∈ T, f x| := by
    rw [← sq_abs,sq]
    exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)
  rw [sum_congr (g := fun x => 2*f x*g a - g a ^ 2) rfl
    (fun x hx => by rw [hg a ha x (mem_filter.mp hx).1 (mem_filter.mp hx).2]),
    sum_sub_distrib,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul,← Complex.ofReal_sum,
    Complex.norm_real,Real.norm_eq_abs]
  apply le_of_mul_le_mul_left _ he
  nlinarith only [hh',sq_nonneg ((∑ x ∈ T, f x) - T.card * g a)]

theorem mass_pair (s : Finset α) (t : Finset γ) (k : α → β) (l : γ → δ)
    (f : α → ℂ) (g : γ → ℂ) :
    mass (s ×ˢ t) (fun z => (k z.1,l z.2)) (fun z => f z.1 * g z.2) =
      mass s k f * mass t l g := by
  have he : (s ×ˢ t).image (fun z => (k z.1,l z.2)) = s.image k ×ˢ t.image l := by
    ext ⟨x,y⟩
    simp only [mem_image,mem_product,Prod.exists,Prod.mk.injEq]
    grind
  rw [mass,he,sum_product,mass,mass,sum_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  have hp : (s ×ˢ t).filter (fun z => (k z.1,l z.2) = (v,w)) =
      s.filter (fun x => k x = v) ×ˢ t.filter (fun y => l y = w) := by
    ext z; simp [and_assoc,and_left_comm,and_comm]
  rw [hp,sum_product,← norm_mul,sum_mul]
  simp only [mul_sum]

theorem mass_cube (s : Finset α) (k : α → β) (f : α → ℂ) (r : ℕ) :
    mass (cube s r) (multi k) (fun z => ∏ j, f (z j)) = mass s k f ^ r := by
  have he : (cube s r).image (multi k) = cube (s.image k) r := by
    ext z
    rw [mem_image,cube,cube,mem]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact fun j => mem_image_of_mem k (mem.mp hx j)
    · intro hz
      choose x hx he using fun j => mem_image.mp (hz j)
      exact ⟨x,mem.mpr hx,funext he⟩
  rw [mass,he]
  have h (z : Fin r → β) : (cube s r).filter (fun x => multi k x = z) =
      grid fun j => s.filter (fun y => k y = z j) := by
    ext x; simp only [cube,mem_filter,mem,multi,funext_iff,forall_and]
  calc
    _ = ∑ z ∈ cube (s.image k) r, ∏ j, ‖∑ y ∈ s.filter (fun y => k y = z j), f y‖ := by
      refine sum_congr rfl fun z _ => ?_
      rw [h,grid,← prod_univ_sum (fun j => s.filter (fun y => k y = z j))
        (fun _ => f),norm_prod]
    _ = ∏ _j : Fin r, mass s k f := (prod_univ_sum (fun _ : Fin r => s.image k)
      (fun _ a => ‖∑ y ∈ s.filter (fun y => k y = a), f y‖)).symm
    _ = _ := by simp

end CheckDD
