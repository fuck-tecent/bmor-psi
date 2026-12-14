import Conjectures.Goldbach.Ogp07CancellationBoth.PeluseBoxNorms
import Conjectures.Goldbach.Ogp02GowersShort.Cubes

noncomputable section
open OGPWindow Finset
open scoped Classical ComplexConjugate
namespace Conjectures.Goldbach.Ogp07.Peluse.Varied

def cut (M : ℕ) (f : ℕ → ℂ) (x : ℤ) : ℂ :=
  if 1 ≤ x ∧ x ≤ (M : ℤ) then f x.toNat else 0

lemma delta_mem {M s : ℕ} {f : ℕ → ℂ} {x : ℤ} {h : Fin s → ℤ}
    (hn : deltaVec h (cut M f) x ≠ 0) : (x,h) ∈ cubes s M := by
  rw [deltaVec_eq_prod] at hn
  apply cubes_iff.mpr
  intro S
  by_contra hbad
  apply hn
  apply prod_eq_zero (mem_univ (bits S))
  change conjPow _ (cut M f (vertex x h (bits S))) = 0
  rw [show vertex x h (bits S) = pt (x,h) S from vertex_bits (x,h) S]
  simp [cut,hbad,conjPow]

lemma delta_sum (M s : ℕ) (f : ℕ → ℂ) :
    total s M f = ∑ p ∈ cubes s M, deltaVec p.2 (cut M f) p.1 := by
  rw [integer_total, integerTotal,box_eq]
  refine sum_congr rfl fun p hp => ?_
  rw [deltaVec_eq_prod]
  refine prod_congr rfl fun ε _ => ?_
  have hv : 1 ≤ vertex p.1 p.2 ε ∧ vertex p.1 p.2 ε ≤ (M:ℤ) := by
    simpa only [← vertex_bits,bits_support] using (cubes_iff.mp hp (OGPWindow.support ε))
  change factor _ _ _ _ = conjPow (OGPWindow.support ε).card (cut M f (vertex p.1 p.2 ε))
  simp only [factor,cut,ite_eq_left hv,conjPow,← Nat.not_even_iff_odd,ite_not]

lemma delta_all (M s : ℕ) (f : ℕ → ℂ) (d : Fin s → ℤ) :
    ∑' x, deltaVec d (cut M f) x = ∑ x ∈ Icc 1 (M:ℤ), deltaVec d (cut M f) x := by
  apply tsum_eq_sum
  intro x hx
  by_contra hn
  exact hx (mem_product.mp (mem_filter.mp (delta_mem hn)).1).1

lemma delta_pair (M s : ℕ) (f : ℕ → ℂ) (d : Fin s → ℤ) (x y : ℤ) :
    deltaVec (Fin.cons (α := fun _ => ℤ) (y-x) d) (cut M f) x =
      deltaVec d (cut M f) x * star (deltaVec d (cut M f) y) := by
  simp [deltaVec,delta1,add_sub_cancel]

lemma squares_total (M s : ℕ) (f : ℕ → ℂ) (T : Finset (Fin s → ℤ))
    (ht : Fintype.piFinset (fun _ : Fin s => Icc (-(M:ℤ)) (M:ℤ)) ⊆ T) :
    ∑ d ∈ T, ‖∑' x, deltaVec d (cut M f) x‖ ^ 2 = ‖total (s+1) M f‖ := by
  let I := Icc 1 (M:ℤ)
  let F := cut M f
  have he : total (s+1) M f = ∑ p ∈ T ×ˢ (I ×ˢ I),
      deltaVec p.1 F p.2.1 * star (deltaVec p.1 F p.2.2) := by
    rw [delta_sum]
    refine sum_bij_ne_zero (fun p _ _ => (Fin.tail p.2,p.1,p.1+p.2 0)) ?_ ?_ ?_ ?_
    · intro p hp _
      obtain ⟨hx,hd⟩ := mem_product.mp (mem_filter.mp hp).1
      refine mem_product.mpr ⟨ht (Fintype.mem_piFinset.mpr fun i =>
        Fintype.mem_piFinset.mp hd i.succ),mem_product.mpr ⟨hx,?_⟩⟩
      simpa [I,pt] using (cubes_iff.mp hp {0})
    · rintro ⟨x,h⟩ _ _ ⟨y,k⟩ _ _ eq
      simp only [Prod.mk.injEq] at eq
      obtain ⟨h₁,rfl,h₂⟩ := eq
      congr 1
      funext i
      cases i using Fin.cases with
      | zero => exact add_left_cancel h₂
      | succ i => exact congrFun h₁ i
    · rintro ⟨d,x,y⟩ _ hn
      have h : deltaVec (Fin.cons (α := fun _ => ℤ) (y-x) d) F x ≠ 0 := by
        rw [delta_pair]
        exact hn
      refine ⟨_,delta_mem h,h,?_⟩
      simp
    · intro p _ _
      rw [deltaVec,delta1]
  have hsq : total (s+1) M f = ((∑ d ∈ T, ‖∑' x, deltaVec d (cut M f) x‖ ^ 2 : ℝ) : ℂ) := by
    rw [he, sum_product, Complex.ofReal_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [delta_all, Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul_sum, sum_product]
    <;> rfl
  rw [hsq,Complex.norm_real,Real.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]

end Conjectures.Goldbach.Ogp07.Peluse.Varied
