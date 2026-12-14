import Mathlib

namespace TFace
open Finset

theorem lineCount {h N g a : ℕ} (eq : h = N*g) (hn : 12100<N) (f : ℕ→ℤ)
    (hf : ∀ j<h, 0 ≤ f j) (A R q : ℤ) (hq : 0<q.natAbs) (hu : q.natAbs≤29)
    (dv : (N:ℤ) ∣ R*(a:ℤ)-q)
    (hL : ∀ k : ℕ, k<N/1000 → ∀ z : ℕ, z<g →
      1 ≤ f (Int.toNat ((A + R*k + (N:ℤ)*z) % (h:ℤ)))) :
    (h:ℤ) ≤ 1210 * ∑ j ∈ Finset.range h, f j := by
  by_cases hg : g = 0
  · simp [eq,hg]
  have hN : 0<N := by omega
  have hp : 0<h := eq.symm ▸ Nat.mul_pos hN (by omega)
  have he : (h:ℤ) = (N:ℤ)*g := by exact_mod_cast eq
  have hh : (0:ℤ)<h := by exact_mod_cast hp
  let T := range (N/1000) ×ˢ range g
  let val (k z : ℕ) := A + R*k + (N:ℤ)*z
  let F (p : ℕ × ℕ) := ((val p.1 p.2) % (h:ℤ)).toNat
  have inj : Set.InjOn F (T : Set (ℕ × ℕ)) := by
    rintro ⟨k,z⟩ h1 ⟨l,y⟩ h2 ef
    obtain ⟨hk,hz⟩ := mem_product.mp h1
    obtain ⟨hl,hy⟩ := mem_product.mp h2
    simp only [mem_range] at hk hz hl hy
    have ev : val k z ≡ val l y [ZMOD (h:ℤ)] := by
      have e := congrArg (fun n : ℕ => (n:ℤ)) ef
      simpa only [Int.ModEq,F,Int.toNat_of_nonneg (Int.emod_nonneg _ hh.ne')] using e
    have ed := (ev.of_dvd (show (N:ℤ) ∣ h from ⟨g,he⟩)).dvd
    have er : (N:ℤ) ∣ R*((l:ℤ)-k) := by
      convert dvd_sub ed (dvd_mul_right (N:ℤ) ((y:ℤ)-z)) using 1
      unfold val
      ring
    have eqd : (N:ℤ) ∣ q*((l:ℤ)-k) := by
      convert dvd_sub (dvd_mul_of_dvd_left er (a:ℤ)) (dvd_mul_of_dvd_left dv ((l:ℤ)-k)) using 1
      ring
    have qz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs eqd (by
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      apply lt_of_le_of_lt (Nat.mul_le_mul_right _ hu)
      omega)
    have kl : k=l := by
      have := (mul_eq_zero.mp qz).resolve_left (Int.natAbs_pos.mp hq)
      omega
    subst l
    unfold val at ev
    rw [he] at ev
    have ey := Int.ModEq.mul_left_cancel' (show (N:ℤ) ≠ 0 by omega)
      (Int.ModEq.add_left_cancel' _ ev)
    have zy := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ey.dvd (by omega)
    exact Prod.ext rfl (show z=y by omega)
  have sub : T.image F ⊆ range h := by
    intro j hj
    obtain ⟨p,_,rfl⟩ := mem_image.mp hj
    apply mem_range.mpr
    have := Int.emod_lt_of_pos (val p.1 p.2) hh
    unfold F
    omega
  have le : ((N/1000*g:ℕ):ℤ) ≤ ∑ j ∈ range h, f j := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
      (fun j hj _ => hf j (mem_range.mp hj)))
    rw [sum_image inj]
    have e : (∑ _p ∈ T, (1:ℤ)) = ((N/1000*g:ℕ):ℤ) := by simp [T]
    rw [← e]
    apply sum_le_sum
    intro p hp
    obtain ⟨k,z⟩ := mem_product.mp hp
    exact hL p.1 (mem_range.mp k) p.2 (mem_range.mp z)
  have lb : N ≤ 1210*(N/1000) := by omega
  have goal : h ≤ 1210*(N/1000*g) := by
    rw [eq,← mul_assoc]
    exact Nat.mul_le_mul_right _ lb
  exact le_trans (by exact_mod_cast goal : (h:ℤ) ≤ 1210*((N/1000*g:ℕ):ℤ))
    (mul_le_mul_of_nonneg_left le (by norm_num))

end TFace
