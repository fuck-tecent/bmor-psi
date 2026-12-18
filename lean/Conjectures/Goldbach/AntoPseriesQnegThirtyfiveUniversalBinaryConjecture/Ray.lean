import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Shift

/-! Sharp truncated sums for *all* nontrivial finite ray characters of discriminant −35.
Pass from the full ring lattice to ideals by the two generators in each fibre.
The polynomial dependence on the conductor suffices for the logarithmic derivative. -/
open NumberField Finset CMGold MaynardFiniteRay
open scoped Classical nonZeroDivisors
noncomputable section
namespace Disc35

variable {d J : Idl} {χ : MulChar (O ⧸ d) ℂ} {ξ : Idl →*₀ ℂ}

def sector (J : Idl) (N : ℕ) := (idealBall K N).filter (fun I => (cl I)⁻¹ = cl J)

theorem mem_sector {I : Idl} {N : ℕ} (hj : J ≠ 0) :
    I ∈ sector J N ↔ I ≠ 0 ∧ I.absNorm ≤ N ∧ cl (J*I) = 1 := by
  rw [sector,mem_filter,mem_idealBall,and_assoc]
  refine and_congr_right fun hi => and_congr_right fun _ => ?_
  rw [cl_mul hj hi,eq_comm,eq_inv_iff_mul_eq_one]

theorem two_generators {I : Idl} {N : ℕ} (hj : J ≠ 0) (hi : I ∈ sector J N) :
    ((disk (J.absNorm * N)).filter (fun x => prin x = J*I)).card = 2 := by
  obtain ⟨h0,hl,hp⟩ := (mem_sector hj).mp hi
  obtain ⟨a,ha⟩ := (cl_principal (mul_ne_zero hj h0)).mp hp
  have hn : a ≠ 0 := ne_of_prin (ha ▸ mul_ne_zero hj h0)
  have hh : a ≠ -a := by
    intro h
    apply hn
    have he := congrArg (fun x : R => x.re) h
    have hf := congrArg (fun x : R => x.im) h
    simp only [QuadraticAlgebra.re_neg,QuadraticAlgebra.im_neg] at he hf
    ext <;> simp only [QuadraticAlgebra.re_zero,QuadraticAlgebra.im_zero] <;> omega
  have he : ((disk (J.absNorm * N)).filter (fun x => prin x = J*I)) = {a,-a} := by
    ext x
    rw [mem_filter,mem_insert,mem_singleton,disk_norm]
    constructor
    · exact fun h => pair_sign (ha.symm.trans h.2.symm)
    intro h
    have e : prin x = J*I := by rcases h with rfl|rfl <;> simp [ha,prin_neg]
    exact ⟨by rw [e,map_mul]; exact Nat.mul_le_mul_left _ hl,e⟩
  rw [he]
  simp [hh]

theorem trivial_zero (hχ : χ ≠ 1) : χ 0 = 0 := by
  cases subsingleton_or_nontrivial (O ⧸ d) with
  | inl hs =>
    exfalso
    apply hχ
    apply MulChar.eq_one_iff.mpr
    intro a
    rw [Subsingleton.elim (a.val) (1:O ⧸ d),map_one]
  | inr ht => exact MulChar.map_zero _

theorem sharp_orbit (h : Realizes χ ξ) (hχ : χ ≠ 1) (hj : J ≠ 0) (N : ℕ) :
    (∑ x ∈ disk (J.absNorm*N), latticeWeight χ J (iso x)) =
      2 * ξ J * ∑ I ∈ sector J N, ξ I := by
  let S := disk (J.absNorm*N)
  let T := sector J N
  let f (x : R) (I : Idl) := if prin x = J*I then ξ (J*I) else 0
  have he (x : R) (hx : x ∈ S) : latticeWeight χ J (iso x) = ∑ I ∈ T, f x I := by
    by_cases hz : x = 0
    · subst x
      have hn (I : Idl) (hi : I ∈ T) : f 0 I = 0 := by
        have hh := mul_ne_zero hj ((mem_sector hj).mp hi).1
        simp only [f,prin_zero,ite_eq_right (Ne.symm hh)]
      rw [sum_eq_zero hn]
      simp [latticeWeight,trivial_zero hχ]
    by_cases hd : J ∣ prin x
    · obtain ⟨I,hI⟩ := hd
      have hi : I ≠ 0 := fun e => prin_nz hz (by rw [hI,e,mul_zero])
      have hmem : I ∈ T := by
        apply (mem_sector hj).mpr
        have ht := disk_norm.mp hx
        rw [hI,map_mul] at ht
        exact ⟨hi, Nat.le_of_mul_le_mul_left ht (norm_pos hj),by rw [← hI];exact cl_span _⟩
      rw [sum_eq_single_of_mem I hmem]
      · have ha : iso x ∈ J := (red_zero J x).mp ((red_iff_dvd J x).mpr ⟨I,hI⟩)
        rw [latticeWeight,ite_eq_left ha,← h _ (by simpa using hz)]
        simp only [f,ite_eq_left hI,← hI]
        rfl
      intro A _ hA
      exact ite_eq_right (fun e => hA (mul_left_cancel₀ hj (e.symm.trans hI)))
    have ha : iso x ∉ J := fun h' => hd ((red_iff_dvd J x).mp ((red_zero J x).mpr h'))
    rw [latticeWeight,ite_eq_right ha]
    exact (sum_eq_zero (fun I _ => ite_eq_right (fun e => hd ⟨I,e⟩))).symm
  rw [sum_congr (s₂:=S) rfl he,sum_comm,mul_sum]
  refine sum_congr rfl (fun I hi => ?_)
  dsimp only [f]
  rw [← sum_filter,sum_const,show (S.filter (fun x => prin x = J*I)).card = 2 from
    two_generators hj hi,nsmul_eq_mul,Nat.cast_ofNat,map_mul,mul_assoc]

theorem sharp_uniform :
    ∃ C : ℝ, ∃ L : ℕ, 1 ≤ C ∧ ∀ d : Idl, d ≠ 0 →
      ∀ χ : MulChar (O ⧸ d) ℂ, χ ≠ 1 → ∀ ξ, Realizes χ ξ →
      DirBound ξ (1/2) (C * (d.absNorm:ℝ)^L) := by
  obtain ⟨A,hA,hrep⟩ := small_class_representative K
  let L := (deg K+1)*1+deg K
  have hn : (1:ℝ) ≤ classNumber K := by exact_mod_cast classNumber_pos K
  refine ⟨(classNumber K:ℝ)*(36*A^(1+1:ℕ)),L,one_le_mul_of_one_le_of_one_le hn
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hA)),?_⟩
  intro d hd χ hχ ξ h N hN
  choose r hr hc hs using hrep d hd
  have he (C : Cl) : cl (r C).val = C := by
    rw [cl_eq (nonZeroDivisors.coe_ne_zero (r C))]
    exact hr C
  rw [← sum_fiberwise (idealBall K N) (fun I => (cl I)⁻¹)]
  apply (norm_sum_le _ _).trans
  let E := 36*A^(1+1:ℕ)*(d.absNorm:ℝ)^L*(N:ℝ)^(1-1/2:ℝ)
  calc
    _ ≤ ∑ _C : Cl, E := by
      apply sum_le_sum
      intro C _
      have hx := Ideal.absNorm_pos_of_nonZeroDivisors (r C)
      have hy := norm_pos hd
      have ht := sharp_lattice hd (nonZeroDivisors.coe_ne_zero (r C)) (hc C) hχ _
        (Nat.mul_pos hx hN)
      rw [Nat.cast_mul] at ht
      have hb : ‖∑ x ∈ disk ((r C).val.absNorm * N), latticeWeight χ (r C).val (iso x)‖ ≤ E :=
        ht.trans (small_class_bound (by exact_mod_cast hx) (by exact_mod_cast hy)
          (by norm_num) (hs C) (by norm_num) N)
      rw [sharp_orbit h hχ (nonZeroDivisors.coe_ne_zero (r C)),norm_mul,norm_mul,
        h.norm_of_coprime hd _ (hc C),mul_one,Complex.norm_ofNat,sector,he] at hb
      exact (le_mul_of_one_le_left (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans hb
    _ = _ := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      dsimp only [E,classNumber]
      simp only [mul_assoc]

theorem sharp_nonzero (hd : d ≠ 0) (hχ : χ ≠ 1) (h : Realizes χ ξ)
    (s : ℂ) (hs : 1/2 < s.re) : qLFunction ξ s ≠ 0 := by
  obtain ⟨C,L,hC,hb⟩ := sharp_uniform
  have hp : (1:ℝ) ≤ d.absNorm := by exact_mod_cast norm_pos hd
  exact Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ray.nonzero hd h
    (by norm_num) le_rfl (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hp))
    (hb d hd χ hχ ξ h) s (by linarith)

end Disc35
end
