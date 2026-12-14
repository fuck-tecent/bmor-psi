import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.IdealConvolution

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Vaughan (Apache-2.0). -/

/- Adapted from zc635, QGold5Vaughan (Apache-2.0). Modified for ideals in number fields. -/

open NumberField Finset
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

variable {I : Ideal (𝓞 K)}

def vaughanCoeffA (U : ℕ) (I : Ideal (𝓞 K)) : ℤ :=
  ∑ D ∈ (idealDivisors I).filter (fun D => Ideal.absNorm D ≤ U), idealMu D

def vaughanCoeffB (U V : ℕ) (I : Ideal (𝓞 K)) : ℝ :=
  ∑ D ∈ (idealDivisors I).filter
    (fun D => Ideal.absNorm D ≤ U ∧ Ideal.absNorm (idealDiv I D) ≤ V),
    (idealMu D : ℝ) * vm (idealDiv I D)

theorem abs_vaughanCoeffA_le (U : ℕ) (I : Ideal (𝓞 K)) :
    |(vaughanCoeffA U I : ℝ)| ≤ ((idealDivisors I).card : ℝ) := by
  rw [vaughanCoeffA,Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _D ∈ (idealDivisors I).filter (fun D => Ideal.absNorm D ≤ U), (1 : ℝ) :=
      sum_le_sum (fun D _ => by exact_mod_cast idealMu_abs_le_one D)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast card_filter_le _ _

theorem abs_vaughanCoeffB_le {U V : ℕ} (hI : I ≠ 0) :
    |vaughanCoeffB U V I| ≤ Real.log (Ideal.absNorm I : ℝ) := by
  unfold vaughanCoeffB
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ D ∈ (idealDivisors I).filter
          (fun D => Ideal.absNorm D ≤ U ∧ Ideal.absNorm (idealDiv I D) ≤ V),
          vm (idealDiv I D) := by
      refine sum_le_sum fun D _ => ?_
      rw [abs_mul,abs_of_nonneg (vm_nonneg _)]
      exact mul_le_of_le_one_left (vm_nonneg _) (by exact_mod_cast idealMu_abs_le_one D)
    _ ≤ ∑ D ∈ idealDivisors I, vm (idealDiv I D) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => vm_nonneg _)
    _ = _ := (sum_idealDivisors_swap hI (fun _ E => vm E)).trans (sum_idealDivisors_vm hI)

private theorem vaughan_small (U V : ℕ) (hI : I ≠ 0) :
    (∑ J ∈ (idealDivisors I).filter (fun J => Ideal.absNorm J ≤ U*V), vaughanCoeffB U V J) =
      ∑ D ∈ idealDivisors I, ∑ E ∈ idealDivisors (idealDiv I D),
        if Ideal.absNorm D ≤ U ∧ Ideal.absNorm E ≤ V then (idealMu D : ℝ) * vm E else 0 := by
  rw [sum_idealDivisors_pair hI (fun D E =>
    if Ideal.absNorm D ≤ U ∧ Ideal.absNorm E ≤ V then (idealMu D : ℝ) * vm E else 0)]
  simp only [← sum_filter]
  refine sum_subset (filter_subset _ _) ?_
  intro J hj hn
  have hj0 := ne_zero_of_dvd_ne_zero hI ((mem_idealDivisors hI).mp hj)
  refine sum_eq_zero fun D hd => ?_
  obtain ⟨hd,hdU,heV⟩ := mem_filter.mp hd
  have hdJ := (mem_idealDivisors hj0).mp hd
  have hu : Ideal.absNorm J ≤ U*V := by
    simpa only [← map_mul,mul_idealDiv hdJ] using Nat.mul_le_mul hdU heV
  exact False.elim (hn (mem_filter.mpr ⟨hj,hu⟩))

private theorem vaughan_trunc (U : ℕ) (hI : I ≠ 0) (hu : Ideal.absNorm I ≤ U) :
    vaughanCoeffA U I = if I = 1 then 1 else 0 := by
  rw [vaughanCoeffA,← sum_idealDivisors_idealMu hI]
  refine sum_subset (filter_subset _ _) ?_
  intro D hd hn
  exact False.elim (hn (mem_filter.mpr
    ⟨hd,(absNorm_le_of_dvd hI ((mem_idealDivisors hI).mp hd)).trans hu⟩))

private theorem vaughan_large {U V : ℕ} (hU : 1 ≤ U) (hI : I ≠ 0)
    (hV : V < Ideal.absNorm I) :
    (∑ D ∈ idealDivisors I, ∑ E ∈ idealDivisors (idealDiv I D),
      if Ideal.absNorm D ≤ U ∧ V < Ideal.absNorm E then (idealMu D : ℝ) * vm E else 0) =
    vm I + ∑ E ∈ (idealDivisors I).filter
      (fun E => V < Ideal.absNorm E ∧ U < Ideal.absNorm (idealDiv I E)),
      (vaughanCoeffA U (idealDiv I E) : ℝ) * vm E := by
  rw [sum_idealDivisors_pair_swap hI (fun D E =>
    if Ideal.absNorm D ≤ U ∧ V < Ideal.absNorm E then (idealMu D : ℝ) * vm E else 0)]
  have singleton : (∑ E ∈ idealDivisors I, if E = I then vm I else 0) = vm I := by
    rw [sum_ite_eq',ite_eq_left ((mem_idealDivisors hI).mpr (dvd_refl _))]
  conv_rhs => lhs; rw [← singleton]
  rw [sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun E he => ?_
  have hd := (mem_idealDivisors hI).mp he
  have hq := idealDiv_ne_zero hI hd
  by_cases hev : V < Ideal.absNorm E
  · simp only [hev,and_true,true_and,← sum_filter,← sum_mul,← Int.cast_sum]
    change (vaughanCoeffA U (idealDiv I E) : ℝ) * vm E = _
    by_cases hi : E = I
    · subst E
      have eq : idealDiv I I = 1 := mul_left_cancel₀ hI
        (by rw [mul_idealDiv (dvd_refl _), mul_one])
      have hle : Ideal.absNorm (idealDiv I I) ≤ U := by rw [eq,map_one]; exact hU
      rw [ite_eq_left rfl,ite_eq_right (not_lt.mpr hle),vaughan_trunc U hq hle,ite_eq_left eq,
        Int.cast_one,one_mul,add_zero]
    rw [ite_eq_right hi,zero_add]
    split
    · rfl
    · rename_i hn
      have hne : idealDiv I E ≠ 1 := by
        intro h
        exact hi (by simpa only [h,mul_one] using mul_idealDiv hd)
      rw [vaughan_trunc U hq (not_lt.mp hn),ite_eq_right hne,Int.cast_zero,zero_mul]
  · have hi : E ≠ I := fun h => hev (h.symm ▸ hV)
    simp only [hev,and_false,false_and,ite_false,ite_eq_right hi,sum_const_zero,add_zero]

private theorem vaughan_split (U V : ℕ) (hI : I ≠ 0) :
    (∑ D ∈ (idealDivisors I).filter (fun D => Ideal.absNorm D ≤ U),
      (idealMu D : ℝ) * Real.log (Ideal.absNorm (idealDiv I D) : ℝ)) =
    (∑ D ∈ idealDivisors I, ∑ E ∈ idealDivisors (idealDiv I D),
      if Ideal.absNorm D ≤ U ∧ Ideal.absNorm E ≤ V then (idealMu D : ℝ) * vm E else 0) +
    (∑ D ∈ idealDivisors I, ∑ E ∈ idealDivisors (idealDiv I D),
      if Ideal.absNorm D ≤ U ∧ V < Ideal.absNorm E then (idealMu D : ℝ) * vm E else 0) := by
  rw [sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun D hd => ?_
  rw [← sum_idealDivisors_vm (idealDiv_ne_zero hI ((mem_idealDivisors hI).mp hd)),
      mul_sum, ← sum_add_distrib]
  by_cases hu : Ideal.absNorm D ≤ U
  · rw [ite_eq_left hu]
    refine sum_congr rfl fun E _ => ?_
    rcases le_or_gt (Ideal.absNorm E) V with hv | hv
    · simp only [hu,hv,not_lt_of_ge hv,true_and,ite_true,ite_false,add_zero]
    · simp only [hu,hv,not_le_of_gt hv,true_and,ite_true,ite_false,zero_add]
  · simp only [hu,false_and,ite_false,add_zero,sum_const_zero]

theorem pointwise_vaughan_identity {U V : ℕ} (hU : 1 ≤ U) {x : Ideal (𝓞 K)} (hx : x ≠ 0)
    (hxV : V < Ideal.absNorm x) :
    vm x =
      (∑ d ∈ (idealDivisors x).filter (fun d => Ideal.absNorm d ≤ U),
        (idealMu d : ℝ) * Real.log (Ideal.absNorm (idealDiv x d) : ℝ)) -
      (∑ k ∈ (idealDivisors x).filter (fun k => Ideal.absNorm k ≤ U * V), vaughanCoeffB U V k) -
      (∑ m ∈ (idealDivisors x).filter
          (fun m => V < Ideal.absNorm m ∧ U < Ideal.absNorm (idealDiv x m)),
        (vaughanCoeffA U (idealDiv x m) : ℝ) * vm m) := by
  rw [vaughan_split U V hx, ← vaughan_small U V hx, vaughan_large hU hx hxV]
  abel

end CMGold
end
