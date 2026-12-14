import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMBasic

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.

open NumberField Finset
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

variable {I J D P : Ideal (𝓞 K)}

theorem absNorm_pos (hI : I ≠ 0) : 0 < Ideal.absNorm I :=
  Nat.pos_of_ne_zero (fun h => hI (Ideal.absNorm_eq_zero_iff.mp h))

theorem absNorm_le_of_dvd (hI : I ≠ 0) (hd : D ∣ I) :
    Ideal.absNorm D ≤ Ideal.absNorm I :=
  Nat.le_of_dvd (absNorm_pos hI) (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hd))

theorem two_le_absNorm_of_prime (hp : Prime P) : 2 ≤ Ideal.absNorm P := by
  have hn := absNorm_pos hp.ne_zero
  have hne : Ideal.absNorm P ≠ 1 :=
    fun h => hp.not_isUnit (Ideal.isUnit_iff.mpr (Ideal.absNorm_eq_one_iff.mp h))
  omega

theorem sum_idealBall_eq_sum_norm {M : Type*} [AddCommMonoid M] (X : ℕ)
    (f : Ideal (𝓞 K) → M) :
    (∑ I ∈ idealBall K X, f I) = ∑ n ∈ Finset.Icc 1 X, ∑ I ∈ idealLayer K n, f I := by
  have hmap : Set.MapsTo (fun I : Ideal (𝓞 K) => Ideal.absNorm I) ↑(idealBall K X) ↑(Finset.Icc 1 X) := by
    intro I hI
    obtain ⟨hn,hl⟩ := mem_idealBall.mp hI
    exact Finset.mem_Icc.mpr ⟨absNorm_pos hn,hl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap f]
  refine sum_congr rfl fun n hn => ?_
  congr 1
  ext I
  simp only [mem_filter, mem_idealBall, mem_idealLayer]
  exact ⟨fun ⟨⟨h,_⟩,he⟩ => ⟨h,he⟩,
    fun ⟨h,he⟩ => ⟨⟨h,he ▸ (Finset.mem_Icc.mp hn).2⟩,he⟩⟩

def idealDivisors (I : Ideal (𝓞 K)) : Finset (Ideal (𝓞 K)) :=
  (idealBall K (Ideal.absNorm I)).filter (· ∣ I)

theorem mem_idealDivisors (hI : I ≠ 0) : D ∈ idealDivisors I ↔ D ∣ I := by
  rw [idealDivisors,mem_filter,mem_idealBall]
  exact ⟨And.right, fun h => ⟨⟨ne_zero_of_dvd_ne_zero hI h,absNorm_le_of_dvd hI h⟩,h⟩⟩

theorem idealDivisors_zero : idealDivisors (0 : Ideal (𝓞 K)) = ∅ := by
  ext D
  simp only [idealDivisors, mem_filter, mem_idealBall, notMem_empty, iff_false]
  rintro ⟨⟨hne,hle⟩,_⟩
  have h0 : Ideal.absNorm (0 : Ideal (𝓞 K)) = 0 := Ideal.absNorm_eq_zero_iff.mpr rfl
  rw [h0] at hle
  exact (absNorm_pos hne).not_ge hle

theorem idealDivisors_one : idealDivisors (1 : Ideal (𝓞 K)) = {1} := by
  ext D
  rw [mem_idealDivisors one_ne_zero,mem_singleton]
  exact ⟨fun h => (isUnit_of_dvd_one h).eq_one, fun h => h ▸ dvd_refl _⟩

def idealDiv (I D : Ideal (𝓞 K)) : Ideal (𝓞 K) :=
  if h : D ∣ I then Classical.choose h else 0

omit [NumberField K] in
theorem mul_idealDiv (h : D ∣ I) : D * idealDiv I D = I := by
  rw [idealDiv,dite_eq_left h]
  exact (Classical.choose_spec h).symm

theorem idealDiv_mul_right (h : D ≠ 0) : idealDiv (D * J) D = J :=
  mul_left_cancel₀ h (mul_idealDiv (dvd_mul_right _ _))

theorem idealDiv_mul_left (h : D ≠ 0) : idealDiv (J * D) D = J := by
  rw [mul_comm J D,idealDiv_mul_right h]

omit [NumberField K] in
theorem idealDiv_ne_zero (hI : I ≠ 0) (h : D ∣ I) : idealDiv I D ≠ 0 :=
  fun h0 => hI (by rw [← mul_idealDiv h,h0,mul_zero])

omit [NumberField K] in
theorem idealDiv_dvd (h : D ∣ I) : idealDiv I D ∣ I :=
  ⟨D, by rw [mul_comm, mul_idealDiv h]⟩

theorem idealDiv_idealDiv (hI : I ≠ 0) (h : D ∣ I) : idealDiv I (idealDiv I D) = D :=
  mul_left_cancel₀ (idealDiv_ne_zero hI h) (by
    rw [mul_idealDiv (idealDiv_dvd h), mul_comm, mul_idealDiv h])

theorem vm_zero : vm (0 : Ideal (𝓞 K)) = 0 := by
  rw [vm,dite_eq_right not_isPrimePow_zero]

theorem vm_one : vm (1 : Ideal (𝓞 K)) = 0 := by
  rw [vm,dite_eq_right not_isPrimePow_one]

theorem vm_nonneg (I : Ideal (𝓞 K)) : 0 ≤ vm I := by
  unfold vm
  split
  · rename_i h
    obtain ⟨k,hp,_,_⟩ := Classical.choose_spec h
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ Ideal.absNorm (Classical.choose h) from
      absNorm_pos hp.ne_zero))
  · exact le_rfl

theorem vm_prime_pow (hp : Prime P) {k : ℕ} (hk : 0 < k) :
    vm (P ^ k) = Real.log (Ideal.absNorm P : ℝ) := by
  have h : IsPrimePow (P^k) := ⟨P,k,hp,hk,rfl⟩
  rw [vm,dite_eq_left h]
  obtain ⟨j,hq,hj,he⟩ := Classical.choose_spec h
  have hd : Classical.choose h ∣ P := hq.dvd_of_dvd_pow
    (he ▸ dvd_pow_self _ hj.ne')
  have ha := (hq.dvd_prime_iff_associated hp).mp hd
  rw [dvd_antisymm ha.dvd ha.symm.dvd]

theorem vm_prime (hp : Prime P) : vm P = Real.log (Ideal.absNorm P : ℝ) := by
  simpa only [pow_one] using vm_prime_pow hp Nat.one_pos

theorem vm_le_log_absNorm (I : Ideal (𝓞 K)) : vm I ≤ Real.log (Ideal.absNorm I : ℝ) := by
  by_cases hi : I = 0
  · subst I
    rw [vm_zero, show Ideal.absNorm (0 : Ideal (𝓞 K)) = 0 by exact Ideal.absNorm_eq_zero_iff.mpr rfl]
    simp
  by_cases h : IsPrimePow I
  · obtain ⟨P,k,hp,hk,rfl⟩ := h
    rw [vm_prime_pow hp hk]
    exact Real.log_le_log (by exact_mod_cast absNorm_pos hp.ne_zero)
      (by exact_mod_cast absNorm_le_of_dvd hi (dvd_pow_self P hk.ne'))
  · rw [vm,dite_eq_right h]
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ Ideal.absNorm I from absNorm_pos hi))

def idealMu (I : Ideal (𝓞 K)) : ℤ :=
  if I = 0 then 0 else if Squarefree I then
    (-1:ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors I).card else 0

theorem idealMu_zero : idealMu (0 : Ideal (𝓞 K)) = 0 := by simp [idealMu]

theorem idealMu_one : idealMu (1 : Ideal (𝓞 K)) = 1 := by
  rw [idealMu,ite_eq_right one_ne_zero,ite_eq_left squarefree_one,
    UniqueFactorizationMonoid.normalizedFactors_one,Multiset.card_zero,pow_zero]

theorem idealMu_abs_le_one (I : Ideal (𝓞 K)) : |idealMu I| ≤ 1 := by
  unfold idealMu
  split_ifs <;> simp [abs_pow]

theorem idealMu_prime (hp : Prime P) : idealMu P = -1 := by
  rw [idealMu,ite_eq_right hp.ne_zero,ite_eq_left hp.squarefree,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hp.irreducible,
    Multiset.card_singleton,pow_one]

theorem sum_idealDivisors_prime_pow {M : Type*} [AddCommMonoid M] (hp : Prime P)
    (k : ℕ) (f : Ideal (𝓞 K) → M) :
    (∑ D ∈ idealDivisors (P ^ k), f D) = ∑ i ∈ range (k+1), f (P ^ i) := by
  symm
  refine sum_bij (fun i _ => P^i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    exact (mem_idealDivisors (pow_ne_zero k hp.ne_zero)).mpr
      (pow_dvd_pow P (Nat.lt_succ_iff.mp (mem_range.mp hi)))
  · intro i _ j _ hij
    have he := congrArg Ideal.absNorm hij
    rw [map_pow,map_pow] at he
    exact Nat.pow_right_injective (two_le_absNorm_of_prime hp) he
  · intro D hd
    obtain ⟨i,hi,ha⟩ := (dvd_prime_pow hp k).mp
      ((mem_idealDivisors (pow_ne_zero k hp.ne_zero)).mp hd)
    exact ⟨i,mem_range.mpr (Nat.lt_succ_iff.mpr hi),dvd_antisymm ha.symm.dvd ha.dvd⟩

theorem sum_idealDivisors_mul {M : Type*} [AddCommMonoid M] (hI : I ≠ 0) (hJ : J ≠ 0)
    (h : IsRelPrime I J) (f : Ideal (𝓞 K) → M) :
    (∑ D ∈ idealDivisors (I * J), f D) =
      ∑ A ∈ idealDivisors I, ∑ B ∈ idealDivisors J, f (A * B) := by
  rw [← sum_product']
  symm
  refine sum_bij (fun t _ => t.1 * t.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    obtain ⟨ha,hb⟩ := mem_product.mp ht
    exact (mem_idealDivisors (mul_ne_zero hI hJ)).mpr
      (mul_dvd_mul ((mem_idealDivisors hI).mp ha) ((mem_idealDivisors hJ).mp hb))
  · rintro ⟨A,B⟩ ht ⟨C,D⟩ hu he
    simp only [mem_product, mem_idealDivisors hI, mem_idealDivisors hJ] at ht hu
    change A * B = C * D at he
    have hac : A = C := by
      apply dvd_antisymm
      · exact ((h.of_dvd_left ht.1).of_dvd_right hu.2).dvd_of_dvd_mul_right
          (show A ∣ C * D by rw [← he]; exact dvd_mul_right _ _)
      · exact ((h.of_dvd_left hu.1).of_dvd_right ht.2).dvd_of_dvd_mul_right
          (show C ∣ A * B by rw [he]; exact dvd_mul_right _ _)
    subst C
    exact Prod.ext rfl (mul_left_cancel₀ (ne_zero_of_dvd_ne_zero hI ht.1) he)
  · intro D hd
    obtain ⟨A,B,ha,hb,he⟩ := exists_dvd_and_dvd_of_dvd_mul
      ((mem_idealDivisors (mul_ne_zero hI hJ)).mp hd)
    exact ⟨(A,B),mem_product.mpr ⟨(mem_idealDivisors hI).mpr ha,
      (mem_idealDivisors hJ).mpr hb⟩,he.symm⟩

theorem idealMu_mul (hI : I ≠ 0) (hJ : J ≠ 0) (h : IsRelPrime I J) :
    idealMu (I * J) = idealMu I * idealMu J := by
  simp only [idealMu,ite_eq_right hI,ite_eq_right hJ,ite_eq_right (mul_ne_zero hI hJ),
    squarefree_mul_iff, h, true_and, UniqueFactorizationMonoid.normalizedFactors_mul hI hJ,
    Multiset.card_add,pow_add]
  by_cases hi : Squarefree I <;> by_cases hj : Squarefree J <;> simp [hi,hj]

theorem idealMu_prime_pow (hp : Prime P) (k : ℕ) : idealMu (P^(k+2)) = 0 := by
  have h : ¬ Squarefree (P^(k+2)) := by
    intro hs
    exact hp.not_isUnit (hs P (by rw [← sq]; exact pow_dvd_pow _ (by omega)))
  rw [idealMu,ite_eq_right (pow_ne_zero _ hp.ne_zero),ite_eq_right h]

theorem sum_idealDivisors_idealMu (hI : I ≠ 0) :
    (∑ D ∈ idealDivisors I, idealMu D) = if I = 1 then 1 else 0 := by
  revert hI
  induction I using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => exact fun h => False.elim (h rfl)
  | h1 hu =>
    rw [hu.eq_one,idealDivisors_one,sum_singleton,idealMu_one,ite_eq_left rfl]
    exact fun _ => rfl
  | @hpr P k hp =>
    intro _
    cases k with
    | zero => rw [pow_zero,idealDivisors_one,sum_singleton,idealMu_one,ite_eq_left rfl]
    | succ k =>
      have hne : P^(k+1) ≠ 1 := fun he => hp.not_dvd_one
        (he ▸ dvd_pow_self P (Nat.succ_ne_zero k))
      rw [ite_eq_right hne,sum_idealDivisors_prime_pow hp, sum_range_succ',sum_range_succ']
      simp only [idealMu_prime_pow hp, sum_const_zero,pow_zero,idealMu_one]
      norm_num [idealMu_prime hp]
  | @hcp A B h ha hb =>
    intro hn
    obtain ⟨hA,hB⟩ := mul_ne_zero_iff.mp hn
    rw [sum_idealDivisors_mul hA hB h]
    calc
      _ = (∑ D ∈ idealDivisors A, idealMu D) * ∑ E ∈ idealDivisors B, idealMu E := by
        rw [sum_mul_sum]
        refine sum_congr rfl fun D hD => sum_congr rfl fun E hE => ?_
        rw [mem_idealDivisors hA] at hD
        rw [mem_idealDivisors hB] at hE
        exact idealMu_mul (ne_zero_of_dvd_ne_zero hA hD) (ne_zero_of_dvd_ne_zero hB hE)
          ((h.of_dvd_left hD).of_dvd_right hE)
      _ = _ := by
        rw [ha hA,hb hB]
        have he : A * B = 1 ↔ A = 1 ∧ B = 1 := by
          exact ⟨fun e => ⟨(IsUnit.of_mul_eq_one _ e).eq_one,
            (IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans e)).eq_one⟩,
            fun ⟨e,f⟩ => by rw [e,f,one_mul]⟩
        simp only [he]
        by_cases e : A = 1 <;> by_cases f : B = 1 <;> simp [-Ideal.one_eq_top, e,f]

theorem sum_idealDivisors_vm (hI : I ≠ 0) :
    (∑ D ∈ idealDivisors I, vm D) = Real.log (Ideal.absNorm I : ℝ) := by
  revert hI
  induction I using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => exact fun h => False.elim (h rfl)
  | h1 hu =>
    intro _
    rw [hu.eq_one,idealDivisors_one,sum_singleton,vm_one,map_one,Nat.cast_one,Real.log_one]
  | @hpr P k hp =>
    intro _
    rw [sum_idealDivisors_prime_pow hp, sum_range_succ', pow_zero, vm_one, add_zero,
      map_pow, Nat.cast_pow, Real.log_pow]
    simp_rw [vm_prime_pow hp (Nat.succ_pos _)]
    rw [sum_const,card_range,nsmul_eq_mul]
  | @hcp A B h ha hb =>
    intro hn
    obtain ⟨hA,hB⟩ := mul_ne_zero_iff.mp hn
    have hsub : idealDivisors A ∪ idealDivisors B ⊆ idealDivisors (A*B) := by
      intro D hd
      rw [mem_idealDivisors hn]
      rw [mem_union,mem_idealDivisors hA,mem_idealDivisors hB] at hd
      exact hd.elim (fun ha => ha.trans (dvd_mul_right _ _)) (fun hb => hb.trans (dvd_mul_left _ _))
    have hsum := sum_subset (f:=vm) hsub (by
      intro D hd hnD
      rw [mem_idealDivisors hn] at hd
      rw [mem_union,mem_idealDivisors hA,mem_idealDivisors hB] at hnD
      by_cases hpp : IsPrimePow D
      · obtain ⟨P,k,hp,hk,rfl⟩ := hpp
        by_cases hdA : P ∣ A
        · exact False.elim (hnD (.inl (hp.pow_dvd_of_dvd_mul_right k
            (fun hB => hp.not_isUnit (h hdA hB)) hd)))
        · exact False.elim (hnD (.inr (hp.pow_dvd_of_dvd_mul_left k hdA hd)))
      · rw [vm, dite_eq_right hpp])
    have hi : ∑ D ∈ idealDivisors A ∩ idealDivisors B, vm D = 0 := by
      refine sum_eq_zero fun D hD => ?_
      rw [mem_inter,mem_idealDivisors hA,mem_idealDivisors hB] at hD
      rw [(h hD.1 hD.2).eq_one,vm_one]
    have hboth := sum_union_inter (s₁:=idealDivisors A) (s₂:=idealDivisors B) (f:=vm)
    rw [hi, add_zero, ha hA,hb hB] at hboth
    rw [← hsum,hboth,map_mul,Nat.cast_mul,
      Real.log_mul (by exact_mod_cast (absNorm_pos hA).ne') (by exact_mod_cast (absNorm_pos hB).ne')]

end CMGold
end
