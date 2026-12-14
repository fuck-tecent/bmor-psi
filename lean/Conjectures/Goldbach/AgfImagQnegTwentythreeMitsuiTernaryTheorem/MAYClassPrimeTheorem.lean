import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYIdealDesmooth
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYIdealLandau
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMHeckeAnalytic
import Mathlib
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYPeriodicLattice

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

namespace MaynardClassPower

open NumberField Filter Finset CMGold MaynardClassOrbit MaynardIdealGrid MaynardIdealDesmooth
open scoped Topology Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K]

def classDensity (K : Type) [Field K] [NumberField K] : ℝ :=
  dedekindZeta_residue K / (classNumber K:ℝ)

theorem classDensity_pos (K : Type) [Field K] [NumberField K] : 0 < classDensity K :=
  div_pos (dedekindZeta_residue_pos K) (Nat.cast_pos.mpr (classNumber_pos K))

theorem class_card (J : (Ideal (𝓞 K))⁰) (N : ℕ) :
    (classBall J N).card = Nat.card {I : (Ideal (𝓞 K))⁰ //
      I.val.absNorm ≤ N ∧ ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹} := by
  rw [← Nat.card_eq_finsetCard]
  symm
  apply Nat.card_congr
  refine ⟨fun I => ⟨I.val.val, mem_classBall.mpr I.property⟩,
    fun I => ⟨⟨I.val, mem_nonZeroDivisors_of_ne_zero (mem_idealBall.mp
      (mem_filter.mp I.property).1).1⟩, mem_classBall.mp I.property⟩, ?_, ?_⟩
  · intro I; rfl
  · intro I; rfl

theorem class_limit (J : (Ideal (𝓞 K))⁰) :
    Tendsto (fun n : ℕ => ((classBall J n).card:ℝ) / n) atTop (𝓝 (classDensity K)) := by
  have h := (NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop K
    (ClassGroup.mk0 J)⁻¹).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hN := Nat.cast_pos (α := ℝ) |>.mpr (classNumber_pos K)
  unfold classDensity
  rw [dedekindZeta_residue_def, mul_div_right_comm, mul_div_cancel_right₀ _ hN.ne']
  simpa only [Function.comp_def, Nat.cast_le, class_card] using h

private theorem class_mono (J : (Ideal (𝓞 K))⁰) :
    Monotone (fun n : ℕ => ((classBall J n).card:ℝ)) := by
  intro n m h
  apply Nat.cast_le.mpr
  exact card_le_card (filter_subset_filter _ (idealBall_mono h))

theorem class_mass (J : (Ideal (𝓞 K))⁰) {N : ℕ} (hN : 1 ≤ N) :
    (N:ℂ) * classSum J N = ∑ j ∈ range N, ((classBall J j).card:ℂ) := by
  have hn : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hf (j : ℕ) (hj : j ∈ range N) : ((classBall J j).card : ℂ) =
      ∑ I ∈ classBall J N, if I.absNorm ≤ j then (1:ℂ) else 0 := by
    have he : (classBall J N).filter (fun I => I.absNorm ≤ j) = classBall J j := by
      ext I
      simp only [classBall,mem_filter,mem_idealBall]
      exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩,
        fun h => ⟨⟨⟨h.1.1,h.1.2.trans (mem_range.mp hj).le⟩,h.2⟩, h.1.2⟩⟩
    rw [sum_boole,he]
  rw [sum_congr rfl hf, sum_comm, classSum_eq J hN, Finset.mul_sum]
  apply sum_congr rfl
  intro I hI
  have hle := (mem_idealBall.mp (mem_filter.mp hI).1).2
  have hset : (range N).filter (fun j => I.absNorm ≤ j) = Ico I.absNorm N := by
    ext; simp [and_comm]
  rw [sum_boole,hset,Nat.card_Ico, Nat.cast_sub hle,tri_of_le hle]
  push_cast
  rw [mul_sub, mul_one, mul_div_cancel₀ _ hn]

private theorem triangular_limit {u : ℕ → ℝ} {r : ℝ} (hz : u 0 = 0)
    (ht : Tendsto (fun n : ℕ => u n / n) atTop (𝓝 r)) :
    Tendsto (fun n : ℕ => (∑ j ∈ range n, u j) / (n:ℝ)^2) atTop (𝓝 (r/2)) := by
  have he := ((ht.sub_const r).norm).cesaro
  rw [sub_self,norm_zero] at he
  have hd : Tendsto (fun n : ℕ => (∑ j ∈ range n, (u j - j*r)) / (n:ℝ)^2) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ he
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [norm_div, norm_pow, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hu (j : ℕ) (hj : j ∈ range n) :
        ‖u j - j*r‖ ≤ (n:ℝ) * ‖u j / j - r‖ := by
      by_cases h : j = 0
      · rw [h,hz,Nat.cast_zero,zero_mul,sub_zero,norm_zero]
        positivity
      have h1 : u j - j*r = (j:ℝ)*(u j / j - r) := by
        rw [mul_sub,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h)]
      rw [h1,norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hj).le) (norm_nonneg _)
    refine (div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (sum_le_sum hu)) (sq_nonneg _)).trans_eq ?_
    rw [← mul_sum]
    field_simp
  have hi := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hm : Tendsto (fun n : ℕ => (1 - (n:ℝ)⁻¹) * (r/2)) atTop (𝓝 (r/2)) := by
    simpa only [Function.comp_def, sub_zero, one_mul] using (hi.const_sub 1).mul_const (r/2)
  have h := hd.add hm
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hj : (∑ j ∈ range n, (j:ℝ)) * 2 = (n:ℝ) * (n-1:ℝ) := by
    simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hn,Nat.cast_one] using
      congrArg (Nat.cast (R:=ℝ)) (sum_range_id_mul_two n)
  rw [sum_sub_distrib, ← sum_mul, (eq_div_iff (by norm_num : (2:ℝ)≠0)).mpr hj]
  field_simp
  ring

theorem class_smoothed_limit (J : (Ideal (𝓞 K))⁰) :
    Tendsto (fun N : ℕ => classSum J N / (N:ℂ)) atTop (𝓝 ((classDensity K:ℂ)/2)) := by
  have hz : classBall J 0 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro I hi
    obtain ⟨hne,h0⟩ := mem_idealBall.mp (mem_filter.mp hi).1
    exact (absNorm_pos hne).not_ge h0
  have h := (triangular_limit (show ((classBall J 0).card:ℝ) = 0 by simp [hz]) (class_limit J)).ofReal
  rw [Complex.ofReal_div, Complex.ofReal_ofNat] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast]
  simp only [Complex.ofReal_natCast, ← class_mass J hN]
  field_simp

theorem class_smoothed_error (J : (Ideal (𝓞 K))⁰) {δ D : ℝ}
    (hd : ∀ N m : ℕ, 1 ≤ N → 1 ≤ m →
      ‖classSum J (m ^ deg K * N) - (m : ℂ)^deg K * classSum J N‖ ≤
        (m : ℝ)^deg K * D * (N:ℝ)^(1-δ)) (N : ℕ) (hN : 1 ≤ N) :
    ‖classSum J N - (N:ℂ) * ((classDensity K:ℂ)/2)‖ ≤ D*(N:ℝ)^(1-δ) := by
  have ht : Tendsto (fun m : ℕ => m^deg K*N) atTop atTop := by
    apply tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right (m^deg K) hN)
    exact tendsto_pow_atTop (deg_pos K).ne'
  have hl := (((class_smoothed_limit J).comp ht).const_mul (N:ℂ)).sub_const (classSum J N)
  rw [norm_sub_rev]
  apply le_of_tendsto hl.norm
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hN' : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hm' : (m:ℂ)^deg K ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hm.ne')
  have hmul : (N:ℂ) * (classSum J (m^deg K*N) / ((m^deg K*N:ℕ):ℂ)) - classSum J N =
      (classSum J (m^deg K*N) - (m:ℂ)^deg K * classSum J N) / (m:ℂ)^deg K := by
    rw [Nat.cast_mul,Nat.cast_pow]
    field_simp
  simp only [Function.comp_apply, hmul, norm_div, norm_pow, Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity)).mpr
  exact (hd N m hN hm).trans_eq (by ring)

theorem class_error_of_grid {δ C : ℝ} {k : ℕ} (hg : GridBound K δ C k)
    (hδ : 0 < δ) (hδ₂ : δ ≤ 1/2) (J : (Ideal (𝓞 K))⁰) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ N : ℕ, 1 ≤ N →
      |((classBall J N).card:ℝ) - (N:ℝ)*classDensity K| ≤ B * (N:ℝ)^(1-δ/2) := by
  obtain ⟨D,hD,hd⟩ := class_dilation hg J
  have hr := (classDensity_pos K).le
  refine ⟨2*(4*D) + classDensity K, by linarith, fun N hN => ?_⟩
  apply sharp_bound_of_triangular (class_mono J) hr hδ hδ₂ hD _ N hN
  intro m
  rcases eq_or_ne m 0 with h | h
  · subst m
    simp only [range_zero, sum_empty, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow,zero_mul,zero_div,sub_zero,abs_zero]
    exact mul_nonneg (by linarith) (Real.rpow_nonneg le_rfl _)
  have hm : 0 < m := Nat.pos_of_ne_zero h
  have he : ((∑ j ∈ range m, ((classBall J j).card:ℝ)) - (m:ℝ)^2*classDensity K/2 : ℝ) =
      ((m:ℂ) * (classSum J m - (m:ℂ) * ((classDensity K:ℂ)/2))).re := by
    rw [mul_sub, class_mass J hm]
    simp [Complex.mul_re, Complex.re_sum, Complex.div_ofNat_re]
    ring
  rw [he]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (class_smoothed_error J hd m hm) (Nat.cast_nonneg _)).trans_eq ?_
  rw [show 2 - δ = 1 + (1 - δ) by ring, Real.rpow_add (Nat.cast_pos.mpr hm), Real.rpow_one]
  ring

theorem class_error (K : Type) [Field K] [NumberField K] :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ C : ClassGroup (𝓞 K), ∀ N : ℕ, 1 ≤ N →
      |((classBall (representative K C) N).card:ℝ) - (N:ℝ)*classDensity K| ≤
        B * (N:ℝ)^(1 - 1/(4*(Module.finrank ℚ K:ℝ))) := by
  obtain ⟨_,_,_,_,hg⟩ := MaynardMixedGrid.grid_bound_explicit K
  let δ : ℝ := 1 / ((2 * deg K : ℕ) : ℝ)
  have hn := deg_pos K
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ₂ : δ ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast (show 2 ≤ 2 * deg K by omega))
  have he : 1/(4*(Module.finrank ℚ K:ℝ)) = δ/2 := by
    rw [← deg_eq K]
    unfold δ
    push_cast
    field_simp
    ring
  choose B hB hb using fun C => class_error_of_grid hg hδ hδ₂ (representative K C)
  refine ⟨max 1 (∑ C, B C), le_max_left _ _, fun C N hN => ?_⟩
  have hbound : B C ≤ ∑ i, B i :=
    single_le_sum (f:=B) (fun i _ => zero_le_one.trans (hB i)) (mem_univ C)
  rw [he]
  exact (hb C N hN).trans
    (mul_le_mul_of_nonneg_right (hbound.trans (le_max_right ..)) (by positivity))

theorem class_count_uniform (K : Type) [Field K] [NumberField K] :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ J : (Ideal (𝓞 K))⁰, ∀ N : ℕ, 1 ≤ N →
      |((classBall J N).card:ℝ) - (N:ℝ)*classDensity K| ≤
        B * (N:ℝ)^(1 - 1/(4*(Module.finrank ℚ K:ℝ))) := by
  obtain ⟨B,hB,h⟩ := class_error K
  refine ⟨B,hB,fun J N hN => ?_⟩
  simpa only [classBall, mk_representative] using h (ClassGroup.mk0 J) N hN

end
end MaynardClassPower

namespace MaynardClassChar

open NumberField Filter Finset CMGold MaynardClassOrbit MaynardClassPower MaynardHeckeBoundary
open scoped Topology Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K]

abbrev Character (K : Type) [Field K] [NumberField K] := ClassGroup (𝓞 K) →* ℂ

def idealTwist (χ : Character K) : Ideal (𝓞 K) →*₀ ℂ where
  toFun I := if I = 0 then 0 else χ (idealClass I)
  map_zero' := ite_eq_left rfl
  map_one' := by
    rw [ite_eq_right one_ne_zero,idealClass_eq one_ne_zero]
    change χ (ClassGroup.mk0 1) = 1
    rw [map_one, map_one]
  map_mul' I J := by
    by_cases hi : I = 0
    · simp [hi]
    by_cases hj : J = 0
    · simp [hj]
    rw [ite_eq_right (mul_ne_zero hi hj), ite_eq_right hi, ite_eq_right hj, idealClass_eq hi, idealClass_eq hj,
      idealClass_eq (mul_ne_zero hi hj)]
    let i : (Ideal (𝓞 K))⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero hi⟩
    let j : (Ideal (𝓞 K))⁰ := ⟨J,mem_nonZeroDivisors_of_ne_zero hj⟩
    change χ (ClassGroup.mk0 (i*j)) = χ (ClassGroup.mk0 i) * χ (ClassGroup.mk0 j)
    rw [map_mul,map_mul]

theorem idealTwist_apply (χ : Character K) {J : Ideal (𝓞 K)} (hJ : J ≠ 0) :
    idealTwist χ J = χ (idealClass J) := ite_eq_right hJ

theorem norm_class_char (χ : Character K) (C : ClassGroup (𝓞 K)) : ‖χ C‖ = 1 :=
  (χ.isOfFinOrder (isOfFinOrder_of_finite C)).norm_eq_one

theorem norm_idealTwist (χ : Character K) (J : Ideal (𝓞 K)) : ‖idealTwist χ J‖ ≤ 1 := by
  by_cases hz : J = 0
  · rw [hz,map_zero,norm_zero]; exact zero_le_one
  rw [idealTwist_apply χ hz, norm_class_char]

theorem idealTwist_mul (χ η : Character K) : idealTwist (χ*η) = idealTwist χ * idealTwist η := by
  ext J
  change idealTwist (χ*η) J = idealTwist χ J * idealTwist η J
  by_cases h : J = 0
  · rw [h,map_zero,map_zero,map_zero,mul_zero]
  rw [idealTwist_apply _ h, idealTwist_apply _ h, idealTwist_apply _ h, MonoidHom.mul_apply]

theorem idealTwist_real {χ : Character K} (hχ : χ^2 = 1) : RealTwist (idealTwist χ) := by
  intro J hJ
  have hn : J ≠ 0 := fun he => hJ (he ▸ map_zero _)
  rw [idealTwist_apply χ hn, ← MonoidHom.pow_apply, hχ, MonoidHom.one_apply]

theorem sum_char_zero {χ : Character K} (hχ : χ ≠ 1) : ∑ C, χ C = 0 := by
  obtain ⟨a,ha⟩ : ∃ a, χ a ≠ 1 := by
    by_contra! h
    exact hχ (MonoidHom.ext h)
  apply eq_zero_of_mul_eq_self_left ha
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ (fun i => (map_mul χ a i).symm)

theorem class_sum_eq (χ : Character K) (N : ℕ) :
    ∑ J ∈ idealBall K N, idealTwist χ J =
      ∑ C : ClassGroup (𝓞 K), ((classBall (representative K C⁻¹) N).card:ℂ) * χ C := by
  rw [← sum_fiberwise (idealBall K N) idealClass]
  apply sum_congr rfl
  intro C _
  rw [classBall, mk_representative, inv_inv, ← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro J hJ
  obtain ⟨hj,hc⟩ := mem_filter.mp hJ
  rw [idealTwist_apply _ (mem_idealBall.mp hj).1,hc]

def saving (K : Type) [Field K] [NumberField K] : ℝ :=
  1/(4*(Module.finrank ℚ K:ℝ))

theorem saving_bounds (K : Type) [Field K] [NumberField K] : 0 < saving K ∧ saving K ≤ 1/2 := by
  have hn : (1:ℝ) ≤ Module.finrank ℚ K := by
    exact_mod_cast (show 1 ≤ Module.finrank ℚ K from Module.finrank_pos)
  unfold saving
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem class_dir_bound (K : Type) [Field K] [NumberField K] :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ χ : Character K, χ ≠ 1 → DirBound (idealTwist χ) (saving K) D := by
  obtain ⟨B,hB,h⟩ := class_error K
  have hn : (1:ℝ) ≤ classNumber K := by exact_mod_cast (classNumber_pos K)
  refine ⟨(classNumber K:ℝ) * B, one_le_mul_of_one_le_of_one_le hn hB, ?_⟩
  intro χ hχ N hN
  let a := (N:ℝ)*classDensity K
  have hmain : ∑ C, (a:ℂ)*χ C = 0 := by rw [← mul_sum,sum_char_zero hχ,mul_zero]
  rw [class_sum_eq,← sub_zero (∑ C, _),← hmain,← sum_sub_distrib]
  calc
    _ ≤ ∑ C : ClassGroup (𝓞 K), B*(N:ℝ)^(1-saving K) := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro C _
      rw [← sub_mul,norm_mul,norm_class_char,mul_one,← Complex.ofReal_natCast,
        ← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs]
      exact h C⁻¹ N hN
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]; rfl

theorem nonquadratic_average {χ : Character K} (hχ : χ^2 ≠ 1) :
    Tendsto (fun x : ℝ => (∑ J ∈ idealBall K ⌊x⌋₊, (vm J:ℂ)*idealTwist χ J) / (x:ℂ))
      atTop (𝓝 0) := by
  obtain ⟨D,hD,hb⟩ := class_dir_bound K
  obtain ⟨hδ,hu⟩ := saving_bounds K
  have hn : χ ≠ 1 := fun h => hχ (by rw [h,one_pow])
  refine twisted_average (norm_idealTwist χ) (norm_idealTwist (χ^2)) ?_ hδ hu hD
    (hb χ hn) hδ hu hD (hb _ hχ)
  intro J _
  rw [sq, idealTwist_mul, sq]
  rfl

def Exceptional (χ : Character K) : Prop :=
  χ ≠ 1 ∧ χ ^ 2 = 1 ∧ qLFunction (idealTwist χ) 1 = 0

theorem exceptional_unique {χ η : Character K} (hχ : Exceptional χ) (hη : Exceptional η) :
    χ = η := by
  obtain ⟨D,hD,hb⟩ := class_dir_bound K
  obtain ⟨hδ,hu⟩ := saving_bounds K
  by_contra hne
  have hprod : χ*η ≠ 1 := by
    intro h
    have he : χ = η := by
      calc
        _ = χ*η*η := by rw [mul_assoc, ← sq, hη.2.1, mul_one]
        _ = _ := by rw [h,one_mul]
    exact hne he
  have hd := hb _ hprod
  rw [idealTwist_mul] at hd
  have hr := quadratic_pair_nonzero (idealTwist_real hχ.2.1) (idealTwist_real hη.2.1)
    hδ hu hD (hb _ hχ.1) hδ hu hD (hb _ hη.1) hδ hu hD hd
  exact hr.elim (fun h => h hχ.2.2) (fun h => h hη.2.2)

def mainValue (χ : Character K) : ℂ := if χ=1 then 1 else if Exceptional χ then -1 else 0

theorem class_weighted_average (χ : Character K) :
    Tendsto (fun x : ℝ => (∑ J ∈ idealBall K ⌊x⌋₊, (vm J:ℂ)*idealTwist χ J) / (x:ℂ))
      atTop (𝓝 (mainValue χ)) := by
  by_cases h : χ = 1
  · rw [mainValue,ite_eq_left h]
    have hp := (MaynardIdealAnalytic.prime_ideal_theorem K).ofReal
    rw [Complex.ofReal_one] at hp
    apply hp.congr
    intro x
    rw [Complex.ofReal_div,Complex.ofReal_sum]
    congr 1
    exact sum_congr rfl fun J hJ => by rw [idealTwist_apply _ (mem_idealBall.mp hJ).1,h,
      MonoidHom.one_apply,mul_one]
  by_cases hq : χ^2 = 1
  · obtain ⟨D,hD,hb⟩ := class_dir_bound K
    obtain ⟨hδ,hu⟩ := saving_bounds K
    simpa only [mainValue, Exceptional, ne_eq, h, hq, not_false_eq_true, true_and, ↓reduceIte] using
      quadratic_average (idealTwist_real hq) hδ hu hD (hb χ h)
  have hne : ¬Exceptional χ := fun he => hq he.2.1
  rw [mainValue,ite_eq_right h,ite_eq_right hne]
  exact nonquadratic_average hq

theorem class_prime_average (χ : Character K) :
    Tendsto (fun x : ℝ =>
      (∑ J ∈ idealBall K ⌊x⌋₊ with J.absNorm.Prime, χ (idealClass J)) * (Real.log x:ℂ) / (x:ℂ))
        atTop (𝓝 (mainValue χ)) := by
  have hp (J : Ideal (𝓞 K)) (hJ : J.absNorm.Prime) : Prime J :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (Ideal.irreducible_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr hJ))
  have h := weighted_prime_average (norm_idealTwist χ) (fun J => J.absNorm.Prime) (fun _ h => h)
    hp (class_weighted_average χ)
  apply (unweighted_of_weighted (norm_idealTwist χ) h).congr
  intro x
  have he : ∀ J ∈ (idealBall K ⌊x⌋₊).filter (fun J => J.absNorm.Prime),
      idealTwist χ J = χ (idealClass J) := fun J hJ => idealTwist_apply χ (hp J (mem_filter.mp hJ).2).ne_zero
  rw [sum_congr rfl he]

end
end MaynardClassChar

namespace MaynardClassChar

open NumberField Filter Finset CMGold MaynardClassOrbit
open scoped Topology Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K]

def dual (K : Type) [Field K] [NumberField K] : ClassGroup (𝓞 K) ≃* Character K :=
  (MonoidHom.toHomUnitsMulEquiv.trans
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (ClassGroup (𝓞 K)) ℂ).some).symm

theorem sum_dual (C : ClassGroup (𝓞 K)) :
    ∑ D, dual K D C = if C = 1 then (classNumber K:ℂ) else 0 := by
  by_cases h : C = 1
  · simp only [h,map_one,sum_const,card_univ,nsmul_one]
    rfl
  rw [ite_eq_right h]
  obtain ⟨χ,hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ ℂ h
  let D := (dual K).symm ((Units.coeHom ℂ).comp χ)
  have hd : dual K D C ≠ 1 := by
    dsimp only [D]
    rw [MulEquiv.apply_symm_apply]
    exact fun he => hχ (Units.ext he)
  apply eq_zero_of_mul_eq_self_left hd
  rw [mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft D)
  intro E
  rw [Equiv.coe_mulLeft, map_mul,MonoidHom.mul_apply]

def degreeOneClass (C : ClassGroup (𝓞 K)) (X : ℕ) : Finset (Ideal (𝓞 K)) :=
  ((idealBall K X).filter (fun J => J.absNorm.Prime)).filter (fun J => idealClass J = C)

theorem class_fourier_sum (C : ClassGroup (𝓞 K)) (X : ℕ) :
    (∑ D, dual K D C⁻¹ * ∑ J ∈ idealBall K X with J.absNorm.Prime, dual K D (idealClass J)) =
      (classNumber K:ℂ) * (degreeOneClass C X).card := by
  simp only [mul_sum,← map_mul]
  rw [sum_comm]
  simp_rw [sum_dual]
  rw [degreeOneClass, ← sum_boole, Finset.mul_sum]
  apply sum_congr rfl
  intro J _
  rw [inv_mul_eq_one]
  by_cases hj : idealClass J = C
  · simp [hj]
  simp [hj,Ne.symm hj]

def classMain (C : ClassGroup (𝓞 K)) : ℂ :=
  (∑ D, dual K D C⁻¹ * mainValue (dual K D)) / (classNumber K:ℂ)

theorem prime_class_limit_complex (C : ClassGroup (𝓞 K)) :
    Tendsto (fun x : ℝ => ((degreeOneClass C ⌊x⌋₊).card:ℂ) * (Real.log x:ℂ) / (x:ℂ))
      atTop (𝓝 (classMain C)) := by
  have h := (tendsto_finsetSum univ (fun D _ =>
    (class_prime_average (dual K D)).const_mul (dual K D C⁻¹))).div_const (classNumber K:ℂ)
  apply h.congr
  intro x
  have hn : (classNumber K:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (classNumber_ne_zero K)
  simp_rw [← mul_div_assoc, ← mul_assoc, ← sum_div, ← sum_mul, class_fourier_sum]
  rw [mul_assoc, mul_div_assoc, mul_div_cancel_left₀ _ hn]

theorem prime_class_limit (C : ClassGroup (𝓞 K)) :
    Tendsto (fun x : ℝ => ((degreeOneClass C ⌊x⌋₊).card:ℝ) * Real.log x / x)
      atTop (𝓝 (classMain C).re) := by
  have h := Complex.continuous_re.continuousAt.tendsto.comp (prime_class_limit_complex C)
  simpa only [Function.comp_def,Complex.div_ofReal_re,Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,Complex.ofReal_re,zero_mul,sub_zero] using h

theorem main_without_exception (C : ClassGroup (𝓞 K)) (h : ∀ χ : Character K, ¬ Exceptional χ) :
    classMain C = 1 / (classNumber K:ℂ) := by
  unfold classMain
  congr 1
  rw [Fintype.sum_eq_single 1]
  · simp [mainValue]
  intro D hD
  rw [mainValue, ite_eq_right ((map_ne_one_iff (dual K) (dual K).injective).mpr hD),
    ite_eq_right (h _), mul_zero]

theorem main_with_exception (C : ClassGroup (𝓞 K)) {χ : Character K} (hχ : Exceptional χ) :
    classMain C = (1 - χ C⁻¹) / (classNumber K:ℂ) := by
  have hsum (D : ClassGroup (𝓞 K)) : dual K D C⁻¹ * mainValue (dual K D) =
      (if D=1 then (1:ℂ) else 0) - (if D=(dual K).symm χ then χ C⁻¹ else 0) := by
    have hi : D = (dual K).symm χ ↔ dual K D = χ := by
      rw [← (dual K).injective.eq_iff, MulEquiv.apply_symm_apply]
    simp only [hi]
    by_cases hD : D = 1
    · simp [hD,mainValue,Ne.symm hχ.1]
    have hd : dual K D ≠ 1 := (map_ne_one_iff (dual K) (dual K).injective).mpr hD
    by_cases he : dual K D = χ
    · rw [ite_eq_right hD,ite_eq_left he,mainValue,ite_eq_right hd,he,ite_eq_left hχ]
      ring
    have hx : ¬ Exceptional (dual K D) := fun hh => he (exceptional_unique hh hχ)
    rw [mainValue,ite_eq_right hd,ite_eq_right hx,ite_eq_right hD,ite_eq_right he,mul_zero,sub_zero]
  rw [classMain, sum_congr rfl (fun D _ => hsum D),sum_sub_distrib]
  simp

theorem class_prime_count_no_exception (C : ClassGroup (𝓞 K)) (h : ∀ χ : Character K, ¬ Exceptional χ) :
    Tendsto (fun x : ℝ => ((degreeOneClass C ⌊x⌋₊).card:ℝ) * Real.log x / x)
      atTop (𝓝 ((classNumber K:ℝ)⁻¹)) := by
  have hh := prime_class_limit C
  rw [main_without_exception C h] at hh
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_re,Complex.one_re,one_div] at hh
  exact hh

theorem no_exception_odd (ho : Odd (classNumber K)) (χ : Character K) : ¬ Exceptional χ := by
  rintro ⟨hne,hsq,_⟩
  apply hne
  ext C
  have hc : χ C ^ classNumber K = 1 := by rw [← map_pow, show C ^ classNumber K = 1 from pow_card_eq_one, map_one]
  have htwo : χ C ^ 2 = 1 := by rw [← MonoidHom.pow_apply,hsq,MonoidHom.one_apply]
  obtain ⟨m,hm⟩ := ho
  rw [hm,pow_succ,pow_mul,htwo,one_pow,one_mul] at hc
  exact hc

theorem class_prime_count_odd (C : ClassGroup (𝓞 K)) (ho : Odd (classNumber K)) :
    Tendsto (fun x : ℝ => ((degreeOneClass C ⌊x⌋₊).card:ℝ) * Real.log x / x)
      atTop (𝓝 ((classNumber K:ℝ)⁻¹)) :=
  class_prime_count_no_exception C (no_exception_odd ho)

end
end MaynardClassChar

open NumberField CMGold MaynardClassOrbit
open scoped Classical nonZeroDivisors

noncomputable section
namespace MaynardOrbitSeries

variable {K : Type} [Field K] [NumberField K]

def classSeries (J : (Ideal (𝓞 K))⁰) (s : ℂ) : ℂ :=
  ∑' I : Ideal (𝓞 K), if I ≠ 0 ∧ idealClass I = (ClassGroup.mk0 J)⁻¹
    then (I.absNorm:ℂ)^(-s) else 0

theorem classSeries_congr {J J' : (Ideal (𝓞 K))⁰}
    (h : ClassGroup.mk0 J = ClassGroup.mk0 J') (s : ℂ) :
    classSeries J s = classSeries J' s := by
  simp only [classSeries,h]

private theorem shape_fiber (J : (Ideal (𝓞 K))⁰) (I : Ideal (𝓞 K))
    (hI : I ≠ 0 ∧ idealClass I = (ClassGroup.mk0 J)⁻¹) :
    (∑' x : {x : ↥J.val // quotientIdeal J x = I}, (shape (emb x.val.val):ℂ)) = 1 := by
  let N := I.absNorm+1
  have hi : I ∈ classBall J N :=
    Finset.mem_filter.mpr ⟨mem_idealBall.mpr ⟨hI.1,Nat.le_succ _⟩,hI.2⟩
  have hpos : 0 < tri N I.absNorm := by
    rw [tri_of_le (Nat.le_succ I.absNorm)]
    apply sub_pos.mpr
    exact (div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_self _)
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne')
  rw [mul_one,← tsum_mul_left]
  refine Eq.trans ?_ (class_fiber J hi)
  apply tsum_congr
  intro x
  rw [classWeight_eq,x.property]

private theorem quotient_class (J : (Ideal (𝓞 K))⁰) (x : ↥J.val) (hx : x.val ≠ 0) :
    quotientIdeal J x ≠ 0 ∧ idealClass (quotientIdeal J x) = (ClassGroup.mk0 J)⁻¹ := by
  have hi : quotientIdeal J x ≠ 0 := by
    intro h
    apply hx
    apply spanI_eq_zero.mp
    rw [← quotientIdeal_mul,h,zero_mul]
  refine ⟨hi,?_⟩
  rw [idealClass_eq hi]
  exact ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨x.val,hx,quotientIdeal_mul J x⟩

theorem lattice_fiber (J : (Ideal (𝓞 K))⁰) (s : ℂ) (g : Arch K → ℂ)
    (he : ∀ z : 𝓞 K, g (emb z) = (shape (emb z):ℂ) * (nrm z:ℂ)^(-s))
    (I : Ideal (𝓞 K)) :
    (∑' x : {x : ↥J.val // quotientIdeal J x = I}, g (emb x.val.val)) =
      (J.val.absNorm:ℂ)^(-s) *
        (if I ≠ 0 ∧ idealClass I = (ClassGroup.mk0 J)⁻¹ then (I.absNorm:ℂ)^(-s) else 0) := by
  split
  next hI =>
    have hw (x : {x : ↥J.val // quotientIdeal J x = I}) :
        g (emb x.val.val) = (shape (emb x.val.val):ℂ) *
          ((J.val.absNorm:ℂ)^(-s) * (I.absNorm:ℂ)^(-s)) := by
      rw [he,←absNorm_spanI,←quotientIdeal_mul,x.property,map_mul,Nat.cast_mul,
        Complex.natCast_mul_natCast_cpow,mul_comm ((I.absNorm:ℂ)^(-s))]
    simp_rw [hw]
    rw [tsum_mul_right,shape_fiber J I hI,one_mul]
  next hI =>
    rw [mul_zero]
    refine (tsum_congr (g:=fun _ => (0:ℂ)) fun x => ?_).trans tsum_zero
    have hx : x.val.val = 0 := by
      by_contra hn
      exact hI (x.property ▸ quotient_class J x.val hn)
    rw [he,hx,emb_zero,shape_zero,Complex.ofReal_zero,zero_mul]

theorem sum_ideal_lattice (J : (Ideal (𝓞 K))⁰) (s : ℂ) (g : Arch K → ℂ)
    (he : ∀ z : 𝓞 K, g (emb z) = (shape (emb z):ℂ) * (nrm z:ℂ)^(-s))
    (hsum : Summable (fun z : 𝓞 K => g (emb z))) :
    (∑' x : ↥J.val, g (emb x.val)) = (J.val.absNorm:ℂ)^(-s) * classSeries J s := by
  have hJ : Summable (fun x : ↥J.val => g (emb x.val)) := hsum.subtype (· ∈ J.val)
  rw [←(hJ.hasSum.tsum_fiberwise (quotientIdeal J)).tsum_eq,classSeries,←tsum_mul_left]
  exact tsum_congr (lattice_fiber J s g he)

theorem principal_series (K : Type) [Field K] [NumberField K] (s : ℂ) (g : Arch K → ℂ)
    (he : ∀ z : 𝓞 K, g (emb z) = (shape (emb z):ℂ) * (nrm z:ℂ)^(-s))
    (hsum : Summable (fun z : 𝓞 K => g (emb z))) :
    (∑' x : 𝓞 K, g (emb x)) = classSeries (1 : (Ideal (𝓞 K))⁰) s := by
  let J := (1 : (Ideal (𝓞 K))⁰)
  let e : ↥J.val ≃ 𝓞 K := Equiv.subtypeUnivEquiv (fun x => show x ∈ J.val by simp [J,Ideal.one_eq_top])
  have hJ : J.val.absNorm = 1 := by simp [J]
  rw [← e.tsum_eq]
  change (∑' x : ↥J.val, g (emb x.val)) = _
  rw [sum_ideal_lattice J s g he hsum,hJ,Nat.cast_one,Complex.one_cpow,one_mul]

end MaynardOrbitSeries
end

open NumberField CMGold MaynardClassOrbit MaynardClassChar Finset
open scoped Classical nonZeroDivisors

noncomputable section
namespace MaynardOrbitSeries

variable {K : Type} [Field K] [NumberField K]

private theorem layer_sum {R : Type*} [AddCommMonoid R] [TopologicalSpace R]
    (f : Ideal (𝓞 K) → R) (h₀ : f 0 = 0) (n : ℕ) :
    (∑' I : {I : Ideal (𝓞 K) // I.absNorm = n}, f I.val) =
      ∑ I ∈ idealLayer K n, f I := by
  by_cases hn : n = 0
  · subst n
    rw [idealLayer_zero,sum_empty]
    refine (tsum_congr (g:=fun _ => (0:R)) (fun I => ?_)).trans tsum_zero
    exact (congrArg f (show I.val = 0 from Ideal.absNorm_eq_zero_iff.mp I.property)).trans h₀
  have he : {I : Ideal (𝓞 K) | I.absNorm = n} = (idealLayer K n : Set (Ideal (𝓞 K))) := by
    ext I
    rw [Set.mem_ofPred_eq,mem_coe,mem_idealLayer]
    exact ⟨fun h => ⟨fun hz => hn (h.symm.trans (Ideal.absNorm_eq_zero_iff.mpr hz)),h⟩,And.right⟩
  change ∑' I : {I : Ideal (𝓞 K) | I.absNorm = n}, f I.val = _
  rw [he]
  exact Finset.tsum_subtype _ f

private def term (χ : Character K) (s : ℂ) (I : Ideal (𝓞 K)) : ℂ :=
  idealTwist χ I * (I.absNorm:ℂ)^(-s)

private theorem term_zero (χ : Character K) (s : ℂ) : term χ s 0 = 0 := by
  rw [term,map_zero,zero_mul]

private theorem layer_norm (χ : Character K) (s : ℂ) (n : ℕ) :
    (∑' I : {I : Ideal (𝓞 K) // I.absNorm = n}, ‖term χ s I.val‖) =
      ‖LSeries.term (fun n => (qRepCount K n : ℂ)) s n‖ := by
  rw [layer_sum (fun I => ‖term χ s I‖) (by rw [term_zero,norm_zero]) n]
  by_cases hn : n = 0
  · subst n
    rw [idealLayer_zero,sum_empty,LSeries.term_zero,norm_zero]
  rw [LSeries.term_of_ne_zero hn,div_eq_mul_inv,←Complex.cpow_neg,norm_mul,
    Complex.norm_natCast,qRepCount,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl (fun I hI => ?_)
  obtain ⟨hi,he⟩ := mem_idealLayer.mp hI
  rw [term,idealTwist_apply χ hi,norm_mul,norm_class_char,one_mul,he]

private theorem term_summable (χ : Character K) (s : ℂ) (hs : 1 < s.re) :
    Summable (term χ s) := by
  let F := fun n : ℕ => {I : Ideal (𝓞 K) | I.absNorm = n}
  have hu (I : Ideal (𝓞 K)) : ∃! n, I ∈ F n := ⟨I.absNorm,rfl,fun _ h => Eq.symm h⟩
  apply summable_norm_iff.mp
  apply (summable_partition (fun _ => norm_nonneg _) hu).mpr
  refine ⟨fun n => ?_,?_⟩
  · have hf : (F n).Finite := Ring.HasFiniteQuotients.finite_absNorm_eq n
    let : Fintype (F n) := hf.fintype
    exact (hasSum_fintype _).summable
  · exact (LSeriesSummable_qRepCount K hs).norm.congr (fun n => (layer_norm χ s n).symm)

private theorem series_eq (χ : Character K) (s : ℂ) (hs : 1 < s.re) :
    LSeries (qDirCoeff (idealTwist χ)) s = ∑' I : Ideal (𝓞 K), term χ s I := by
  rw [← ((term_summable χ s hs).hasSum.tsum_fiberwise Ideal.absNorm).tsum_eq]
  apply tsum_congr
  intro n
  change LSeries.term (qDirCoeff (idealTwist χ)) s n =
    ∑' I : {I : Ideal (𝓞 K) // I.absNorm = n}, term χ s I.val
  rw [layer_sum _ (term_zero χ s)]
  by_cases hn : n = 0
  · subst n
    rw [LSeries.term_zero,idealLayer_zero,sum_empty]
  rw [LSeries.term_of_ne_zero hn,div_eq_mul_inv,← Complex.cpow_neg,qDirCoeff,sum_mul]
  exact sum_congr rfl (fun I hI => by rw [term,(mem_idealLayer.mp hI).2])

private theorem series_fiber (χ : Character K) (s : ℂ) (C : ClassGroup (𝓞 K)) :
    (∑' I : {I : Ideal (𝓞 K) // idealClass I = C}, term χ s I.val) =
      χ C * classSeries (representative K C⁻¹) s := by
  let w := fun I : Ideal (𝓞 K) =>
    if I ≠ 0 ∧ idealClass I = C then (I.absNorm:ℂ)^(-s) else 0
  have hsub : Function.support w ⊆ {I | idealClass I = C} := by
    intro I hI
    by_contra h
    change idealClass I ≠ C at h
    exact hI (by simp [w,h])
  unfold classSeries
  simp only [mk_representative,inv_inv]
  change _ = χ C * (∑' I : Ideal (𝓞 K), w I)
  rw [←tsum_subtype_eq_of_support_subset hsub,←tsum_mul_left]
  apply tsum_congr
  intro I
  by_cases h : I.val = 0
  · rw [h,term_zero]
    simp [w]
  · rw [term,idealTwist_apply χ h,I.property]
    exact congrArg (χ C * ·) (ite_eq_left ⟨h,I.property⟩).symm

def twistedClassSeries (ξ : Ideal (𝓞 K) →*₀ ℂ) (C : ClassGroup (𝓞 K)) (s : ℂ) : ℂ :=
  ∑' I : {I : Ideal (𝓞 K) // idealClass I = C}, ξ I.val * (I.val.absNorm:ℂ)^(-s)

theorem class_decomposition (ξ : Ideal (𝓞 K) →*₀ ℂ) (hξ : ∀ I, ‖ξ I‖ ≤ 1)
    (s : ℂ) (hs : 1 < s.re) :
    LSeries (qDirCoeff ξ) s = ∑ C : ClassGroup (𝓞 K), twistedClassSeries ξ C s := by
  let f := fun I : Ideal (𝓞 K) => ξ I * (I.absNorm:ℂ)^(-s)
  have hf0 : f 0 = 0 := by unfold f; rw [map_zero,zero_mul]
  have hf : Summable f := by
    apply Summable.of_norm_bounded (term_summable (1 : Character K) s hs).norm
    intro I
    by_cases hz : I = 0
    · rw [hz,hf0,norm_zero]
      exact norm_nonneg _
    dsimp only [term,f]
    rw [idealTwist_apply _ hz,MonoidHom.one_apply,one_mul,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hξ I)
  have hseries : LSeries (qDirCoeff ξ) s = ∑' I, f I := by
    rw [← (hf.hasSum.tsum_fiberwise Ideal.absNorm).tsum_eq]
    apply tsum_congr
    intro n
    change LSeries.term (qDirCoeff ξ) s n =
      ∑' I : {I : Ideal (𝓞 K) // I.absNorm = n}, f I.val
    rw [layer_sum f hf0]
    by_cases hn : n = 0
    · subst n; rw [LSeries.term_zero,idealLayer_zero,sum_empty]
    rw [LSeries.term_of_ne_zero hn,div_eq_mul_inv,← Complex.cpow_neg,qDirCoeff,sum_mul]
    exact sum_congr rfl (fun I hI => by rw [show f I = ξ I * (I.absNorm:ℂ)^(-s) from rfl,
      (mem_idealLayer.mp hI).2])
  rw [hseries, ← (hf.hasSum.tsum_fiberwise idealClass).tsum_eq, tsum_fintype]
  rfl

theorem character_sum (χ : Character K) (s : ℂ) (hs : 1 < s.re) :
    LSeries (qDirCoeff (idealTwist χ)) s =
      ∑ C : ClassGroup (𝓞 K), χ C * classSeries (representative K C⁻¹) s := by
  rw [series_eq χ s hs,← ((term_summable χ s hs).hasSum.tsum_fiberwise idealClass).tsum_eq,
    tsum_fintype]
  exact sum_congr rfl (fun C _ => series_fiber χ s C)

theorem zeta_sum (K : Type) [Field K] [NumberField K] (s : ℂ) (hs : 1 < s.re) :
    dedekindZeta K s = ∑ C : ClassGroup (𝓞 K), classSeries (representative K C⁻¹) s := by
  have h : idealTwist (1 : Character K) = idealOne K := by
    ext I
    by_cases hI : I = 0
    · rw [hI,map_zero,map_zero]
    · rw [idealTwist_apply _ hI, idealOne_apply hI,MonoidHom.one_apply]
  simpa only [h,qDirCoeff_idealOne,LSeries_qRepCount_eq_dedekindZeta,
    MonoidHom.one_apply,one_mul] using character_sum (1 : Character K) s hs

end MaynardOrbitSeries
end

namespace MaynardScaleContinuation

open Complex Filter Topology

private theorem varying_power_ne_one {z : ℂ} (hz : z ≠ 0) :
    ∃ a : ℕ, 1 < a ∧ Complex.exp ((Real.log a:ℂ)*z) ≠ 1 := by
  by_contra! h
  let u (n : ℕ) := ((Real.log ((n:ℝ)+1) - Real.log n : ℝ):ℂ)*z
  have ht : Tendsto (fun n => (u n).im) atTop (𝓝 0) := by
    have h' := (Complex.continuous_im.tendsto _).comp
      (Real.tendsto_log_nat_add_one_sub_log.ofReal.mul_const z)
    simpa only [u,Function.comp_def,ofReal_zero,zero_mul,zero_im] using h'
  have hsmall : ∀ᶠ n in atTop, 1 < n ∧ -Real.pi < (u n).im ∧ (u n).im < Real.pi :=
    (eventually_gt_atTop 1).and ((ht.eventually (lt_mem_nhds (neg_neg_of_pos Real.pi_pos))).and
      (ht.eventually (gt_mem_nhds Real.pi_pos)))
  obtain ⟨n,hn,hl,hu⟩ := hsmall.exists
  have h₁ := h (n+1) (by omega)
  rw [Nat.cast_add, Nat.cast_one] at h₁
  have hexp : Complex.exp (u n) = 1 := by
    dsimp only [u]
    rw [ofReal_sub,sub_mul,Complex.exp_sub,h₁,h n hn,one_div,inv_one]
  have hu0 := Complex.log_exp hl hu.le
  rw [hexp,Complex.log_one] at hu0
  have hlog : Real.log (n:ℝ) < Real.log ((n:ℝ)+1) :=
    Real.log_lt_log (by positivity) (lt_add_one _)
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hlog.ne')) hz) hu0.symm

private noncomputable def dilation (d a : ℕ) (s : ℂ) : ℂ :=
  Complex.exp ((Real.log a:ℂ) * (d:ℂ) * (1-s)) - 1

private noncomputable def slopeFactor (d a : ℕ) : ℂ → ℂ := dslope (dilation d a) 1

private theorem dilation_eq (d : ℕ) {a : ℕ} (ha : 1 < a) (s : ℂ) :
    dilation d a s = ((a^d:ℕ):ℂ) * ((a^d:ℕ):ℂ)^(-s) - 1 := by
  have h0 : (a:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [dilation, Nat.cast_pow,Complex.cpow_neg,←div_eq_mul_inv]
  have he : (a:ℂ)^d / ((a:ℂ)^d)^s = (a:ℂ) ^ ((d:ℂ) * (1-s)) := by
    rw [Complex.natCast_cpow_natCast_mul, Complex.cpow_sub _ _ (pow_ne_zero _ h0), Complex.cpow_one]
  rw [he,Complex.cpow_def_of_ne_zero h0,Complex.ofReal_log (Nat.cast_nonneg a),
    Complex.ofReal_natCast, mul_assoc]

private theorem dilation_factored (d a : ℕ) (s : ℂ) :
    (s-1) * slopeFactor d a s = dilation d a s := by
  have hd := sub_smul_dslope (dilation d a) 1 s
  have h1 : dilation d a 1 = 0 := by simp [dilation]
  simpa only [slopeFactor,smul_eq_mul,h1,sub_zero] using hd

private theorem slope_analytic (d a : ℕ) (s : ℂ) : AnalyticAt ℂ (slopeFactor d a) s := by
  have h : Differentiable ℂ (dilation d a) := by unfold dilation; fun_prop
  exact (h.analyticAt s).dslope 1

private theorem slope_nonzero {d : ℕ} (hd : 0 < d) (s : ℂ) :
    ∃ a : {a : ℕ // 1 < a}, slopeFactor d a.val s ≠ 0 := by
  by_cases hs : s = 1
  · subst s
    refine ⟨⟨2,by decide⟩,?_⟩
    let c := (Real.log ((2:ℕ):ℝ):ℂ) * (d:ℂ)
    have hder : HasDerivAt (dilation d 2) (-c) 1 := by
      have h := ((((hasDerivAt_id' (1:ℂ)).const_sub 1).const_mul c).cexp.sub_const 1)
      simp only [sub_self,mul_zero,Complex.exp_zero,one_mul,mul_neg,mul_one] at h
      exact h
    change slopeFactor d 2 1 ≠ 0
    rw [slopeFactor,dslope_same,hder.deriv]
    have hlog := (Real.log_pos (by norm_num : (1:ℝ) < ((2:ℕ):ℝ))).ne'
    exact neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hlog) (Nat.cast_ne_zero.mpr hd.ne'))
  · have hz : (d:ℂ)*(1-s) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (sub_ne_zero.mpr (Ne.symm hs))
    obtain ⟨a,ha,hne⟩ := varying_power_ne_one hz
    refine ⟨⟨a,ha⟩,fun h => hne ?_⟩
    have hh := dilation_factored d a s
    change slopeFactor d a s = 0 at h
    rw [h,mul_zero,dilation,mul_assoc] at hh
    exact sub_eq_zero.mp hh.symm

private theorem glue_ratios {ι : Type*} (E Q : ι → ℂ → ℂ) (S : ℂ → ℂ)
    (hE : ∀ i, DifferentiableOn ℂ (E i) {s : ℂ | 0 < s.re})
    (hQ : ∀ i s, AnalyticAt ℂ (Q i) s)
    (hne : ∀ s, ∃ i, Q i s ≠ 0)
    (heq : ∀ i s, 1 < s.re → E i s = Q i s * S s) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → F s = S s := by
  classical
  let U := {s : ℂ | 0 < s.re}
  have hopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hcross (i j : ι) : Set.EqOn (fun s => E i s * Q j s) (fun s => E j s * Q i s) U := by
    have han (i j : ι) : AnalyticOnNhd ℂ (fun s => E i s * Q j s) U :=
      fun s hs => ((hE i).analyticOnNhd hopen s hs).mul (hQ j s)
    have h2 : (2:ℂ) ∈ U := by norm_num [U]
    apply (han i j).eqOn_of_preconnected_of_eventuallyEq (han j i)
      (convex_halfSpace_re_gt 0).isPreconnected h2
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2:ℂ) ∈ {s : ℂ | 1 < s.re} by norm_num)] with s hs
    rw [heq i s hs, heq j s hs]
    ring
  choose pick hpick using hne
  let F := fun s => E (pick s) s / Q (pick s) s
  refine ⟨F,?_,?_⟩
  · intro s hs
    have he := (hE (pick s)).differentiableAt (hopen.mem_nhds hs)
    have hq := (hQ (pick s) s).differentiableAt
    have hlocal : F =ᶠ[𝓝 s] E (pick s) / Q (pick s) := by
      filter_upwards [hopen.mem_nhds hs,hq.continuousAt.eventually_ne (hpick s)] with z hz hqz
      exact (div_eq_div_iff (hpick z) hqz).mpr (hcross (pick z) (pick s) hz)
    exact ((he.div hq (hpick s)).congr_of_eventuallyEq hlocal).differentiableWithinAt
  · intro s hs
    exact (div_eq_iff (hpick s)).mpr ((heq (pick s) s hs).trans (mul_comm _ _))

theorem remove_dilation_poles {d : ℕ} (hd : 0 < d) (S : ℂ → ℂ)
    (h : ∀ a : ℕ, 1 < a → ∃ E : ℂ → ℂ, DifferentiableOn ℂ E {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → E s = (((a^d:ℕ):ℂ) * ((a^d:ℕ):ℂ)^(-s) - 1) * S s) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → F s = (s-1) * S s := by
  choose E hE he using fun a : {a : ℕ // 1 < a} => h a.val a.property
  apply glue_ratios E (fun a => slopeFactor d a.val) (fun s => (s-1)*S s)
    hE (fun a => slope_analytic d a.val) (slope_nonzero hd)
  intro a s hs
  rw [he a s hs, ← dilation_eq d a.property, ← dilation_factored]
  ring

end MaynardScaleContinuation

namespace MaynardClassContinuation

open NumberField CMGold MaynardMixedKernel MaynardOrbitSeries MaynardPeriodic MaynardScaleContinuation
open scoped Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K]

def mixedKernel (K : Type) [Field K] [NumberField K] : Kernel K where
  g := shapeKernel
  hol := differentiable_shapeKernel
  smooth := contDiff_shapeKernel
  bound := shapeKernel_deriv_compact K
  summable := summable_shapeKernel K

def scalar (J : (Ideal (𝓞 K))⁰) (s : ℂ) : ℂ :=
  (J.val.absNorm:ℂ) * (J.val.absNorm:ℂ)^(-s)

theorem scalar_nonzero (J : (Ideal (𝓞 K))⁰) (s : ℂ) : scalar J s ≠ 0 := by
  have hn : (J.val.absNorm:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J).ne'
  exact mul_ne_zero hn (Complex.cpow_ne_zero_iff.mpr (Or.inl hn))

theorem scalar_one (J : (Ideal (𝓞 K))⁰) : scalar J 1 = 1 := by
  have hn : (J.val.absNorm:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J).ne'
  rw [scalar, Complex.cpow_neg, Complex.cpow_one, mul_inv_cancel₀ hn]

theorem scalar_diff (J : (Ideal (𝓞 K))⁰) : Differentiable ℂ (scalar J) := by
  have hn : (J.val.absNorm:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J).ne'
  unfold scalar
  simp_rw [Complex.cpow_def_of_ne_zero hn]
  exact (differentiable_const _).mul ((differentiable_const _).mul differentiable_neg).cexp

theorem class_difference (J : (Ideal (𝓞 K))⁰) :
    ∃ E : ℂ → ℂ, DifferentiableOn ℂ E {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → E s = scalar J s * classSeries J s -
        classSeries (1 : (Ideal (𝓞 K))⁰) s := by
  obtain ⟨E,hd,he⟩ := sublattice_continuation (mixedKernel K) J
  refine ⟨E,hd,fun s hs => ?_⟩
  have hf := summable_shapeKernel K s hs
  rw [he s hs]
  dsimp only [mixedKernel]
  rw [sum_ideal_lattice J s _ (shapeKernel_emb_all s) hf,
    principal_series K s _ (shapeKernel_emb_all s) hf, ← mul_assoc, scalar]

theorem principal_continuation (K : Type) [Field K] [NumberField K] :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → F s = (s-1) * classSeries (1 : (Ideal (𝓞 K))⁰) s := by
  apply remove_dilation_poles (deg_pos K)
  intro a ha
  have hn : (a:𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr (zero_lt_one.trans ha).ne'
  let J : (Ideal (𝓞 K))⁰ := ⟨spanI (a:𝓞 K),mem_nonZeroDivisors_of_ne_zero (mt spanI_eq_zero.mp hn)⟩
  have hc : ClassGroup.mk0 J = ClassGroup.mk0 (1 : (Ideal (𝓞 K))⁰) := by
    rw [map_one]
    apply (ClassGroup.mk0_eq_one_iff J.property).mpr
    exact ⟨⟨(a:𝓞 K),rfl⟩⟩
  have hnorm : J.val.absNorm = a^deg K := (absNorm_spanI _).trans (nrm_natCast K a)
  obtain ⟨E,hd,he⟩ := class_difference J
  refine ⟨E,hd,fun s hs => ?_⟩
  rw [he s hs,classSeries_congr hc,scalar,hnorm,sub_mul,one_mul]

theorem class_continuation (K : Type) [Field K] [NumberField K] :
    ∃ F : (Ideal (𝓞 K))⁰ → ℂ → ℂ, ∃ R : ℂ,
      (∀ J, DifferentiableOn ℂ (F J) {s : ℂ | 0 < s.re}) ∧
      (∀ J, F J 1 = R) ∧
      ∀ J s, 1 < s.re → F J s = (s-1) * classSeries J s := by
  obtain ⟨G,hG,he⟩ := principal_continuation K
  choose E hE he' using (class_difference (K:=K))
  let F := fun (J : (Ideal (𝓞 K))⁰) (s : ℂ) => ((s-1)*E J s + G s)/scalar J s
  refine ⟨F,G 1,fun J => ?_,fun J => ?_,fun J s hs => ?_⟩
  · exact ((((differentiableOn_id.sub_const (1:ℂ)).mul (hE J)).add hG).div
      (scalar_diff J).differentiableOn (fun s _ => scalar_nonzero J s))
  · simp [F, scalar_one]
  · unfold F
    rw [he s hs, he' J s hs, div_eq_iff (scalar_nonzero J s)]
    ring

end
end MaynardClassContinuation

namespace MaynardClassChar

open NumberField Filter Finset CMGold MaynardClassOrbit MaynardClassContinuation
open MaynardOrbitSeries MaynardHeckeBoundary
open scoped Topology Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem dedekind_continuation (K : Type) [Field K] [NumberField K] :
    ∃ Z : ℂ → ℂ, DifferentiableOn ℂ Z {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → Z s = (s-1)*dedekindZeta K s := by
  obtain ⟨Y,_,hY,_,he⟩ := class_continuation K
  refine ⟨fun s => ∑ C : ClassGroup (𝓞 K), Y (representative K C⁻¹) s,
    DifferentiableOn.fun_sum (fun _ _ => hY _),fun s hs => ?_⟩
  rw [zeta_sum K s hs, Finset.mul_sum]
  exact sum_congr rfl (fun C _ => he (representative K C⁻¹) s hs)

theorem class_character_continuation {χ : Character K} (hχ : χ ≠ 1) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → F s = LSeries (qDirCoeff (idealTwist χ)) s := by
  obtain ⟨Y,R,hY,hR,he⟩ := class_continuation K
  let H (s : ℂ) := ∑ C : ClassGroup (𝓞 K), χ C * Y (representative K C⁻¹) s
  have hd : DifferentiableOn ℂ H {s : ℂ | 0 < s.re} :=
    DifferentiableOn.fun_sum fun _ _ => (differentiableOn_const _).mul (hY _)
  have hz : H 1 = 0 := by
    unfold H
    simp_rw [hR]
    rw [← sum_mul,sum_char_zero hχ,zero_mul]
  have hu : {s : ℂ | 0 < s.re} ∈ 𝓝 (1:ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  refine ⟨dslope H 1,(Complex.differentiableOn_dslope hu).mpr hd,fun s hs => ?_⟩
  have hne : s ≠ 1 := fun h => by simp [h] at hs
  rw [dslope_of_ne _ hne, slope_def_field, hz, sub_zero, div_eq_iff (sub_ne_zero.mpr hne),
    character_sum χ s hs, Finset.sum_mul]
  exact sum_congr rfl (fun C _ => by rw [he _ s hs]; ring)

theorem no_class_exception (χ : Character K) : ¬ Exceptional χ := by
  rintro ⟨hne,hsq,hz⟩
  obtain ⟨Z,hZ,heZ⟩ := dedekind_continuation K
  obtain ⟨F,hF,heF⟩ := class_character_continuation hne
  obtain ⟨D,hD,hb⟩ := class_dir_bound K
  obtain ⟨hδ,hu⟩ := saving_bounds K
  have hc : ContinuousAt (qLFunction (idealTwist χ)) 1 :=
    (qLFunction_differentiableAt hδ hu hD (hb χ hne) (by simp [hδ])).continuousAt
  exact quadratic_qLFunction_nonzero (idealTwist_real hsq) hZ hF heZ heF hc hz

theorem nonprincipal_class_nonzero {χ : Character K} (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1 ≤ s.re) : qLFunction (idealTwist χ) s ≠ 0 := by
  obtain ⟨D,hD,hb⟩ := class_dir_bound K
  obtain ⟨hδ,hu⟩ := saving_bounds K
  by_cases hsq : χ^2 = 1
  · by_cases h1 : s = 1
    · subst s
      exact fun hz => no_class_exception χ ⟨hχ,hsq,hz⟩
    exact quadratic_nonzero_closed (idealTwist_real hsq) hδ hu hD (hb χ hχ) hs h1
  have he (J : Ideal (𝓞 K)) (_ : idealTwist χ J ≠ 0) :
      idealTwist (χ^2) J = idealTwist χ J ^ 2 := by
    rw [sq,idealTwist_mul,sq]
    rfl
  apply nonzero_closed (norm_idealTwist _) _ hs
  exact nonzero_of_dir_bounds (norm_idealTwist χ) (norm_idealTwist _) he hδ hu hD (hb _ hχ)
    hδ hu hD (hb _ hsq)

theorem nonprincipal_class_average {χ : Character K} (hχ : χ ≠ 1) :
    Tendsto (fun x : ℝ => (∑ J ∈ idealBall K ⌊x⌋₊, (vm J:ℂ)*idealTwist χ J) / (x:ℂ))
      atTop (𝓝 0) := by
  have h := class_weighted_average χ
  rw [mainValue,ite_eq_right hχ,ite_eq_right (no_class_exception χ)] at h
  exact h

theorem prime_class_count (C : ClassGroup (𝓞 K)) :
    Tendsto (fun x : ℝ => ((degreeOneClass C ⌊x⌋₊).card:ℝ) * Real.log x / x)
      atTop (𝓝 ((classNumber K:ℝ)⁻¹)) :=
  class_prime_count_no_exception C no_class_exception

theorem principal_prime_count (K : Type) [Field K] [NumberField K] :
    Tendsto (fun x : ℝ =>
      (((idealBall K ⌊x⌋₊).filter (fun I : Ideal (𝓞 K) => I.absNorm.Prime ∧ Submodule.IsPrincipal I)).card:ℝ) *
      Real.log x / x) atTop (𝓝 ((classNumber K:ℝ)⁻¹)) := by
  apply (prime_class_count (1 : ClassGroup (𝓞 K))).congr
  intro x
  have hset : degreeOneClass (1 : ClassGroup (𝓞 K)) ⌊x⌋₊ =
      (idealBall K ⌊x⌋₊).filter (fun I : Ideal (𝓞 K) => I.absNorm.Prime ∧ Submodule.IsPrincipal I) := by
    ext J
    simp only [degreeOneClass,mem_filter,and_assoc]
    by_cases hj : J ∈ idealBall K ⌊x⌋₊
    · rw [idealClass_eq (mem_idealBall.mp hj).1,ClassGroup.mk0_eq_one_iff]
    simp [hj]
  rw [hset]

end
end MaynardClassChar
