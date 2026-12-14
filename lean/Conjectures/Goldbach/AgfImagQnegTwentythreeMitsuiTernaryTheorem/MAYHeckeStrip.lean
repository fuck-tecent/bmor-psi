import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYIdealDesmooth
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMCharShifts
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMGeometry
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYRayPrimeTheorem
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYMixedGridBound
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYIdealShortInterval
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYHeckePrimeIdeal

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

namespace MaynardFiniteRay

open NumberField CMGold MaynardClassOrbit
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
private theorem sup_span_congr (L : Ideal (𝓞 K)) {x y : 𝓞 K} (h : x-y ∈ L) :
    L ⊔ Ideal.span {x} = L ⊔ Ideal.span {y} := by
  have hle (a b : 𝓞 K) (hab : a-b ∈ L) :
      L ⊔ Ideal.span {a} ≤ L ⊔ Ideal.span {b} := by
    refine sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    have h₁ : a-b ∈ L ⊔ Ideal.span {b} := le_sup_left (a:=L) (b:=Ideal.span {b}) hab
    have h₂ : b ∈ L ⊔ Ideal.span {b} :=
      (Ideal.span_singleton_le_iff_mem _).mp le_sup_right
    simpa only [sub_add_cancel] using add_mem h₁ h₂
  exact le_antisymm (hle _ _ h) (hle _ _ (by rw [←neg_sub]; exact neg_mem h))

private theorem reduced_generator (J : (Ideal (𝓞 K))⁰) (d : Ideal (𝓞 K)) (hd : d ≠ 0) (ht : d ≠ ⊤) :
    ∃ y : 𝓞 K, y ≠ 0 ∧ J.val*d ⊔ Ideal.span {y} = J.val ∧
      CMGold.ht y ≤ (J.val.absNorm : ℝ)*d.absNorm := by
  have hJ := nonZeroDivisors.coe_ne_zero J
  let L := J.val*d
  have hL : L ≠ 0 := mul_ne_zero hJ hd
  have hn : 0 < L.absNorm := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hL)
  obtain ⟨a,ha⟩ := IsDedekindDomain.exists_sup_span_eq (Ideal.mul_le_left : L ≤ J.val) hL
  let r := qModMk (L.absNorm:𝓞 K) a
  let y := qRepNat K hn r
  have hcong : y - a ∈ L := L.mem_of_dvd (qModMk_eq_iff.mp (qModMk_qRepNat K hn r)) (Ideal.absNorm_mem L)
  have hy : J.val*d ⊔ Ideal.span {y} = J.val := (sup_span_congr L hcong).trans ha
  have hy0 : y ≠ 0 := by
    intro hz
    rw [hz, Ideal.span_singleton_eq_bot.mpr rfl, sup_bot_eq,mul_eq_left₀ hJ,Ideal.one_eq_top] at hy
    exact ht hy
  refine ⟨y,hy0,hy,?_⟩
  have hheight := ht_qRepNat_le K hn r
  change CMGold.ht y ≤ ((J.val*d).absNorm:ℝ) at hheight
  rwa [map_mul,Nat.cast_mul] at hheight

theorem small_class_representative (K : Type) [Field K] [NumberField K] :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ d : Ideal (𝓞 K), d ≠ 0 → ∀ C : ClassGroup (𝓞 K),
      ∃ J : (Ideal (𝓞 K))⁰, ClassGroup.mk0 J = C ∧ IsCoprime J.val d ∧
        (J.val.absNorm:ℝ) ≤ B * (d.absNorm:ℝ)^deg K := by
  obtain ⟨M,hM⟩ := Finite.bddAbove_range
    (fun C : ClassGroup (𝓞 K) => (representative K C).val.absNorm)
  have hbound (C : ClassGroup (𝓞 K)) : ((representative K C).val.absNorm:ℝ) ≤ M :=
    Nat.cast_le.mpr (hM (Set.mem_range_self C))
  let B := max (max 1 (M:ℝ)) ((geoConst K * M)^deg K)
  refine ⟨B,(le_max_left 1 (M:ℝ)).trans (le_max_left ..),fun d hd C => ?_⟩
  by_cases htop : d = ⊤
  · subst d
    refine ⟨representative K C, mk_representative C,Ideal.isCoprime_iff_sup_eq.mpr (sup_top_eq _),?_⟩
    rw [Ideal.absNorm_eq_one_iff.mpr rfl,Nat.cast_one,one_pow,mul_one]
    exact (hbound C).trans ((le_max_right ..).trans (le_max_left ..))
  let A := representative K C⁻¹
  obtain ⟨y,hy0,hy,hheight⟩ := reduced_generator A d hd htop
  have hA := nonZeroDivisors.coe_ne_zero A
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr (le_sup_right.trans_eq hy)
  have hJ0 : J ≠ 0 := by
    intro hz
    exact hy0 (Ideal.span_singleton_eq_bot.mp (by simpa [hz] using hJ))
  have hcop : IsCoprime J d := by
    rw [hJ,←Ideal.mul_sup,mul_eq_left₀ hA,Ideal.one_eq_top,sup_comm] at hy
    exact Ideal.isCoprime_iff_sup_eq.mpr hy
  refine ⟨⟨J,mem_nonZeroDivisors_of_ne_zero hJ0⟩,?_,hcop,?_⟩
  · have he : (ClassGroup.mk0 A)⁻¹ = C := by rw [show ClassGroup.mk0 A = C⁻¹ from mk_representative _,inv_inv]
    apply Eq.trans _ he
    exact ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨y,hy0,(mul_comm _ _).trans hJ.symm⟩
  · have hdiv : J ∣ spanI y := by rw [spanI,hJ]; exact dvd_mul_left _ _
    have hn : 0 < (spanI y).absNorm :=
      Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (mt spanI_eq_zero.mp hy0))
    have hle := Nat.le_of_dvd hn (map_dvd Ideal.absNorm hdiv)
    rw [absNorm_spanI] at hle
    have hgeo := (geoConst_pos K).le
    calc
      _ ≤ (nrm y:ℝ) := Nat.cast_le.mpr hle
      _ ≤ _ := nrm_le_ht y
      _ ≤ (geoConst K * ((M:ℝ)*d.absNorm))^deg K :=
        pow_le_pow_left₀ (mul_nonneg hgeo (ht_nonneg y)) (mul_le_mul_of_nonneg_left
          (hheight.trans (mul_le_mul_of_nonneg_right (hbound C⁻¹) (Nat.cast_nonneg _))) hgeo) _
      _ ≤ _ := by
        rw [←mul_assoc,mul_pow]
        exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

end MaynardFiniteRay

namespace MaynardFiniteRay

open NumberField Finset CMGold

variable {K : Type} [Field K] [NumberField K]

private theorem sum_increment {ξ : Ideal (𝓞 K) →*₀ ℂ} (hξ : ∀ I, ‖ξ I‖ ≤ 1)
    {m n : ℕ} (h : n ≤ m) :
    ‖qDirSum ξ m - qDirSum ξ n‖ ≤ ((idealBall K m).card:ℝ) - (idealBall K n).card := by
  classical
  have hs := idealBall_mono (K:=K) h
  rw [qDirSum,qDirSum,← sum_sdiff_eq_sub hs]
  calc
    _ ≤ ∑ I ∈ idealBall K m \ idealBall K n, ‖ξ I‖ := norm_sum_le _ _
    _ ≤ ∑ _I ∈ idealBall K m \ idealBall K n, (1:ℝ) := sum_le_sum (fun I _ => hξ I)
    _ = _ := by rw [sum_sdiff_eq_sub hs]; simp

private theorem triangular_bound {ξ : Ideal (𝓞 K) →*₀ ℂ} {δ B : ℝ}
    (hb : 0 ≤ B) (hs : SmError ξ δ B 0) {m : ℕ} (hm : 1 ≤ m)
    {R : ℝ} (hR : 0 ≤ R) {h : ℕ} (hh : R ≤ h) (hp : (m:ℝ)^(1-δ/2) ≤ 2*R) :
    ‖∑ j ∈ range m, qDirSum ξ j‖ ≤ 4*B*h*R := by
  have hm0 : 0 < (m:ℝ) := by positivity
  have hsm := hs m hm
  rw [mul_zero,sub_zero] at hsm
  rw [← sm_partial, norm_mul, Complex.norm_natCast]
  calc
    _ ≤ (m:ℝ) * (B * (m:ℝ)^(1-δ)) := mul_le_mul_of_nonneg_left hsm hm0.le
    _ = B * ((m:ℝ)^(1-δ/2))^2 := by
      rw [← Real.rpow_mul_natCast hm0.le, show (1-δ/2)*((2:ℕ):ℝ) = 1+(1-δ) by push_cast; ring,
        Real.rpow_add hm0, Real.rpow_one]
      ring
    _ ≤ B * (2*R)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp _) hb
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg hb hR)]

private theorem desmooth_dir {ξ : Ideal (𝓞 K) →*₀ ℂ} {δ B C : ℝ} (hξ : ∀ I, ‖ξ I‖ ≤ 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hC : 1 ≤ C)
    (hcount : ∀ m : ℕ, 1 ≤ m →
      |((idealBall K m).card:ℝ) - m*dedekindZeta_residue K| ≤ C*(m:ℝ)^(1-δ/2))
    (hB : 1 ≤ B) (hs : SmError ξ δ B 0) :
    DirBound ξ (δ/2) ((8 + 3*C + 2*dedekindZeta_residue K)*B) := by
  intro N hN
  let R := (N:ℝ)^(1-δ/2)
  let H := ⌈R⌉₊
  let r := dedekindZeta_residue K
  have hr : 0 < r := dedekindZeta_residue_pos K
  have hc := zero_le_one.trans hC
  have hb := zero_le_one.trans hB
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hexp : 0 ≤ 1-δ/2 := by linarith
  have hR : 1 ≤ R := Real.one_le_rpow hn hexp
  have hR0 := zero_lt_one.trans_le hR
  have hlo : R ≤ H := Nat.le_ceil _
  have hhi : (H:ℝ) ≤ 2*R := by linarith only [hR, Nat.ceil_lt_add_one hR0.le]
  have hH : H ≤ N := by
    apply Nat.ceil_le.mpr
    simpa using Real.rpow_le_rpow_of_exponent_le hn (show 1-δ/2 ≤ 1 by linarith)
  have hH0 := hR0.trans_le hlo
  have hp (m : ℕ) (hm : m ≤ N+H) : (m:ℝ)^(1-δ/2) ≤ 2*R := by
    have hm2 : (m:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast (show m ≤ 2*N by omega)
    calc
      _ ≤ (2*(N:ℝ))^(1-δ/2) := Real.rpow_le_rpow (by positivity) hm2 hexp
      _ = (2:ℝ)^(1-δ/2)*R := Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hR0.le
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
          (show 1-δ/2 ≤ 1 by linarith)
  have hv (j : ℕ) (hj : j ∈ range H) :
      ‖qDirSum ξ (N+j) - qDirSum ξ N‖ ≤ (3*C+2*r)*R := by
    have hjH := (mem_range.mp hj).le
    have hm := Nat.add_le_add_left hjH N
    have hu := (abs_le.mp (hcount (N+j) (by omega))).2
    have hl := (abs_le.mp (hcount N hN)).1
    have hjR := (Nat.cast_le.mpr hjH).trans hhi
    have ht := mul_le_mul_of_nonneg_left (hp _ hm) hc
    rw [Nat.cast_add] at hu ht
    apply (sum_increment hξ (Nat.le_add_right N j)).trans
    dsimp only [R,r] at *
    linarith only [ht,hu,hl,mul_le_mul_of_nonneg_right hjR hr.le]
  let T := fun m => ∑ j ∈ range m, qDirSum ξ j
  have hvar : ‖T (N+H) - T N - (H:ℂ)*qDirSum ξ N‖ ≤ (H:ℝ)*((3*C+2*r)*R) := by
    calc
      _ = ‖∑ j ∈ range H, (qDirSum ξ (N+j) - qDirSum ξ N)‖ := by
        simp [T,sum_range_add,sum_sub_distrib]
      _ ≤ ∑ j ∈ range H, ‖qDirSum ξ (N+j) - qDirSum ξ N‖ := norm_sum_le ..
      _ ≤ ∑ _j ∈ range H, (3*C+2*r)*R := sum_le_sum hv
      _ = _ := by simp
  have hsum : ‖T (N+H) - T N‖ ≤ 4*B*H*R + 4*B*H*R :=
    (norm_sub_le _ _).trans (add_le_add
      (triangular_bound hb hs (by omega : 1 ≤ N+H) hR0.le hlo (hp _ le_rfl))
      (triangular_bound hb hs hN hR0.le hlo (hp _ (Nat.le_add_right ..))))
  have he := norm_sub_le (T (N+H) - T N) (T (N+H) - T N - (H:ℂ) * qDirSum ξ N)
  rw [sub_sub_cancel, norm_mul, Complex.norm_natCast] at he
  change ‖qDirSum ξ N‖ ≤ ((8+3*C+2*r)*B)*R
  apply (mul_le_mul_iff_right₀ hH0).mp
  linarith only [he,hsum,hvar,mul_le_mul_of_nonneg_left hB
    (show 0 ≤ (H:ℝ)*((3*C+2*r)*R) by positivity)]

theorem ray_desmooth (K : Type) [Field K] [NumberField K] :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ ξ : Ideal (𝓞 K) →*₀ ℂ, (∀ I, ‖ξ I‖ ≤ 1) →
      ∀ B : ℝ, 1 ≤ B → SmError ξ (1/((2*deg K:ℕ):ℝ)) B 0 →
        DirBound ξ (1/(4*(Module.finrank ℚ K:ℝ))) (D*B) := by
  obtain ⟨C,hC,hcount⟩ := MaynardIdealDesmooth.ideal_count_explicit K
  let δ := 1 / ((2 * deg K : ℕ) : ℝ)
  have hd := deg_pos K
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast (show 2 ≤ 2 * deg K by omega))
  have heq : 1/(4*(Module.finrank ℚ K:ℝ)) = δ/2 := by
    rw [←deg_eq K]
    unfold δ
    push_cast
    field_simp
    ring
  rw [heq] at hcount ⊢
  exact ⟨8+3*C+2*dedekindZeta_residue K, by linarith [dedekindZeta_residue_pos K],
    fun _ hξ _ hB hs => desmooth_dir hξ hδ hδ' hC hcount hB hs⟩

end MaynardFiniteRay

namespace MaynardFiniteRay

open NumberField CMGold MaynardClassOrbit Finset
open scoped Classical nonZeroDivisors

theorem norm_tsum_le_of_shift_cancellation {G A : Type*} [AddCommGroup G] [Fintype A] [Nonempty A]
    {w F : G → ℂ} (hw : ∀ x, ‖w x‖ ≤ 1) (hF : Function.HasFiniteSupport F) (u : A → G)
    (hz : ∀ x, ∑ a, w (x-u a) = 0) {B : ℝ}
    (hB : ∀ a : A, (∑ᶠ x, ‖F (x+u a) - F x‖) ≤ B) :
    ‖∑' x, w x * F x‖ ≤ B := by
  let Z := ∑' x, w x * F x
  let T := fun a : A => ∑' x, w x * F (x+u a)
  have ht (a : A) : T a = ∑' x, w (x-u a) * F x := by
    simpa only [T,Equiv.coe_addRight,add_sub_cancel_right] using
      (Equiv.addRight (u a)).tsum_eq (fun x => w (x-u a) * F x)
  have hsum (a : A) : Summable fun x => w (x-u a) * F x :=
    summable_of_hasFiniteSupport (hF.mul_right (fun x => w (x-u a)))
  have hz' : ∑ a, T a = 0 := by
    simp_rw [ht]
    rw [← Summable.tsum_finsetSum fun a _ => hsum a]
    simp_rw [← sum_mul,hz,zero_mul,tsum_zero]
  have hb (a : A) : ‖Z - T a‖ ≤ B := by
    let D := fun x => F (x+u a)-F x
    have hFt : Function.HasFiniteSupport (fun x => F (x+u a)) :=
      Function.HasFiniteSupport.comp_of_injective (Equiv.addRight (u a)).injective hF
    have hD : Function.HasFiniteSupport D := hFt.sub hF
    have hnorm : Function.HasFiniteSupport (fun x => ‖D x‖) :=
      Set.Finite.subset hD (fun _ h => norm_ne_zero_iff.mp h)
    have hW : Summable (fun x => w x * F x) := summable_of_hasFiniteSupport (hF.mul_right w)
    have hWt : Summable (fun x => w x * F (x+u a)) := summable_of_hasFiniteSupport (hFt.mul_right w)
    have hsub : Summable (fun x => w x * D x) := summable_of_hasFiniteSupport (hD.mul_right w)
    have he : T a - Z = ∑' x, w x * D x := by
      rw [show T a = ∑' x, w x * F (x+u a) from rfl,show Z = ∑' x, w x * F x from rfl,
        ← hWt.tsum_sub hW]
      exact tsum_congr (fun x => (mul_sub _ _ _).symm)
    rw [norm_sub_rev,he]
    refine (norm_tsum_le_tsum_norm hsub.norm).trans ?_
    calc
      _ ≤ ∑' x, ‖D x‖ := hsub.norm.tsum_le_tsum
        (fun x => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hw x))
        (summable_of_hasFiniteSupport hnorm)
      _ = ∑ᶠ x, ‖D x‖ := tsum_eq_finsum hnorm
      _ ≤ B := hB a
  have hA : (0:ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left _ hA
  calc
    _ = ‖∑ a, (Z-T a)‖ := by
      rw [sum_sub_distrib,hz',sub_zero,sum_const,card_univ,nsmul_eq_mul,norm_mul,Complex.norm_natCast]
    _ ≤ ∑ a, ‖Z-T a‖ := norm_sum_le _ _
    _ ≤ ∑ _a : A, B := sum_le_sum fun a _ => hb a
    _ = _ := by simp

variable {K : Type} [Field K] [NumberField K] {d J : Ideal (𝓞 K)}

private theorem constant_mode (K : Type) [Field K] [NumberField K] :
    GoodMode (fun _ : Arch K => (1:ℂ)) 1 where
  one_le := le_rfl
  norm _ _ := norm_one
  mul _ _ := (one_mul _).symm
  scale _ _ _ _ := rfl
  lip _ _ _ _ _ _ := by rw [sub_self,norm_zero]; positivity

theorem bounded_lift_in_ideal (hd : d ≠ 0) (hJ : J ≠ 0) (hc : IsCoprime J d) :
    ∃ u : (𝓞 K ⧸ d) → 𝓞 K, (∀ a, u a ∈ J) ∧ (∀ a, Ideal.Quotient.mk d (u a) = a) ∧
      ∀ a, ht (u a) ≤ (J.absNorm : ℝ) * d.absNorm := by
  obtain ⟨v,hv,hrep⟩ := lift_in_ideal hc
  let m := (J*d).absNorm
  have hm : 0 < m := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (mul_ne_zero hJ hd))
  let u := fun a => qRepNat K hm (qModMk (m:𝓞 K) (v a))
  have hcongr (a : 𝓞 K ⧸ d) : u a - v a ∈ J*d :=
    Ideal.mem_of_dvd _ (qModMk_eq_iff.mp (qModMk_qRepNat K hm (qModMk (m:𝓞 K) (v a))))
      (J*d).absNorm_mem
  refine ⟨u,fun a => ?_,fun a => ?_,fun a => ?_⟩
  · simpa only [sub_add_cancel] using J.add_mem (Ideal.mul_le_left (hcongr a)) (hv a)
  · exact (Ideal.Quotient.eq.mpr (Ideal.mul_le_right (hcongr a))).trans (hrep a)
  · have h := ht_qRepNat_le K hm (qModMk (m:𝓞 K) (v a))
    simpa only [m,map_mul,Nat.cast_mul] using h

theorem ray_weight_uniform (K : Type) [Field K] [NumberField K] :
    ∃ B : ℝ, ∃ k : ℕ, 1 ≤ B ∧ ∀ d : Ideal (𝓞 K), d ≠ 0 → ∀ J : (Ideal (𝓞 K))⁰,
      IsCoprime J.val d → ∀ χ : MulChar (𝓞 K ⧸ d) ℂ, χ ≠ 1 → ∀ M : ℕ, 1 ≤ M →
      ‖∑' x : 𝓞 K, latticeWeight χ J.val x * smWeight (fun _ => 1) M x‖ ≤
        B * ((J.val.absNorm : ℝ) * (d.absNorm : ℝ))^k * (M:ℝ)^(1 - 1 / ((2*deg K:ℕ):ℝ)) := by
  obtain ⟨C,k,hC,_,hg⟩ := MaynardMixedGrid.grid_bound_explicit K
  refine ⟨C,k,hC,?_⟩
  intro d hd J hc χ hχ M hM
  let : Finite (𝓞 K ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hd
  let : Fintype (𝓞 K ⧸ d) := Fintype.ofFinite _
  obtain ⟨u,hu,hrep,hht⟩ := bounded_lift_in_ideal hd (nonZeroDivisors.coe_ne_zero J) hc
  let H := (J.val.absNorm : ℝ) * d.absNorm
  have hH : 1 ≤ H := by
    have hd' := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hd)
    have h : 1 ≤ J.val.absNorm * d.absNorm := Nat.mul_pos (Ideal.absNorm_pos_of_nonZeroDivisors J) hd'
    unfold H
    exact_mod_cast h
  have huH (a : 𝓞 K ⧸ d) : ht (u a) ≤ H * 1 := by
    rw [mul_one]
    exact hht a
  have hreg (v : InfinitePlace K) : 1 ≤ ‖emb (1:𝓞 K) v‖ ∧ ‖emb (1:𝓞 K) v‖ ≤ H*1 := by
    simpa only [emb_one,Pi.one_apply,norm_one,le_refl,true_and,mul_one] using hH
  apply norm_tsum_le_of_shift_cancellation (latticeWeight_bound χ hd J.val)
    (ambient_weight_finite K hM) u (sum_shifts hχ u hu hrep)
  intro a
  simpa only [nrm,map_one,Int.natAbs_one,one_mul,mul_one] using
    hg (constant_mode K) zero_lt_one hH hreg (huH a) M hM

theorem ray_weight_tsum_bound (hd : d ≠ 0) (hc : IsCoprime J d) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ χ : MulChar (𝓞 K ⧸ d) ℂ, χ ≠ 1 → ∀ M : ℕ, 1 ≤ M →
    ‖∑' x : 𝓞 K, latticeWeight χ J x * smWeight (fun _ => 1) M x‖ ≤
      B * (M:ℝ)^(1 - 1 / ((2*deg K:ℕ):ℝ)) := by
  by_cases hz : J = 0
  · subst J
    refine ⟨1,le_rfl,fun χ _ M _ => ?_⟩
    have he (x : 𝓞 K) : latticeWeight χ 0 x * smWeight (fun _ => 1) M x = 0 := by
      by_cases hx : x = 0
      · simp [hx,smWeight,shape_zero]
      · simp [latticeWeight,hx]
    simp_rw [he,tsum_zero,norm_zero]
    positivity
  obtain ⟨B,k,_,h⟩ := ray_weight_uniform K
  let J' : (Ideal (𝓞 K))⁰ := ⟨J,mem_nonZeroDivisors_of_ne_zero hz⟩
  refine ⟨max 1 (B * ((J.absNorm : ℝ) * d.absNorm)^k),le_max_left _ _,fun χ hχ M hM => ?_⟩
  exact (h d hd J' hc χ hχ M hM).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem ray_weight_bound (hd : d ≠ 0) (hc : IsCoprime J d) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ χ : MulChar (𝓞 K ⧸ d) ℂ, χ ≠ 1 → ∀ M : ℕ, 1 ≤ M →
    ‖∑ᶠ x : 𝓞 K, latticeWeight χ J x * smWeight (fun _ => 1) M x‖ ≤
      B * (M:ℝ)^(1 - 1 / ((2*deg K:ℕ):ℝ)) := by
  obtain ⟨B,hB,h⟩ := ray_weight_tsum_bound hd hc
  refine ⟨B,hB,fun χ hχ M hM => ?_⟩
  have hf := (ambient_weight_finite K hM).subset
    (Function.support_mul_subset_right (latticeWeight χ J) (smWeight (fun _ => 1) M))
  have hbound := h χ hχ M hM
  rwa [tsum_eq_finsum hf] at hbound

end MaynardFiniteRay

namespace MaynardFiniteRay

open NumberField CMGold MaynardClassOrbit MaynardClassChar Filter
open Finset hiding tsum_subtype
open scoped Classical nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {d : Ideal (𝓞 K)}
variable {χ : MulChar (𝓞 K ⧸ d) ℂ} {ξ : Ideal (𝓞 K) →*₀ ℂ}

theorem orbit_smoothed (h : Realizes χ ξ) (hd : d ≠ 0)
    (J : (Ideal (𝓞 K))⁰) {N : ℕ} (hN : 1 ≤ N) :
    (∑' x : 𝓞 K, latticeWeight χ J.val x * smWeight (fun _ => 1) (J.val.absNorm * N) x) =
      ξ J.val * ∑ I ∈ classBall J N, (tri N I.absNorm : ℂ) * ξ I := by
  let f := fun x : 𝓞 K => χ (Ideal.Quotient.mk d x) * smWeight (fun _ => 1) (J.val.absNorm * N) x
  let U : Set (𝓞 K) := J.val
  have he (x : 𝓞 K) : latticeWeight χ J.val x * smWeight (fun _ => 1) (J.val.absNorm * N) x =
      U.indicator f x := by
    by_cases hx : x ∈ J.val <;> simp [latticeWeight,U,f,hx]
  have hf : Summable (classWeight J N) := summable_of_hasFiniteSupport (classWeight_finite J hN)
  have hz : classWeight J N 0 = 0 := by
    change smWeight (fun _ => 1) (J.val.absNorm * N) (0:𝓞 K) = 0
    rw [smWeight, emb_zero,shape_zero,Complex.ofReal_zero,mul_zero,zero_mul]
  simp_rw [he]
  rw [← tsum_subtype U f]
  change (∑' x : ↥J.val, χ (Ideal.Quotient.mk d x.val) * classWeight J N x) = _
  rw [weighted_orbit_sum h hd J _ hf hz, Finset.mul_sum]
  let A (I : Ideal (𝓞 K)) := ξ I * ξ J.val *
    (∑' x : {x : ↥J.val // quotientIdeal J x = I}, classWeight J N x.val)
  calc
    _ = ∑ I ∈ classBall J N, A I := by
      apply tsum_eq_sum
      intro I hi
      have ht (x : {x : ↥J.val // quotientIdeal J x = I}) : classWeight J N x.val = 0 := by
        by_contra hn
        exact hi (x.property ▸ quotientIdeal_mem J hN hn)
      rw [tsum_congr ht,tsum_zero,mul_zero]
    _ = _ := by
      apply sum_congr rfl
      intro I hi
      dsimp only [A]
      rw [class_fiber J hi]
      ring

theorem smoothed_split (ξ : Ideal (𝓞 K) →*₀ ℂ) (N : ℕ)
    (r : ClassGroup (𝓞 K) → (Ideal (𝓞 K))⁰) (hr : ∀ C, ClassGroup.mk0 (r C) = C) :
    smCount ξ N = ∑ C, ∑ I ∈ classBall (r C) N, (tri N I.absNorm:ℂ) * ξ I := by
  unfold smCount
  rw [← sum_fiberwise (idealBall K N) (fun I => (idealClass I)⁻¹)]
  apply sum_congr rfl
  intro C _
  apply sum_congr _ (fun _ _ => rfl)
  ext I
  simp only [classBall, mem_filter,hr,inv_eq_iff_eq_inv]

def smoothSaving (K : Type) [Field K] [NumberField K] : ℝ := 1 / ((2 * deg K:ℕ):ℝ)

theorem smoothed_from_classes (h : Realizes χ ξ) (hd : d ≠ 0)
    (r : ClassGroup (𝓞 K) → (Ideal (𝓞 K))⁰) (hr : ∀ C, ClassGroup.mk0 (r C) = C)
    (hc : ∀ C, IsCoprime (r C).val d) {E : ℝ}
    (hw : ∀ C, ∀ N : ℕ, 1 ≤ N →
      ‖∑' x : 𝓞 K, latticeWeight χ (r C).val x *
        smWeight (fun _ => 1) ((r C).val.absNorm * N) x‖ ≤ E * (N:ℝ)^(1 - smoothSaving K)) :
    SmError ξ (smoothSaving K) ((classNumber K:ℝ)*E) 0 := by
  intro N hN
  rw [mul_zero,sub_zero,smoothed_split ξ N r hr]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _C : ClassGroup (𝓞 K), E * (N:ℝ)^(1 - smoothSaving K) := by
      apply sum_le_sum
      intro C _
      have ha := hw C N hN
      rwa [orbit_smoothed h hd _ hN, norm_mul,h.norm_of_coprime hd (r C) (hc C),one_mul] at ha
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,←mul_assoc]; rfl

theorem small_class_bound {n k : ℕ} {x y a b r : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hb : 0 ≤ b) (hxy : x ≤ a*y^n) (hu : r ≤ 1) (N : ℕ) :
    b * (x*y)^k * (x*N)^r ≤
      (b * a^(k+1) * y^((n+1)*k+n)) * (N:ℝ)^r := by
  have hx0 := zero_le_one.trans hx
  have hy0 := zero_le_one.trans hy
  have ha0 := hx0.trans hxy
  have hxr : x^r ≤ a*y^n := by
    have h := Real.rpow_le_rpow_of_exponent_le hx hu
    rw [Real.rpow_one] at h
    exact h.trans hxy
  rw [Real.mul_rpow hx0 (Nat.cast_nonneg _)]
  calc
    _ ≤ b * (a*y^n*y)^k * (a*y^n * (N:ℝ)^r) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hx0 hy0)
        (mul_le_mul_of_nonneg_right hxy hy0) k) hb)
        (mul_le_mul_of_nonneg_right hxr (by positivity)) (by positivity)
        (mul_nonneg hb (pow_nonneg (mul_nonneg ha0 hy0) _))
    _ = _ := by rw [mul_assoc a, mul_pow, pow_succ, pow_add, pow_mul, pow_succ]; ring

theorem ray_smooth_uniform (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, ∃ L : ℕ, 1 ≤ C ∧ ∀ d : Ideal (𝓞 K), d ≠ 0 →
      ∀ χ : MulChar (𝓞 K ⧸ d) ℂ, χ ≠ 1 → ∀ ξ, Realizes χ ξ →
        SmError ξ (smoothSaving K) (C * (d.absNorm:ℝ)^L) 0 := by
  obtain ⟨A,hA,hrep⟩ := small_class_representative K
  obtain ⟨B,k,hB,hw⟩ := ray_weight_uniform K
  let L := (deg K+1)*k+deg K
  have hn : (1:ℝ) ≤ classNumber K := by exact_mod_cast classNumber_pos K
  refine ⟨(classNumber K:ℝ)*(B*A^(k+1)),L,one_le_mul_of_one_le_of_one_le hn
    (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hA)),?_⟩
  intro d hd χ hχ ξ h
  choose r hr hc hs using hrep d hd
  rw [mul_assoc (classNumber K:ℝ)]
  apply smoothed_from_classes h hd r hr hc
  intro C N hN
  have hx := Ideal.absNorm_pos_of_nonZeroDivisors (r C)
  have hy := CMGold.absNorm_pos hd
  have hM := Nat.mul_pos hx hN
  have ht := hw d hd _ (hc C) χ hχ _ hM
  rw [Nat.cast_mul] at ht
  apply ht.trans
  exact small_class_bound (by exact_mod_cast hx) (by exact_mod_cast hy)
    (zero_le_one.trans hB) (hs C) (sub_le_self _ (by positivity)) N

theorem ray_dir_bound_uniform (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, ∃ L : ℕ, 1 ≤ C ∧ ∀ d : Ideal (𝓞 K), d ≠ 0 →
      ∀ χ : MulChar (𝓞 K ⧸ d) ℂ, χ ≠ 1 → ∀ ξ, Realizes χ ξ →
        DirBound ξ (saving K) (C * (d.absNorm:ℝ)^L) := by
  obtain ⟨C,L,hC,hs⟩ := ray_smooth_uniform K
  obtain ⟨D,hD,hsharp⟩ := ray_desmooth K
  refine ⟨D*C,L,one_le_mul_of_one_le_of_one_le hD hC,fun d hd χ hχ ξ h => ?_⟩
  have hy : (1:ℝ) ≤ d.absNorm := by exact_mod_cast CMGold.absNorm_pos hd
  rw [mul_assoc]
  exact hsharp ξ (h.norm_le hd) _ (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hy))
    (hs d hd χ hχ ξ h)

theorem finite_ray_qL_nonzero (h : Realizes χ ξ) (hd : d ≠ 0) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1 ≤ s.re) : qLFunction ξ s ≠ 0 := by
  obtain ⟨F,hF,he⟩ := finite_ray_continuation h hd hχ
  obtain ⟨C,L,hC,hb⟩ := ray_dir_bound_uniform K
  obtain ⟨hδ,hu⟩ := saving_bounds K
  have hy : (1:ℝ) ≤ d.absNorm := by exact_mod_cast CMGold.absNorm_pos hd
  have hD : 1 ≤ C*(d.absNorm:ℝ)^L := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hy)
  have hA := qLFunction_analyticAt hδ hu hD (hb d hd χ hχ ξ h) (s:=s) (by linarith)
  have hS : {z : ℂ | 0 < z.re} ∈ nhds s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show s ∈ {z : ℂ | 0 < z.re} from zero_lt_one.trans_le hs)
  have hcast : Filter.Tendsto (fun t : ℝ => s+t) (nhdsWithin 0 (Set.Ioi 0)) (nhds s) := by
    have ht := (Complex.continuous_ofReal.continuousWithinAt (x := (0:ℝ)) (s := Set.Ioi 0)).tendsto
    simpa only [Complex.ofReal_zero,add_zero] using ht.const_add s
  have heq : qLFunction ξ s = F s := by
    apply tendsto_nhds_unique_of_eventuallyEq (hA.continuousAt.tendsto.comp hcast)
      ((hF.differentiableAt hS).continuousAt.tendsto.comp hcast)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 1 < (s+(t:ℂ)).re := by
      rw [Complex.add_re, Complex.ofReal_re]
      exact lt_add_of_le_of_pos hs ht
    exact (qLFunction_eq_LSeries (h.norm_le hd) ht').trans (he _ ht').symm
  rw [heq]
  exact finite_ray_nonzero h hd hF he hs

end
end MaynardFiniteRay

namespace MaynardHeckeBoundary

open NumberField Filter Topology Complex CMGold MaynardRiesz OAI.LargePrimeGaps Finset

variable {K : Type} [Field K] [NumberField K] {ξ : Ideal (𝓞 K) →*₀ ℂ}
    (hξ : ∀ I, ‖ξ I‖ ≤ 1) {δ D : ℝ}
    (hδ : 0 < δ) (hu : δ ≤ 1/2) (hD : 1 ≤ D) (hb : DirBound ξ δ D)
    (hl : ∀ ε : ℝ, 0<ε → ε≤1 → ∃ c : ℝ, 0<c ∧ ∀ σ t : ℝ, 1≤σ → σ≤2 →
      c/(|t|+2)^ε ≤ ‖qLFunction ξ ((σ:ℂ)+I*t)‖)

include hl in
private theorem line_of_lower (t : ℝ) : qLFunction ξ (1+I*t) ≠ 0 := by
  obtain ⟨c,hc,h⟩ := hl 1 zero_lt_one le_rfl
  have hp := (show 0 < c/(|t|+2)^(1:ℝ) by positivity).trans_le (h 1 t le_rfl (by norm_num))
  simpa only [ofReal_one] using norm_pos_iff.mp hp

include hξ hδ hu hD hb hl

theorem logRiesz_of_lower_analytic (s : ℂ) (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (logRiesz (qLFunction ξ)) s := by
  have h := (log_deriv_extension hξ (line_of_lower hl) hδ hu hD hb).1 s hs
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos (zero_lt_one.trans_le hs)
  have hs1 : s+1 ≠ 0 := Complex.ne_zero_of_re_pos (by rw [add_re,one_re]; linarith)
  exact h.div (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hs0 hs1)

theorem logRiesz_of_lower_bound (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      ‖iteratedDeriv n (logRiesz (qLFunction ξ)) ((σ:ℂ)+I*t)‖ ≤ A*(|t|+2)^(-(3/2:ℝ)) := by
  let ε := 1/(4*((n:ℝ)+1))
  have he : 0 < ε := by unfold ε; positivity
  have he1 : ε ≤ 1 := by
    unfold ε
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨c,hc,hlo⟩ := hl ε he he1
  obtain ⟨U,η,hU,hη,hup⟩ := deriv_qLFunction_norm_small_power K hδ hu he he1
  have hDpos := zero_lt_one.trans_le hD
  let B := U*(3*D)^ε
  have hB : 0 < B := by unfold B; positivity
  let r := min (min (1/4:ℝ) (min δ η/4)) (c/(2*B))
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1/4 := (min_le_left ..).trans (min_le_left ..)
  have hr2 : r ≤ min δ η/4 := (min_le_left ..).trans (min_le_right ..)
  have hBr : B*r ≤ c/2 := by
    have h : r ≤ c/(2*B) := min_le_right ..
    exact (mul_le_mul_of_nonneg_left h hB.le).trans_eq (by field_simp)
  let A := (n.factorial:ℝ)*(32*B/c)/r^n
  refine ⟨A,by unfold A; positivity,?_⟩
  intro σ t hσ huσ
  let T := |t|+2
  let P := T^ε
  have hT : 0 < T := by unfold T; positivity
  have hP : 1 ≤ P := Real.one_le_rpow (by unfold T; linarith [abs_nonneg t]) he.le
  have hg (w : ℂ) (hw : w ∈ Metric.closedBall ((σ:ℂ)+I*t) (r/P^2)) :
      AnalyticAt ℂ (qLFunction ξ) w ∧ ‖deriv (qLFunction ξ) w‖ ≤ B * 1 * P := by
    obtain ⟨hre,hw'⟩ := near_strip_geometry hσ huσ hP hr.le hr1 hr2 hw
    refine ⟨qLFunction_analyticAt hδ hu hD hb (by linarith only [hre,hδ,min_le_left δ η]), ?_⟩
    have hbase : D*(‖w‖+2) ≤ 3*D*T :=
      (mul_le_mul_of_nonneg_left hw' hDpos.le).trans_eq (by unfold T; ring)
    have hηw : 1-η ≤ w.re := by linarith only [hre,hη,min_le_right δ η]
    apply (hup ξ hξ hD hb w hηw).2.trans
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase he.le) hU.le).trans_eq ?_
    rw [Real.mul_rpow (by positivity) hT.le,← mul_assoc,mul_one]
  have hlow : c*1/P ≤ ‖qLFunction ξ ((σ:ℂ)+I*t)‖ := by
    rw [mul_one]
    exact hlo σ t hσ huσ
  have h := logRiesz_power_bound n hP zero_lt_one hc hB hr hr1 hBr
    (by simpa using hσ : 1 ≤ ((σ:ℂ)+I*t).re)
    (fun w hw => (hg w hw).1) (fun w hw => (hg w hw).2) hlow
  rw [show ((σ:ℂ)+I*t).im = t by simp] at h
  refine h.trans_eq ?_
  change A * P^(2*n+2) / T^2 = A*T^(-(3/2:ℝ))
  unfold P
  have hpow : ε*((2*n+2:ℕ):ℝ) = 1/2 := by unfold ε; push_cast; field_simp; ring
  rw [← Real.rpow_mul_natCast hT.le,hpow,← Real.rpow_natCast T 2,mul_div_assoc,
    ← Real.rpow_sub hT,show (1/2:ℝ)-((2:ℕ):ℝ) = -(3/2:ℝ) by norm_num]

theorem log_saving_of_lower (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop,
      ‖∑ I ∈ idealBall K ⌊x⌋₊, (vm I:ℂ)*ξ I‖ ≤ B*x/(Real.log x)^A := by
  choose C hC h using logRiesz_of_lower_bound hξ hδ hu hD hb hl
  have hdecay : StripDecay (logRiesz (qLFunction ξ)) C 1 := fun n σ t hs hu' => by
    simpa only [mul_one] using h n σ t hs hu'
  have hpolar : PolarSeries (qPrimeCoeff ξ) 0 (logRiesz (qLFunction ξ)) := by
    intro s hs
    rw [zero_mul, add_zero,logRiesz]
    exact congrArg (fun z => z/(s*(s+1)))
      ((log_deriv_extension hξ (line_of_lower hl) hδ hu hD hb).2 s hs).symm
  let d := (Module.finrank ℚ K:ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have ha (n : ℕ) : ‖qPrimeCoeff ξ n‖ ≤ d*Real.log n :=
    (norm_prime_coeff_le hξ n).trans (mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log hd)
  have hpos := prefixConstant_pos hC (2*A+1)
  refine ⟨8*prefixConstant C (2*A+1)+4*d+9,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1), eventually_log_rpow_le_rpow (2*A+1) zero_lt_one] with x hx hL hp
  have hl0 := zero_lt_one.trans_le hL
  have hh := sharp_saving hC le_rfl (logRiesz_of_lower_analytic hξ hδ hu hD hb hl)
    hdecay (fun _ hs => LSeriesSummable_qPrimeCoeff hξ hs) hpolar (by simp) hd ha hA hx hL
    (by simpa only [Real.rpow_one] using hp)
  rw [sum_idealBall_eq_sum_norm, show Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ from Icc_succ_left_eq_Ioc _ _]
  rw [zero_mul,sub_zero,mul_one,Real.rpow_neg hl0.le,← div_eq_mul_inv] at hh
  exact hh

end MaynardHeckeBoundary

namespace MaynardHeckeBoundary

open NumberField Complex CMGold MaynardClassChar MaynardFiniteRay MaynardIdealAnalytic

variable {K : Type} [Field K] [NumberField K]
variable {ξ : Ideal (𝓞 K) →*₀ ℂ}

def SquareControl (ξ : Ideal (𝓞 K) →*₀ ℂ) : Prop :=
  RealTwist ξ ∨ ∃ η : Ideal (𝓞 K) →*₀ ℂ, (∀ J, ‖η J‖ ≤ 1) ∧
    (∀ J, ξ J ≠ 0 → η J = ξ J^2) ∧ ∃ D : ℝ, 1 ≤ D ∧ DirBound η (saving K) D

theorem class_square_control (χ : Character K) : SquareControl (idealTwist χ) := by
  by_cases h : χ^2 = 1
  · exact Or.inl (idealTwist_real h)
  obtain ⟨D,hD,hb⟩ := class_dir_bound K
  refine Or.inr ⟨idealTwist (χ^2),norm_idealTwist _,?_,D,hD,hb _ h⟩
  intro J _
  rw [sq,idealTwist_mul,sq]
  rfl

theorem ray_square_control {d : Ideal (𝓞 K)} {χ : MulChar (𝓞 K ⧸ d) ℂ}
    (h : Realizes χ ξ) (hd : d ≠ 0) : SquareControl ξ := by
  by_cases hχ : χ^2 = 1
  · obtain ⟨ψ,hψ⟩ := square_descent hd h hχ
    by_cases hp : ψ = 1
    · left
      intro J hJ
      have hn : J ≠ 0 := fun hh => hJ (hh ▸ map_zero ξ)
      rw [← hψ J hJ,hp,idealTwist_apply _ hn,MonoidHom.one_apply]
    obtain ⟨D,hD,hb⟩ := class_dir_bound K
    exact Or.inr ⟨_,norm_idealTwist _,hψ,D,hD,hb _ hp⟩
  obtain ⟨C,L,hC,hb⟩ := ray_dir_bound_uniform K
  have h2 := h.mul h
  rw [← sq χ] at h2
  have hn : 1 ≤ (d.absNorm:ℝ) := by exact_mod_cast CMGold.absNorm_pos hd
  exact Or.inr ⟨ξ*ξ,h2.norm_le hd,(fun J _ => (sq (ξ J)).symm),_,
    one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hn),hb d hd _ hχ _ h2⟩

private theorem twist_upper (hξ : ∀ J, ‖ξ J‖ ≤ 1) {D : ℝ} (hD : 1 ≤ D)
    (hb : DirBound ξ (saving K) D) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, ∀ s : ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
      ‖qLFunction ξ s‖ ≤ B*(|t|+2)^ε ∧ ‖deriv (qLFunction ξ) s‖ ≤ B*(|t|+2)^ε := by
  obtain ⟨hδ,hu⟩ := saving_bounds K
  obtain ⟨C,η,hC,hη,hg⟩ := deriv_qLFunction_norm_small_power K hδ hu hε hε'
  have hD0 := zero_lt_one.trans_le hD
  refine ⟨C*(D*4)^ε,by positivity,fun t s hs ht => ?_⟩
  have h := hg ξ hξ hD hb s (by linarith)
  have hh : C * (D*(‖s‖+2))^ε ≤ C*(D*4)^ε*(|t|+2)^ε := by
    rw [mul_assoc,← Real.mul_rpow (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      ((mul_le_mul_of_nonneg_left ht hD0.le).trans_eq (by ring)) hε.le) hC.le
  exact ⟨h.1.trans hh,h.2.trans hh⟩

private theorem high_square (hξ : ∀ J, ‖ξ J‖ ≤ 1) (hc : SquareControl ξ)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ σ t : ℝ, 1 < σ → σ ≤ 2 → 1 ≤ |t| →
      1 ≤ ‖dedekindZeta K σ‖^3 * ‖qLFunction ξ (σ+I*t)‖^4 * (B*(|t|+2)^ε) := by
  have hn {σ t : ℝ} (hσ : 1 < σ) (hu : σ ≤ 2) :
      ‖(σ:ℂ)+2*I*t‖+2 ≤ 4*(|t|+2) := by
    apply (add_le_add_left (norm_le_abs_re_add_abs_im _) 2).trans
    norm_num [abs_mul, abs_of_nonneg (zero_le_one.trans hσ.le)]
    linarith [abs_nonneg t]
  rcases hc with hr | ⟨η,hη,hsq,D,hD,hb⟩
  · obtain ⟨B,v,hB,hv,hg⟩ := pole_strip_growth K hε hε'
    refine ⟨2*B,by positivity,fun σ t hσ hu ht => ?_⟩
    have hs : 1 < ((σ:ℂ)+2*I*t).re := by simpa using hσ
    have ha : 1 ≤ ‖(σ:ℂ)+2*I*t-1‖ := by
      apply le_trans _ (abs_im_le_norm _)
      simp [abs_mul]
      linarith
    have h₂ := ((hg _ (by linarith : 1 - v ≤ ((σ:ℂ)+2*I*t).re)).2 t (hn hσ hu)).2 hs
    have hz := qLSeries_three_four_one hξ norm_idealOne_le_one hr.square hσ t
    rw [qDirCoeff_idealOne,LSeries_qRepCount_eq_dedekindZeta,LSeries_qRepCount_eq_dedekindZeta,
      ← qLFunction_eq_LSeries hξ (by simpa using hσ : 1 < ((σ:ℂ)+I*t).re)] at hz
    refine hz.trans (mul_le_mul_of_nonneg_left (h₂.trans ?_) (by positivity))
    have ht2 : 1+1/‖(σ:ℂ)+2*I*t-1‖ ≤ 2 := by
      linarith [one_div_le_one_div_of_le zero_lt_one ha]
    exact (mul_le_mul_of_nonneg_left ht2 (by positivity : 0 ≤ B*(|t|+2)^ε)).trans_eq (by ring)
  obtain ⟨B,hB,hg⟩ := twist_upper hη hD hb hε hε'
  refine ⟨B,hB,fun σ t hσ hu _ => ?_⟩
  have hs : 1 < ((σ:ℂ)+2*I*t).re := by simpa using hσ
  have hz := qLSeries_three_four_one hξ hη hsq hσ t
  rw [LSeries_qRepCount_eq_dedekindZeta,← qLFunction_eq_LSeries hη hs,
    ← qLFunction_eq_LSeries hξ (by simpa using hσ : 1 < ((σ:ℂ)+I*t).re)] at hz
  exact hz.trans (mul_le_mul_of_nonneg_left (hg t _ hs.le (hn hσ hu)).1 (by positivity))

private theorem low_twist (hnz : ∀ s : ℂ, 1 ≤ s.re → qLFunction ξ s ≠ 0)
    (hd : ∀ s : ℂ, 1 ≤ s.re → DifferentiableAt ℂ (qLFunction ξ) s) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 → |t| ≤ 1 → c ≤ ‖qLFunction ξ (σ+I*t)‖ := by
  let S := Metric.closedBall (0:ℂ) 3 ∩ {s : ℂ | 1 ≤ s.re}
  have hcompact : IsCompact S :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_re)
  have hne : S.Nonempty := ⟨1,by norm_num [S,Metric.mem_closedBall]⟩
  have hc : ContinuousOn (fun s => ‖qLFunction ξ s‖) S :=
    fun s hs => (hd s hs.2).continuousAt.norm.continuousWithinAt
  obtain ⟨w,hw,hmin⟩ := hcompact.exists_isMinOn hne hc
  refine ⟨‖qLFunction ξ w‖,norm_pos_iff.mpr (hnz _ hw.2),fun σ t hσ hσ' ht => hmin ?_⟩
  refine ⟨?_,by simpa using hσ⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (norm_le_abs_re_add_abs_im _).trans
  simp [abs_of_nonneg (zero_le_one.trans hσ)]
  linarith

theorem shifted_lower {F : ℂ → ℂ} {Y σ t : ℝ} (hY : 1296 < Y)
    (hσ : 1 ≤ σ) (hσ' : σ ≤ 2)
    (hd : ∀ s : ℂ, 1 ≤ s.re → DifferentiableAt ℂ F s)
    (hder : ∀ s : ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv F s‖ ≤ Y)
    (hl : ∀ τ : ℝ, 1+1/Y^9 ≤ τ → τ ≤ 2 → 6/Y^8 ≤ ‖F (τ+I*t)‖) :
    1/Y^8 ≤ ‖F (σ+I*t)‖ := by
  have hY0 : 0 < Y := by linarith
  let d := 1/Y^9
  let τ := max σ (1+d)
  have hd0 : 0 < d := by unfold d; positivity
  have hd1 : d ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by linarith : 1 ≤ Y))
  have hστ : σ ≤ τ := le_max_left ..
  have hτ : 1 ≤ τ := hσ.trans hστ
  have hτ' : τ ≤ 2 := max_le hσ' (by linarith)
  have hnear : τ - σ ≤ d := sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))
  let S := {s : ℂ | 1 ≤ s.re} ∩ Metric.closedBall 0 (4*(|t|+2)-2)
  have hconv : Convex ℝ S := (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
  have hmem (x : ℝ) (h : 1 ≤ x) (h' : x ≤ 2) : (x:ℂ)+I*t ∈ S := by
    refine ⟨by simpa using h, ?_⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (norm_le_abs_re_add_abs_im _).trans
    simp [abs_of_nonneg (zero_le_one.trans h)]
    linarith [abs_nonneg t]
  have hb (s : ℂ) (hs : s ∈ S) : ‖deriv F s‖ ≤ Y := by
    have hn := hs.2
    rw [Metric.mem_closedBall,dist_zero_right] at hn
    exact hder s hs.1 (by linarith)
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (𝕜:=ℂ)
    (fun _ hs => hd _ hs.1) hb hconv (hmem σ hσ hσ') (hmem τ hτ hτ')
  have hdist : ‖((τ:ℂ)+I*t)-(σ+I*t)‖ = τ-σ := by
    rw [add_sub_add_right_eq_sub, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hστ)]
  rw [hdist] at hlip
  have hdiff := hlip.trans (mul_le_mul_of_nonneg_left hnear hY0.le)
  rw [show Y*d=1/Y^8 by unfold d; field_simp] at hdiff
  have hlo := hl τ (le_max_right ..) hτ'
  have htri := norm_add_le (F (τ+I*t)-F (σ+I*t)) (F (σ+I*t))
  rw [sub_add_cancel] at htri
  have hp : 0 < 1/Y^8 := by positivity
  rw [show 6/Y^8 = 6*(1/Y^8) by ring] at hlo
  linarith only [hdiff,hlo,htri,hp]

theorem zeta_right_estimate (K : Type) [Field K] [NumberField K] :
    ∃ A : ℝ, 0 < A ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 → ‖dedekindZeta K σ‖ ≤ A / (σ-1) := by
  obtain ⟨B,η,hB,hη,hg⟩ := pole_strip_growth K zero_lt_one le_rfl
  refine ⟨4*B,by positivity,fun σ hσ hu => ?_⟩
  have h0 : 0 < σ-1 := by linarith
  have hnorm : ‖(σ:ℂ)‖+2 ≤ 4*(|(0:ℝ)|+2) := by
    rw [norm_real,Real.norm_of_nonneg (by linarith),abs_zero]
    linarith
  have h := ((hg σ (by simpa using (show 1-η ≤ σ by linarith))).2 0 hnorm).2 hσ
  rw [abs_zero,zero_add,Real.rpow_one,←Complex.ofReal_one,←Complex.ofReal_sub,norm_real,
    Real.norm_of_nonneg h0.le] at h
  have h1 : 1 ≤ 1/(σ-1) := (one_le_div h0).mpr (by linarith)
  apply h.trans
  exact (mul_le_mul_of_nonneg_left (add_le_add_left h1 (1/(σ-1)))
    (by positivity : 0 ≤ B*2)).trans_eq (by ring)

theorem fixed_twist_lower (hξ : ∀ J, ‖ξ J‖ ≤ 1)
    {D : ℝ} (hD : 1 ≤ D) (hb : DirBound ξ (saving K) D)
    (hc : SquareControl ξ) (hn : ∀ s : ℂ, 1 ≤ s.re → qLFunction ξ s ≠ 0)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      c/(|t|+2)^ε ≤ ‖qLFunction ξ ((σ:ℂ)+I*t)‖ := by
  obtain ⟨hδ,hu⟩ := saving_bounds K
  have hd (s : ℂ) (hs : 1 ≤ s.re) : DifferentiableAt ℂ (qLFunction ξ) s :=
    qLFunction_differentiableAt hδ hu hD hb (by linarith)
  obtain ⟨c,hc0,hlo⟩ := low_twist hn hd
  obtain ⟨A,hA,hzeta⟩ := zeta_right_estimate K
  obtain ⟨B,hB,hupper⟩ := twist_upper hξ hD hb (by positivity : 0 < ε/8) (by linarith)
  obtain ⟨C,hC,htriple⟩ := high_square hξ hc (by positivity : 0 < ε/8) (by linarith)
  let M := 1297+A+B+C
  have hM : 1296 < M := by unfold M; linarith
  have hM0 : 0 < M := by linarith
  refine ⟨min c (1/M^8),by positivity,fun σ t hσ hσ' => ?_⟩
  let T := |t|+2
  let P := T^(ε/8)
  have hT : 1 ≤ T := by unfold T; linarith [abs_nonneg t]
  have hT0 := zero_lt_one.trans_le hT
  have hP : 1 ≤ P := Real.one_le_rpow hT (by positivity)
  have hP0 := zero_lt_one.trans_le hP
  rcases le_total |t| 1 with ht|ht
  · exact ((div_le_self (by positivity) (Real.one_le_rpow hT hε.le)).trans (min_le_left ..)).trans
      (hlo σ t hσ hσ' ht)
  have hY := hM.trans_le (le_mul_of_one_le_right hM0.le hP)
  have hder (s : ℂ) (hs : 1 ≤ s.re) (hl : ‖s‖+2 ≤ 4*T) :
      ‖deriv (qLFunction ξ) s‖ ≤ M*P :=
    (hupper t s hs hl).2.trans (mul_le_mul_of_nonneg_right (by unfold M;linarith) hP0.le)
  have sample (τ : ℝ) (hτ : 1+1/(M*P)^9 ≤ τ) (hu' : τ ≤ 2) :
      6/(M*P)^8 ≤ ‖qLFunction ξ (τ+I*t)‖ := by
    have hτ0 : 1 < τ := (lt_add_of_pos_right _ (by positivity)).trans_le hτ
    have hτ1 : 1/(M*P)^9 ≤ τ-1 := by linarith
    apply sample_root (norm_nonneg _) (norm_nonneg _) (by positivity) hY
      (htriple τ t hτ0 hu' ht)
    · exact (hzeta τ hτ0 hu').trans (div_le_div₀ (by positivity)
        ((show A ≤ M by unfold M;linarith).trans (le_mul_of_one_le_right hM0.le hP))
        (by positivity) hτ1)
    · exact mul_le_mul_of_nonneg_right (by unfold M; linarith) hP0.le
  apply le_trans _ (shifted_lower hY hσ hσ' hd hder sample)
  have hp : P^8 = T^ε := by
    unfold P
    rw [← Real.rpow_mul_natCast hT0.le,show (ε/8)*((8:ℕ):ℝ)=ε by norm_num]
  rw [mul_pow,hp,← div_div]
  exact div_le_div_of_nonneg_right (min_le_right ..) (by positivity)

open Filter

theorem class_twist_log_saving {χ : Character K} (hχ : χ ≠ 1) (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop,
      ‖∑ J ∈ idealBall K ⌊x⌋₊, (vm J:ℂ)*idealTwist χ J‖ ≤ B*x/(Real.log x)^A := by
  obtain ⟨D,hD,hb⟩ := class_dir_bound K
  obtain ⟨hδ,hu⟩ := saving_bounds K
  have hl := fixed_twist_lower (norm_idealTwist χ) hD (hb χ hχ)
    (class_square_control χ) (fun _ hs => nonprincipal_class_nonzero hχ hs)
  exact log_saving_of_lower (norm_idealTwist χ) hδ hu hD (hb χ hχ) hl A hA

theorem finite_ray_log_saving {d : Ideal (𝓞 K)} {χ : MulChar (𝓞 K ⧸ d) ℂ}
    (h : Realizes χ ξ) (hd : d ≠ 0) (hχ : χ ≠ 1) (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop,
      ‖∑ J ∈ idealBall K ⌊x⌋₊, (vm J:ℂ)*ξ J‖ ≤ B*x/(Real.log x)^A := by
  obtain ⟨C,L,hC,hb⟩ := ray_dir_bound_uniform K
  obtain ⟨hδ,hu⟩ := saving_bounds K
  have hn : 1 ≤ (d.absNorm:ℝ) := by exact_mod_cast CMGold.absNorm_pos hd
  have hD := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (n:=L) hn)
  have hl := fixed_twist_lower (h.norm_le hd) hD (hb d hd χ hχ ξ h)
    (ray_square_control h hd) (fun _ hs => finite_ray_qL_nonzero h hd hχ hs)
  exact log_saving_of_lower (h.norm_le hd) hδ hu hD (hb d hd χ hχ ξ h) hl A hA

end MaynardHeckeBoundary
