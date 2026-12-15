import Conjectures.Goldbach.Anon16Fermat5p43.RPair
import Conjectures.Goldbach.Anon16Fermat5p43.RKernel
import Conjectures.Goldbach.Anon16Fermat5p43.RDisc
import Conjectures.Goldbach.Anon16Fermat5p43.BReal

/- Pair inverse Hecke characters, retaining the real part of each Euler coefficient.
   Adapted from Anon16Fermat5p29.Part2Characters and Part2Detect. -/
noncomputable section
namespace F543Real
open NumberField Ideal IsDedekindDomain InfinitePlace
open Fermat529.HalfPlane Fermat543.Bounds Fermat543.Analytic
open OAI.NumberTheory.Transcendence.Arith
open scoped Real Topology Classical nonZeroDivisors

theorem logBound : Real.log |(discr K : ℝ)| ≤ 80 := by
  apply (Real.log_le_iff_le_exp (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))).mpr
  have h : |(discr K : ℝ)| ≤ 43^20 := by
    have h' : |discr K| ≤ 43^20 := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast discr_bound
    exact_mod_cast h'
  rw [show (80:ℝ) = (↑(80:ℕ):ℝ) * 1 by norm_num, Real.exp_nat_mul]
  apply h.trans
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2718/1000)
    (by linarith [Real.exp_one_gt_d9] : (2718:ℝ)/1000 ≤ Real.exp 1) 80)
  norm_num

theorem arch21 : commonArch K (11/10) ≤ 16 := by
  have ht (w : InfinitePlace K) : archTerm w (11/10) ≤ -1.2 := by
    rw [archTerm,ite_eq_left (IsTotallyReal.isReal w)]
    have hc : 2.719 * ((11/10/2:ℝ)+1) / π ≤ 1.4 :=
      (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_d20])
    linarith [psi_shift (by norm_num : (0:ℝ) < 11/10/2),
      log_est (by norm_num : 0 < (11/10/2:ℝ)+1) Real.pi_pos]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ => ht v)
  rw [Finset.sum_const,Finset.card_univ,card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyReal.nrComplexPlaces_eq_zero,add_zero,← IsTotallyReal.finrank,degree,nsmul_eq_mul] at hs
  unfold commonArch
  norm_num at hs
  linarith [logBound]

abbrev Small : Prop := ∀ {I : (Ideal R)⁰}, (I:Ideal R).IsPrime →
  Ideal.absNorm (I:Ideal R) ≤ 12100 → (I:Ideal R).IsPrincipal

variable {χ : ClassGroup R →* ℂˣ}

lemma weight_le (i : Powers K) : |weight χ i| ≤ 1 := by
  have hh := norm_value (Nat.card_pos (α:=ClassGroup R)) χ
    (fun c => by rw [pow_card_eq_one',map_one]) (ClassGroup.mk0 (powerIdeal i))
  exact (Complex.abs_re_le_norm _).trans hh.le

lemma initR {u v : ℝ}
    (hu : HasSum (fun i : Powers K => term i (11/10)) u)
    (hv : HasSum (fun i : Powers K => weight χ i * term i (11/10)) v) : 0 ≤ u + v := by
  apply (hu.add hv).nonneg
  intro i
  have h := (abs_le.mp (weight_le (χ:=χ) i)).1
  nlinarith [mul_le_mul_of_nonneg_right h (term_nonneg i (11/10))]

lemma diffR {F G : ℂ → ℂ} {x a u v : ℝ}
    (he : F x = ↑(a + 1 / (x-1) - u)) (he' : G x = ↑(a - v))
    (hu : HasSum (fun i : Powers K => term i x) u)
    (hv : HasSum (fun i : Powers K => weight χ i * term i x) v) :
    HasSum (fun i : Powers K => (1 - weight χ i) * term i x)
      ‖F x - G x - 1 / ((x:ℂ)-1)‖ := by
  have ht : HasSum (fun i : Powers K => (1 - weight χ i) * term i x) (u - v) := by
    simp only [sub_mul,one_mul]
    exact hu.sub hv
  have hp : 0 ≤ u - v := by
    apply ht.nonneg
    intro i
    exact mul_nonneg (sub_nonneg.mpr (abs_le.mp (weight_le i)).2) (term_nonneg _ _)
  rw [he,he',show ((↑(a + 1 / (x-1) - u) : ℂ) - ↑(a - v) - 1 / ((x:ℂ)-1)) =
    -↑(u-v) by push_cast; ring,norm_neg,Complex.norm_of_nonneg hp]
  exact ht

lemma termR (hs : Small) (i : Powers K) {x : ℝ} (hx : 2 ≤ x) :
    Real.exp (Real.log 12100 * x) * ((1 - weight χ i) * term i x) ≤
    Real.exp (Real.log 12100 * 2) * ((1 - weight χ i) * term i 2) := by
  by_cases h : absNorm (powerIdeal i : Ideal R) ≤ 12100
  · let J : (Ideal R)⁰ := ⟨i.1.asIdeal, mem_nonZeroDivisors_of_ne_zero i.1.ne_bot⟩
    have hp : 0 < absNorm (J:Ideal R) := absNorm_pos_of_nonZeroDivisors J
    change absNorm ((J : Ideal R)^(i.2+1)) ≤ 12100 at h
    rw [map_pow] at h
    have hl := (Nat.le_self_pow (by omega : i.2+1 ≠ 0) (absNorm (J:Ideal R))).trans h
    have he : ClassGroup.mk0 J = 1 := (ClassGroup.mk0_eq_one_iff J.2).mpr (hs i.1.isPrime hl)
    have hh : weight χ i = 1 := by
      unfold weight twist
      change (χ (ClassGroup.mk0 (J^(i.2+1))) : ℂ).re = 1
      rw [map_pow,he,one_pow,map_one,Units.val_one,Complex.one_re]
    simp [hh]
  have hl : Real.log 12100 ≤ logNorm i := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast le_of_not_ge h
  have hp : 0 ≤ 1 - weight χ i := sub_nonneg.mpr (abs_le.mp (weight_le i)).2
  have hq : 1 ≤ i.1.asIdeal.absNorm :=
    absNorm_pos_of_nonZeroDivisors ⟨i.1.asIdeal, mem_nonZeroDivisors_of_ne_zero i.1.ne_bot⟩
  have hm : 0 ≤ Real.log (i.1.asIdeal.absNorm : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hq)
  have he (y : ℝ) : Real.exp (Real.log 12100 * y) * ((1 - weight χ i) * term i y) =
      ((1 - weight χ i) * Real.log (i.1.asIdeal.absNorm : ℝ)) *
        Real.exp ((Real.log 12100 - logNorm i) * y) := by
    unfold term
    rw [sub_mul (Real.log 12100), sub_eq_add_neg (Real.log 12100 * y), Real.exp_add]
    ring
  rw [he,he]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp hm)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx (sub_nonpos.mpr hl))

set_option maxHeartbeats 1200000 in
theorem pid_of_small (small : Small) : IsPrincipalIdealRing R := by
  let := Fintype.ofFinite (ClassGroup R)
  apply card_classGroup_eq_one_iff.mp
  refine Fintype.card_eq_one_iff.mpr ⟨1,fun g => ?_⟩
  by_contra hne
  obtain ⟨χ,hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (ClassGroup R) ℂ hne
  have hχ₀ : χ ≠ 1 := by rintro rfl; exact hχ rfl
  have hc : ∀ ψ : CFT.Hecke K, (∀ v, ψ.Unramified v) → (∀ w, ψ.parityBit w = 0) →
      ψ⁻¹ = ψ → CompletionData ψ := by
    intro ψ hu hp hi
    obtain ⟨H,hd,hs,⟨C,_,hC⟩,he⟩ := completed_exists ψ hu hp hi
    exact ⟨H,hd,hs,⟨C,0,fun z _ => hC z⟩,he⟩
  obtain ⟨F,hf,he⟩ := compare_one hc 1 (by simp)
  obtain ⟨G,hg,he'⟩ := Fermat543.Analytic.compare (Nat.card_pos (α:=ClassGroup R)) χ hχ₀
    (fun c => by rw [pow_card_eq_one',map_one])
  have hh (x : ℝ) (hx : 11/10 ≤ x) :
      ∃ u v : ℝ, F x = ↑(commonArch K x + 1 / (x-1) - u) ∧
        G x = ↑(commonArch K x - v) ∧
        HasSum (fun i : Powers K => term i x) u ∧
        HasSum (fun i : Powers K => weight χ i * term i x) v := by
    obtain ⟨v,hv,hv'⟩ := he' x hx
    refine ⟨_,v,?_,hv,(summable_term hx).hasSum,hv'⟩
    simpa [sign] using he x hx
  obtain ⟨u,v,hu,hv,hu',hv'⟩ := hh (11/10) le_rfl
  rw [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_ofNat] at hu hv
  apply poleNR (n:=12100) (by decide) hf hg hu hv
  · have hp := (hf (11/10) (by norm_num)).2
    have hp' := (hg (11/10) (by norm_num)).2
    rw [hu,Complex.ofReal_re] at hp
    rw [hv,Complex.ofReal_re] at hp'
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 2)
      (by norm_num : (0:ℝ) ≤ 26/576)) (show 26/576*(24+3/5*42)^2 < Real.sqrt (12100:ℕ) by
        rw [Real.lt_sqrt (by norm_num)]; norm_num)
    · linarith
    · linarith [arch21,initR hu' hv']
  obtain ⟨u₂,v₂,hu₂,hv₂,hu₂',hv₂'⟩ := hh 2 (by norm_num)
  refine ⟨Real.exp (Real.log 12100 * 2) *
    ‖F (↑(2:ℝ)) - G (↑(2:ℝ)) - 1 / ((↑(2:ℝ):ℂ)-1)‖, fun x hx => ?_⟩
  obtain ⟨uₓ,vₓ,huₓ,hvₓ,huₓ',hvₓ'⟩ := hh x (by linarith)
  norm_num only [Nat.cast_ofNat]
  exact hasSum_le (fun i => termR small i hx)
    ((diffR huₓ hvₓ huₓ' hvₓ').mul_left _) ((diffR hu₂ hv₂ hu₂' hv₂').mul_left _)
end F543Real
end
