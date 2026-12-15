import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.HBTheta

/- Adapted under Apache-2.0 from @gfhdhytghd, Goldbach-Proofs
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b2a343c18a578b18e8350e71caf5dbe8dd171e4b/lean/Conjectures/Goldbach/PortWangSieveSbbSameBandPairLowerPremise/HBLow.lean
Half-window endpoint and its prime sum at the new spectral level. -/
/- HBCharacter -/
section

/-!
Orthogonality in the short modulus range. The kernel calculation adapts
logtrusoul's Dyadic2kLitHighModulusRemainingFreqBound.SubrootBilinear
(hbKernel_eq_nonprincipal_sum), Goldbach-Proofs revision
64cc7901a8629e7d3865e45143b165b6924d9e6c, Apache-2.0.
The character is lifted to the product with the target. This removes
non-coprime primes at both cutoffs in a single character estimate.
-/

open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical
noncomputable section
namespace BB.WinCount
open Wang2.Pack (Weight clean clean_apply)
open BB.WinBlocks

variable {k L d : ℕ}
private lemma kernel_sum {H r : ℕ} [NeZero r] (hcop : H.Coprime r) (x : ℕ) :
    (hbKernel H r x : ℂ) =
      ((r.totient : ℂ)⁻¹) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => 1 < χ.conductor),
          χ ((H : ZMod r)⁻¹) * χ (x : ZMod r) := by
  have ha : IsUnit (H : ZMod r) := (ZMod.isUnit_iff_coprime H r).mpr hcop
  have hφ : (r.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos r)).ne'
  rw [nonprincipal_character_sum ha (x : ZMod r)]
  have hmod : ((H : ZMod r) = (x : ZMod r)) ↔ (x % r = H % r) := by
    rw [ZMod.natCast_eq_natCast_iff', eq_comm]
  have hunit : IsUnit (x : ZMod r) ↔ x.Coprime r := ZMod.isUnit_iff_coprime x r
  unfold hbKernel
  simp only [hmod, hunit]
  split_ifs <;> push_cast <;> field_simp [hφ] <;> ring

private lemma center_bound [NeZero d] (hc : L.Coprime d) (F : Weight) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ n ∈ (Ico 1 L).filter Odd, (F n : ℂ) * χ (n : ZMod d)‖ ≤ b) :
    |hbCentered L d F| ≤ b := by
  let S := (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => 1 < χ.conductor)
  have he : (hbCentered L d F : ℂ) = (d.totient : ℂ)⁻¹ *
      ∑ χ ∈ S, χ ((L : ZMod d)⁻¹) *
        ∑ n ∈ (Ico 1 L).filter Odd, (F n : ℂ) * χ (n : ZMod d) := by
    simp only [hbCentered,Complex.ofReal_sum,Complex.ofReal_mul,kernel_sum hc,mul_sum]
    rw [sum_comm (s:=S)]
    refine sum_congr rfl (fun _ _ => sum_congr rfl ?_)
    intros
    ring
  have hc' : S.card ≤ d.totient := by
    apply (card_le_univ S).trans
    rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hφ : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, he, norm_mul, norm_inv, Complex.norm_natCast]
  apply (inv_mul_le_iff₀ hφ).mpr
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => b) ?_).trans ?_)
  · intro χ hχ
    have hn : χ ≠ 1 := by
      intro ht
      have ht' := (mem_filter.mp hχ).2
      simp [ht,DirichletCharacter.conductor_one] at ht'
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)).trans
      (h χ hn)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc') hb

private lemma center_moment [NeZero d] (s : Site k L) (χ : DirichletCharacter ℂ d) :
    (∑ n ∈ (Ico 1 L).filter Odd, ((core L (clean L thetaWeight)) n : ℂ) * χ (n : ZMod d)) =
      ∑ n ∈ Ioc (lo L) (hi L), χ.changeLevel (dvd_mul_right d L) (n : ZMod (d*L)) *
        (thetaWeight n : ℂ) := by
  have sub : Ioc (lo L) (hi L) ⊆ Ico 1 L := by
    intro n hn
    obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
    exact mem_Ico.mpr ⟨by omega,hn₂.trans_lt (hi_lt s.pos)⟩
  rw [sum_filter]
  rw [← sum_subset sub (fun n _ hn => by simp [core,cut_apply,hn])]
  refine sum_congr rfl fun n hn => ?_
  rw [changeLevel_natCast_mul_level,core,cut_apply,ite_eq_left hn,clean_apply]
  by_cases h : L.Coprime n
  · have ho : Odd n := Nat.coprime_two_right.mp (Nat.Coprime.of_dvd_right
      (even_iff_two_dvd.mp s.even) h.symm)
    rw [ite_eq_left ho,ite_eq_left h,ite_eq_left h.symm,mul_comm]
  simp [h,show ¬ n.Coprime L from fun h' => h h'.symm]

private lemma prefix_eq {m : ℕ} (χ : DirichletCharacter ℂ m) (X : ℕ) :
    (∑ n ∈ range (X+1), χ (n : ZMod m) * (thetaWeight n : ℂ)) =
      ∑ p ∈ (range (X+1)).filter Nat.Prime, χ (p : ZMod m) * (Real.log p : ℂ) := by
  rw [sum_filter]
  refine sum_congr rfl fun n _ => ?_
  rw [theta_apply]
  split <;> simp

private lemma price_lift {H X : ℕ} {C : ℝ}
    (hC : 0 < C) (hd : 0 < d) (hl : 0 < L)
    (hdH : d ≤ H) (hlH : L ≤ H) (hx : 2 ≤ X) (hxH : X ≤ H) :
    C * Real.sqrt (X:ℝ) * Real.log (2 * ((d*L:ℕ):ℝ) * X)^2 ≤
      16*C * Real.sqrt (H:ℝ) * Real.log H ^ 2 := by
  rw [Nat.cast_mul]
  have hH : 2 ≤ (H:ℝ) := by exact_mod_cast hx.trans hxH
  have hm : 1 ≤ 2*(d*L:ℝ)*X := by
    have h₁ : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    have h₂ : 1 ≤ (L:ℝ) := by exact_mod_cast hl
    have h₃ : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num)
        (one_le_mul_of_one_le_of_one_le h₁ h₂)) h₃
  have hu : 2*(d*L:ℝ)*X ≤ (H:ℝ)^4 := by
    rw [show (H:ℝ)^4 = H*(H*H:ℝ)*H by ring]
    gcongr
  have hu' := Real.log_le_log (zero_lt_one.trans_le hm) hu
  rw [Real.log_pow] at hu'
  calc
    _ ≤ C * Real.sqrt (H:ℝ) * (((4:ℕ):ℝ) * Real.log H)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hxH)) hC.le)
        (pow_le_pow_left₀ (Real.log_nonneg hm) hu' 2) (sq_nonneg _) (by positivity)
    _ = _ := by push_cast; ring

theorem low_centered (hgrh : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k L d : ℕ}, Site k L → 200000 ≤ L →
      0 < d → d ≤ 2^k → L.Coprime d →
      |hbCentered L d (core L (clean L thetaWeight))| ≤
        C * Real.sqrt ((2^k:ℕ):ℝ) * Real.log ((2^k:ℕ):ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := Dyadic2k.P3star.grh_primeWeighted_prefix_nonprincipal hgrh
  refine ⟨32*C,by positivity,?_⟩
  intro k L d s hb hd hdk hco
  have hlo : 2 ≤ lo L := by unfold lo; omega
  have hhi : lo L ≤ hi L := by unfold lo hi; omega
  have hhi' := (hi_lt s.pos).le.trans s.high
  let _ : NeZero d := ⟨hd.ne'⟩
  let _ : NeZero (d*L) := ⟨(Nat.mul_pos hd s.pos).ne'⟩
  refine center_bound hco _ (by positivity) ?_
  intro χ hχ
  have hχ' := mt (DirichletCharacter.changeLevel_eq_one_iff (χ:=χ) (dvd_mul_right d L)).mp hχ
  have he : Ioc (lo L) (hi L) = Ico (lo L + 1) (hi L + 1) := by
    ext n
    rw [mem_Ioc,mem_Ico]
    omega
  rw [center_moment s χ,he,sum_Ico_eq_sub _ (Nat.succ_le_succ hhi),prefix_eq,prefix_eq]
  have hupper := (h _ _ hχ' (hi L) (hlo.trans hhi)).trans
    (price_lift hC hd s.pos hdk s.high (hlo.trans hhi) hhi')
  have hlower := (h _ _ hχ' (lo L) hlo).trans
    (price_lift hC hd s.pos hdk s.high hlo (hhi.trans hhi'))
  refine (norm_sub_le _ _).trans ((add_le_add hupper hlower).trans_eq ?_)
  ring

end BB.WinCount
end

end

/- HBLow -/
section

/-!
The low-modulus branch. The absolute summation uses the support argument
of WeakChenLi2026S2SieveLower.LongFactors (alias
PortWangSieveS2SecondCutoffBaseLower.LongFactors), Goldbach-Proofs
64cc7901a8629e7d3865e45143b165b6924d9e6c, Apache-2.0.
Here the short support alone pays for the GRH error, so no decomposition
of the modulus weight is required.
-/

open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical
noncomputable section
namespace BB.WinCount
open Wang2.Pack (Weight clean Small Capped save assess)
open BB.WinBlocks

theorem theta_low (hgrh : DirichletGRH) (a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Site k L → ∀ w : Weight,
      Wang2.Pack.Unit L w → Small 1 w → Capped (2^k) 0.49501 w →
      |probe (2^k) L w (clean L thetaWeight)| ≤ save (2^k) a := by
  obtain ⟨C,hC,h⟩ := low_centered hgrh
  filter_upwards [dyadic.eventually r6_large,r6_slow 1,logs.eventually_ge_atTop 1,
    dyadic.eventually (eventually_ge_atTop 400000),
    casting.eventually (abl_eventually_logPower_mul_le_rpow 2 (C:=C)
      hC (η:=0.001) (by norm_num)),
    casting.eventually (abl_eventually_logPower_mul_le_rpow a (C:=1)
      (by norm_num) (η:=0.001) (by norm_num))]
    with k hh hs hl hlarge hcp hap L s w hu hz hw
  let H := (2^k:ℕ)
  have : R6Large H := hh
  have he : 0 < Real.log H := zero_lt_one.trans_le hl
  have hL : 200000 ≤ L := by have := s.low; omega
  have hc : R6Up H (C * Real.log H ^ 2) 0.001 := ⟨by positivity,hcp⟩
  have hv : R6Up H (Real.log H ^ a) 0.001 := ⟨by positivity,by simpa only [one_mul] using hap⟩
  have hH : R6Up H H 1 := ⟨by positivity,by simp⟩
  let S := (Icc 1 H).filter fun d => w d ≠ 0
  let F := core L (clean L thetaWeight)
  let f (d : ℕ) := w d * hbCentered L d F
  have heq : probe H L w (clean L thetaWeight) = ∑ d ∈ S, f d := by
    symm
    refine sum_subset (filter_subset _ _) (fun d hd hn => ?_)
    exact mul_eq_zero_of_left (not_not.mp (fun h' => hn (mem_filter.mpr ⟨hd,h'⟩))) _
  have hm : R6Up H S.card 0.49501 :=
    mass_card (fun i hi => ⟨(mem_Icc.mp (mem_filter.mp hi).1).1,hw i (mem_filter.mp hi).2⟩)
  have hf (i : ℕ) (hi : i ∈ S) : R6Up H |f i| (r6ι+(0.001+1*(1/2))) := by
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    obtain ⟨hi₀,hi₁⟩ := mem_Icc.mp hi
    unfold f
    rw [abs_mul]
    refine ((tau_bound hs hi₀ hi₁).of_le (abs_nonneg _) (by simpa using hz i)).times
      ((hc.times hH.root).of_le (abs_nonneg _) ?_)
    exact (h s hL hi₀ hi₁ (hu _ hn)).trans_eq (by dsimp [H]; ring)
  rw [heq]
  exact (le_div_iff₀ (by positivity)).mpr
    ((((sum_up hm hf).times hv).raise (b:=1) (by norm_num [r6ι])).le.trans_eq
      (Real.rpow_one _))

end BB.WinCount
end

end
