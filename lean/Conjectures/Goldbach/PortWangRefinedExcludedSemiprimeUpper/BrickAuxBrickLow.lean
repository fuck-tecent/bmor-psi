import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBrickChar

/- BrickAuxBrickLow -/
section

/-!
Small moduli for a full prime rectangle. The orthogonality calculation and
the summation over the modulus support adapt our previous
PortWangSieveSbbSameBandPairLowerPremise.HBLow (HBCharacter and HBLow).
The former follows logtrusoul's
Dyadic2kLitHighModulusRemainingFreqBound.SubrootBilinear, the latter
WeakChenLi2026S2SieveLower.LongFactors, goldbach-proofs
64cc7901a8629e7d3865e45143b165b6924d9e6c, Apache-2.0.
The kernel is evaluated at the product of every tuple, without imposing
an upper bound by the target.
-/

open Goldbach.Dyadic2k.HighModulus Finset Filter
open Wang2.Pack (Weight Small Capped save)
open BB.Blocks
open scoped Classical
noncomputable section
namespace EXBrick.Brick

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

private theorem err_le {r L d : ℕ} [NeZero d] (z : Brick r) (hc : L.Coprime d)
    {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ q ∈ z.points L, χ (val q : ZMod d)‖ ≤ b) :
    |z.err L d| ≤ b := by
  let S := (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => 1 < χ.conductor)
  have he : (z.err L d : ℂ) = (d.totient : ℂ)⁻¹ *
      ∑ χ ∈ S, χ ((L : ZMod d)⁻¹) * ∑ q ∈ z.points L, χ (val q : ZMod d) := by
    simp only [err,Complex.ofReal_sum,kernel_sum hc,mul_sum]
    rw [sum_comm (s:=S)]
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

theorem low_sum (a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Site k L →
      ∀ {r : ℕ}, r ≤ 11 → ∀ b : Brick r, b.Valid (2^k) →
      ∀ w : Weight, Wang2.Pack.Unit L w → Small 1 w → Capped (2^k) 0.49501 w →
        (∑ d ∈ Icc 1 (2^k), |w d * b.err L d|) ≤ save (2^k) a := by
  filter_upwards [low_character LFunction_eq_zero_re, dyadic.eventually r6_large,r6_slow 1,logs.eventually_ge_atTop 1,
    casting.eventually (abl_eventually_logPower_mul_le_rpow a (C:=1)
      (by norm_num) (η:=0.001) (by norm_num))]
    with k hχ hh hs hl hap L s r hr b hb w hu hz hw
  let H := (2^k:ℕ)
  have : R6Large H := hh
  have he : 0 < Real.log H := zero_lt_one.trans_le hl
  have hv : R6Up H (Real.log H ^ a) 0.001 := ⟨by positivity,by simpa only [one_mul] using hap⟩
  let S := (Icc 1 H).filter fun d => w d ≠ 0
  let f (d : ℕ) := |w d * b.err L d|
  have heq : (∑ d ∈ Icc 1 H, f d) = ∑ d ∈ S, f d := by
    symm
    refine sum_subset (filter_subset _ _) (fun d hd hn => ?_)
    have h0 : w d = 0 := not_not.mp (fun h' => hn (mem_filter.mpr ⟨hd,h'⟩))
    simp [f,h0]
  have hm : R6Up H S.card 0.49501 :=
    mass_card (fun i hi => ⟨(mem_Icc.mp (mem_filter.mp hi).1).1,hw i (mem_filter.mp hi).2⟩)
  have hf (i : ℕ) (hi : i ∈ S) : R6Up H |f i| (r6ι+0.501) := by
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    obtain ⟨hi₀,hi₁⟩ := mem_Icc.mp hi
    have : NeZero i := ⟨Nat.one_le_iff_ne_zero.mp hi₀⟩
    unfold f
    rw [abs_abs,abs_mul]
    exact ((tau_bound hs hi₀ hi₁).of_le (abs_nonneg _) (by simpa using hz i)).times
      ⟨abs_nonneg _,err_le b (hu _ hn) (by positivity) (hχ L s hr b hb hi₁)⟩
  change (∑ d ∈ Icc 1 H, f d) ≤ _
  rw [heq]
  apply le_of_abs_le
  exact (le_div_iff₀ (by positivity)).mpr
    ((((sum_up hm hf).times hv).raise (b:=1) (by norm_num [r6ι])).le.trans_eq
      (Real.rpow_one _))

theorem low_bill (a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Site k L →
      ∀ {r : ℕ}, r ≤ 11 → ∀ b : Brick r, b.Valid (2^k) →
      ∀ w : Weight, Wang2.Pack.Unit L w → Small 1 w → Capped (2^k) 0.49501 w →
        |b.bill (2^k) L w| ≤ save (2^k) a := by
  filter_upwards [low_sum a] with k h L s r hr b hb w hu hz hw
  rw [bill,Wang2.Pack.assess]
  exact (Finset.abs_sum_le_sum_abs ..).trans (h L s hr b hb w hu hz hw)

end EXBrick.Brick
end

end
