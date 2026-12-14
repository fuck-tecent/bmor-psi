import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBrickShortDefs

/- BrickAuxBrickShort -/
section

/-!
Adapted from logtrusoul's Conjectures.Goldbach.RoughSemiprimeJointTenth.ProductCount
(Goldbach-Proofs, Apache-2.0). The nonprincipal character estimate is applied down
to H ^ 0.02, so the logarithmic losses must fit under H ^ 0.01. A brick specifies
its endpoints directly and supplies the lower bound H ^ 0.08.
-/

open Goldbach.Dyadic2k.HighModulus Finset Filter BB.Blocks
open scoped Classical
noncomputable section
namespace EXBrick.Brick

open Dyadic2k.P3star
variable {H u q j a b : ℕ} {C : ℝ}

private lemma price_character (hC : 0 < C) (hH : 2 ≤ (H:ℝ)) (hl : 0 < Real.log H)
    (hq : 0 < q) (hj : 0 < j) (hb : 2 ≤ b) (hq' : (q:ℝ) ≤ H)
    (hj' : (j:ℝ) ≤ (H:ℝ)^3) (hb' : b ≤ H) (ht : (H:ℝ)^(20/1000:ℝ) ≤ b)
    (hc : (72*C)*(Real.log H)^(u+2) ≤ (H:ℝ)^(10/1000:ℝ)) :
    C * Real.sqrt (b:ℝ) * Real.log (2 * ((q*j:ℕ):ℝ) * b) ^ 2 ≤
      (b:ℝ)/(2*(Real.log H)^u) := by
  have h₁ : 1 ≤ 2*((q*j:ℕ):ℝ)*b := by exact_mod_cast
    (show 1 ≤ 2*(q*j)*b from Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos hq hj))
      (by omega))
  have h₂ : 2*((q*j:ℕ):ℝ)*b ≤ (H:ℝ)^6 := by
    rw [Nat.cast_mul]
    refine (mul_le_mul (mul_le_mul hH (mul_le_mul hq' hj' (by positivity) (by positivity))
      (by positivity) (by positivity)) (Nat.cast_le.mpr hb') (by positivity) (by positivity)).trans_eq ?_
    ring
  have h₃ := Real.log_le_log (zero_lt_one.trans_le h₁) h₂
  rw [Real.log_pow,Nat.cast_ofNat] at h₃
  have h₄ : (72*C)*(Real.log H)^(u+2) ≤ Real.sqrt (b:ℝ) := by
    apply hc.trans
    rw [Real.sqrt_eq_rpow,show (10/1000:ℝ)=(20/1000)*(1/2) by norm_num,
      Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow (by positivity) ht (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ C * Real.sqrt (b:ℝ) * (6*Real.log H)^2 * (2*(Real.log H)^u) := by
      have := Real.log_nonneg h₁
      gcongr
    _ = (72*C)*(Real.log H)^(u+2) * Real.sqrt (b:ℝ) := by rw [pow_add];ring
    _ ≤ Real.sqrt (b:ℝ)*Real.sqrt (b:ℝ) := mul_le_mul_of_nonneg_right h₄ (by positivity)
    _ = _ := Real.mul_self_sqrt (by positivity)

lemma cancelling_primes (hgrh : DirichletGRH) (u : ℕ) :
    ∀ᶠ k : ℕ in atTop, Cancel (2^k) u chiPrime := by
  obtain ⟨C,hC,h⟩ := grh_prime_interval_nonprincipal hgrh
  filter_upwards [casting.eventually_ge_atTop 2,logs.eventually_gt_atTop 0,
    casting.eventually ((tendsto_rpow_atTop (by norm_num : 0 < (20/1000:ℝ))).eventually_ge_atTop 2),
    casting.eventually (abl_eventually_logPower_mul_le_rpow u (C:=1) (by norm_num)
      (η:=1) (by norm_num)),casting.eventually (abl_eventually_logPower_mul_le_rpow
      (u+2) (C:=72*C) (by positivity) (η:=10/1000) (by norm_num))]
    with k hh hl ht hr hs q _ χ hχ hq j a b hj hj' ha hab hb
  have h₂ : 2 ≤ a := by exact_mod_cast ht.trans ha
  have hu : (q:ℝ) ≤ ((2^k:ℕ):ℝ) := hq.trans (by simpa only [one_mul,Real.rpow_one] using hr)
  have : NeZero (q*j) := ⟨(Nat.mul_pos (NeZero.pos q) hj).ne'⟩
  have hc := mt (DirichletCharacter.changeLevel_eq_one_iff (χ:=χ) (dvd_mul_right q j)).mp hχ
  rw [← sum_changeLevel_natCast]
  simp only [chiPrime,ite_mul,one_mul,zero_mul,← sum_filter]
  exact (h _ _ hc a b h₂ hab).trans (price_character hC hh hl (NeZero.pos q) hj
    (h₂.trans hab) hu hj' hb (ha.trans (Nat.cast_le.mpr hab)) hs)

private lemma tiny_prime_bound [R6Large H] (hl : 1000 ≤ Real.log (Real.log H)) :
    (ablRoughPrimeBound H:ℝ) ≤ (H:ℝ)^(1/1000000:ℝ) := by
  refine (Nat.floor_le (show 0 ≤ ablRoughCutoff H by unfold ablRoughCutoff;positivity)).trans ?_
  rw [ablRoughCutoff,Real.rpow_def_of_pos r6_pos,Real.exp_le_exp]
  have hh : 0 < Real.log (Real.log H) := by linarith
  rw [div_le_iff₀ (pow_pos hh 2),mul_assoc]
  refine le_mul_of_one_le_right (Real.log_natCast_nonneg _) ?_
  nlinarith

lemma A_interval {r : ℕ} (b : Brick r) (L : ℕ) (i : Fin r) :
    Interval L (b.lo i) (b.hi i) (b.A L i) chiPrime := by
  intro n
  simp only [A_apply, side, segment, mem_filter, hbMasked, chiPrime,
    Nat.coprime_comm (m := n)]
  split_ifs <;> simp_all only [and_false, Complex.ofReal_one, Complex.ofReal_zero] <;> tauto

lemma A_tame {r : ℕ} (b : Brick r) (L : ℕ) (i : Fin r) (hl : 1 ≤ Real.log H) :
    Tame H 1 0 (b.A L i) := by
  intro n _
  rw [A_apply]
  split <;> simp [hl, Real.log_natCast_nonneg]

theorem short : ∀ᶠ k : ℕ in atTop, ∀ {r L : ℕ}, Site k L → ∀ b : Brick r,
    b.Valid (2^k) → ∀ i : Fin r, BB.Pack.middle (2^k) (b.lo i) →
      Short (2^k) L (b.lo i) (b.A L i) chiPrime := by
  filter_upwards [logs.eventually_ge_atTop 1, (Real.tendsto_log_atTop.comp logs).eventually_ge_atTop 1000,
    dyadic.eventually r6_large] with k hl ht hh r L _ b hb i hm
  have : R6Large (2^k) := hh
  have hn : 0 < b.lo i := by
    have hc := lt_of_lt_of_le (by positivity) (hb.ge i)
    exact_mod_cast hc
  have he := r6_log_eq (H := 2^k) hn
  obtain ⟨h₁,h₂,_⟩ := middle_range ((r6_mono hm.1).trans_eq he) (he.symm.le.trans (r6_mono hm.2))
  refine ⟨h₁, h₂, hm, ⟨_, hb.twice i, b.A_interval L i⟩, ?_, b.A_tame L i hl⟩
  intro n h p hp hd
  obtain ⟨hi, hp', _⟩ := mem_filter.mp ((b.A_ne L i n).mp h)
  have heq := (Nat.prime_dvd_prime_iff_eq (Nat.mem_primesLE.mp hp).2 hp').mp hd
  have hc := (((Nat.cast_le (α:=ℝ)).mpr (Nat.mem_primesLE.mp hp).1).trans
    (tiny_prime_bound ht)).trans ((r6_mono (by norm_num : (1:ℝ)/1000000 ≤ 0.08)).trans (hb.ge i))
  rw [heq] at hc
  exact (mem_Ioc.mp hi).1.not_ge (Nat.cast_le.mp hc)

end EXBrick.Brick
end

end
