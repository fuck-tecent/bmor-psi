import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Zero044
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Prime045

-- Fixed-residue adaptation of ZeroBDH, ZeroTrimTotal, ZeroFinal.
section SourceZeroBDH

noncomputable section
open Finset Filter Real Goldbach.Dyadic2k.HighModulus TwinSwitch.Disp
open scoped Classical

namespace Pascal.Zero

open DistributionSieve.High.Zero

private def bdhEnergy : ℕ := shortLogCost + 1

def bdhCut (B A : ℕ) : ℕ := (4+(bdhEnergy+2)+bdhEnergy+r4TauLoss B)+(A*2)

private theorem masked_energy {H N K : ℕ} {F : ℕ → ℝ}
    (hN : 0 < N) (hNH : N ≤ H) (hl : 5 ≤ Real.log H)
    (hf : Pascal.ShortWeight H N K F) (r : ℕ) :
    (∑ n ∈ Ioc N (2*N), ‖hbMasked r (fun n => (F n:ℂ)) n‖^2) ≤
      (N:ℝ)*(Real.log H)^bdhEnergy := by
  have he := left_energy_six (hN.trans_le hNH) hl hN hNH hf
  refine le_trans ?_ (he.trans ?_)
  · apply sum_le_sum
    intro i hi
    have ht := tau_ge_one (hN.trans (mem_Ioc.mp hi).1)
    change ‖hbMasked r (fun n => (F n:ℂ)) i‖^2 ≤ (left F i)^2 * (i.divisors.card:ℝ)
    unfold hbMasked
    split_ifs
    · rw [Complex.norm_real,Real.norm_eq_abs,← left]
      exact le_mul_of_one_le_right (sq_nonneg _) ht
    · simp only [norm_zero,zero_pow (by decide : 2 ≠ 0)]
      positivity
  · rw [bdhEnergy,pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left (show 2 ≤ log H by linarith)
      (show 0 ≤ (N:ℝ)*log H^shortLogCost by positivity)]

private theorem two_terms {U N L V E : ℝ} {T : ℕ}
    (hn : 0 ≤ N) (hl : 2 ≤ L) (he : 0 ≤ E)
    (hu : U ≤ L^T) (hv : V ≤ L*N/L^T) (hen : E ≤ N*L^bdhEnergy) :
    U*(N/L^T)^2 + V*E ≤ N^2*L^(bdhEnergy+2)/L^T := by
  have hl₀ : 0 < L := by linarith
  have h₁ : U*(N/L^T)^2 ≤ N^2/L^T := by
    refine (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans_eq ?_
    field_simp
  have h₂ : V*E ≤ N^2*L^(bdhEnergy+1)/L^T := by
    refine (mul_le_mul hv hen he (by positivity)).trans_eq ?_
    rw [pow_succ L bdhEnergy]
    ring
  refine (add_le_add h₁ h₂).trans ?_
  rw [← add_div,div_le_div_iff_of_pos_right (by positivity)]
  have h1 : 1 ≤ L := by linarith
  have hsum : 1+L^(bdhEnergy+1) ≤ L^(bdhEnergy+2) := by
    rw [show bdhEnergy+2 = (bdhEnergy+1)+1 by omega, pow_succ L (bdhEnergy+1)]
    nlinarith [one_le_pow₀ h1 (n := bdhEnergy+1)]
  simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left hsum (sq_nonneg N)

private theorem bdh_absorb {B A : ℕ} {N L F U V E D W : ℝ}
    (hn : 0 ≤ N) (hl : 2 ≤ L) (hu₀ : 0 ≤ U) (hv₀ : 0 ≤ V)
    (he₀ : 0 ≤ E) (hd₀ : 0 ≤ D)
    (hf : F ≤ L^4) (hu : U ≤ L^(bdhCut B A)) (hv : V ≤ L*N/L^(bdhCut B A))
    (he : E ≤ N*L^bdhEnergy) (hd : D ≤ N*L^r4TauLoss B)
    (hw : W^2 ≤ F*(U*(N/L^(bdhCut B A))^2+V*E)*E*D) :
    W ≤ N^2/L^A := by
  have hl₀ : 0 < L := by linarith
  have ht := two_terms hn hl he₀ hu hv he
  apply le_of_sq_le_sq _ (by positivity)
  refine hw.trans ?_
  calc
    _ ≤ L^4*(N^2*L^(bdhEnergy+2)/L^(bdhCut B A))*(N*L^bdhEnergy)*(N*L^r4TauLoss B) := by
      refine mul_le_mul ?_ hd hd₀ (by positivity)
      refine mul_le_mul ?_ he he₀ (by positivity)
      exact mul_le_mul hf ht (by positivity) (by positivity)
    _ = _ := by
      rw [bdhCut,pow_add L (4+(bdhEnergy+2)+bdhEnergy+r4TauLoss B) (A*2),
        pow_add L (4+(bdhEnergy+2)+bdhEnergy) (r4TauLoss B),pow_mul L A 2]
      field_simp
      ring

private theorem bdh_of_energy {H N K B A : ℕ} {η : ℝ} {a : ℕ → ℂ}
    (ha : R4ShortAt H N (bdhCut B A) 2 (bdhCut B A) a)
    (hn : 0 < N) (hNH : N ≤ H) (hK : 0 < K)
    (he : ∀ r : ℕ, (∑ n ∈ Ioc N (2*N), ‖hbMasked r a n‖^2) ≤
      (N:ℝ)*(Real.log H)^bdhEnergy)
    (hl : 2 ≤ Real.log H) (hk : 3*(K:ℝ) ≤ Real.log H)
    (hc : 2*((K:ℝ)^2+4*(1+(2*Real.pi)^2)) ≤ Real.log H)
    (hk' : (K:ℝ) ≤ (H:ℝ)^η) (ht : (Real.log H)^bdhCut B A ≤ (H:ℝ)^η) :
    R4BDHAt H N K B A η a := by
  intro Y r hY hYN hr hrH S hs
  let T := bdhCut B A
  let L := Real.log H
  let U := ⌊L^T⌋₊
  have hl' : 1 ≤ L := by unfold L; linarith
  have hL := zero_lt_one.trans_le hl'
  have hp : 1 ≤ L^T := one_le_pow₀ hl'
  have hu : 1 ≤ U := Nat.le_floor (by simpa using hp)
  have hu' : (U:ℝ) ≤ L^T := Nat.floor_le (by positivity)
  have hu'' : L^T ≤ 2*(U:ℝ) := by
    have huR : (1:ℝ) ≤ U := by exact_mod_cast hu
    have h := Nat.lt_floor_add_one (L^T)
    change L^T < (U:ℝ)+1 at h
    linarith
  have hKY : K*Y ≤ N := by
    exact_mod_cast ((mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg Y)).trans
      ((mul_comm _ _).trans_le hYN))
  have hKYH := hKY.trans hNH
  have hd : Y ≤ N := (Nat.le_mul_of_pos_left _ hK).trans hKY
  have hm : ((K*Y*r:ℕ):ℝ) ≤ (H:ℝ)^2 := by
    rw [pow_two]
    exact_mod_cast Nat.mul_le_mul hKYH hrH
  have hf : (1+Real.log ((K*Y:ℕ):ℝ))^2 ≤ L^4 := by
    have h₁ : Real.log ((K*Y:ℕ):ℝ) ≤ L :=
      Real.log_le_log (by positivity) (by exact_mod_cast hKYH)
    have h₂ : 1+Real.log ((K*Y:ℕ):ℝ) ≤ L^2 := by
      change 2 ≤ L at hl
      nlinarith
    have h₃ := pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_natCast_nonneg _)) h₂ 2
    rwa [← pow_mul] at h₃
  have hsieve := r4_sieve_cost (zero_lt_one.trans_le hp) hu''
    ((mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg Y)).trans hYN) hc
  have hv : 0 ≤ hbSieveCost Y K U ((2*N:ℕ):ℝ) := by unfold hbSieveCost; positivity
  have hw := ha.weighted_variance hY hK hu hu' hr hm S hs N (2*N) (by positivity) B
  have htau : 0 ≤ hbTauBudget (2*N) Y K B := by
    have := Real.log_natCast_nonneg (K*Y)
    unfold hbTauBudget
    positivity
  exact bdh_absorb (B := B) (A := A) (Nat.cast_nonneg N) hl (Nat.cast_nonneg U)
    hv (sum_nonneg (fun _ _ => sq_nonneg _)) htau hf hu' hsieve (he r)
    (r4_tau_cost hY hK hd hKYH hl hk B) hw

 
theorem eventually_bdh (B A : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ H : ℕ in atTop, ∀ (N K : ℕ) (F : ℕ → ℝ), 0 < N → N ≤ H →
      Pascal.ShortWeight H N K F →
      Pascal.Prime.SW H N (bdhCut B A) 2 (bdhCut B A) F →
      R4BDHAt H N 2 B A η (fun n => (F n:ℂ)) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlog.eventually_ge_atTop 6,
    hlog.eventually_ge_atTop (2*((2:ℝ)^2+4*(1+(2*Real.pi)^2))),
    log_le_power (bdhCut B A) η hη,log_le_power 1 η hη] with H hl hc ht hk
  change 6 ≤ log H at hl
  change 2*((2:ℝ)^2+4*(1+(2*Real.pi)^2)) ≤ log H at hc
  rw [Real.rpow_natCast] at ht
  intro N K F hN hNH hf hs
  have hk' : (2:ℝ) ≤ (H:ℝ)^η := (by linarith : (2:ℝ) ≤ log H).trans (by simpa using hk)
  exact bdh_of_energy (K:=2) hs hN hNH (by decide) (masked_energy hN hNH (by linarith) hf)
    (by linarith) (by norm_num; exact hl) (by simpa using hc) (by simpa using hk') ht

end Pascal.Zero
end

end SourceZeroBDH

section SourceZeroTrimTotal

noncomputable section
open Finset Filter Real TwinSwitch.Disp
open scoped Classical

namespace Pascal.Zero

open DistributionSieve.High.Zero

theorem count_moduli_le {ι : Type} [DecidableEq ι] {H Q B : ℕ}
    (hH : 0 < H) (hl : 5 ≤ log H) (hQ : 0 < Q) (hQH : Q ≤ H)
    (I : Finset ι) (mods : ι → Finset ℕ)
    (hW : ∀ b ∈ I, mods b ⊆ Icc Q (2*Q))
    (hmult : ∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B) :
    (∑ b ∈ I, ((mods b).card:ℝ)) ≤ 2*(Q:ℝ)*log H^(2*2^B:ℕ) := by
  have h₁ (b : ι) (hb : b ∈ I) :
      ((mods b).card:ℝ) = ∑ q ∈ Icc Q (2*Q), if q ∈ mods b then 1 else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hW b hb)]
    simp
  calc
    _ = ∑ b ∈ I,∑ q ∈ Icc Q (2*Q), if q ∈ mods b then 1 else 0 := sum_congr rfl h₁
    _ = ∑ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) := by
      rw [sum_comm]
      exact sum_congr rfl fun q _ => by rw [← sum_filter]; simp
    _ ≤ ∑ q ∈ Icc Q (2*Q), (q.divisors.card:ℝ)^B := sum_le_sum hmult
    _ ≤ ∑ q ∈ Icc 1 (2*Q), (q.divisors.card:ℝ)^B :=
      sum_le_sum_of_subset_of_nonneg
        (fun q hq => mem_Icc.mpr ⟨hQ.trans_le (mem_Icc.mp hq).1,(mem_Icc.mp hq).2⟩)
        (fun _ _ _ => by positivity)
    _ ≤ _ := by
      have hh := small_log hH hl (show 0 < 2*Q by omega) (show 2*Q ≤ 4*(H*H) by nlinarith)
      have h := (DistributionSieve.High.divisor_moment B (show 0 < 2*Q by omega)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (by linarith [Real.log_natCast_nonneg (2*Q)]) hh (2^B)) (Nat.cast_nonneg _))
      simpa only [← pow_mul,Nat.cast_mul,Nat.cast_ofNat] using h

def trimCut (A J B : ℕ) : ℕ := shortLogCost+logCost J+2*2^B+1+A

theorem sum_trim_error (A J B : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ H : ℕ in atTop, ∀ (M N Q D K : ℕ), 0 < N → N ≤ H → 0 < Q →
    0 < D → D ≤ H*H → trimCut A J B ≤ K → (Q:ℝ)*(H:ℝ)^η ≤ N →
    ∀ {ι : Type} [DecidableEq ι] (I : Finset ι) (mods : ι → Finset ℕ),
    (∀ b ∈ I, mods b ⊆ Icc Q (2*Q)) →
    (∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B) →
    ∀ (T : Finset ℕ), T ⊆ Icc D (4*D) → ∀ (β : ι → ℕ → ℂ) (F : ℕ → ℝ),
    (∀ b ∈ I, ∀ t ∈ T, ‖β b t‖ ≤ (t.divisors.card:ℝ)^J) →
    (∀ b ∈ I, ∀ t ∈ T, β b t ≠ 0 → Pascal.RoughAt (log H^K) t) →
    Pascal.ShortWeight H N K F →
    (∑ b ∈ I,∑ q ∈ mods b,‖fullZero M N T (β b) F q - goodZero M N T (β b) F q‖) ≤
      (M:ℝ)*(N:ℝ)^2/(Q*log H^A) := by
  let L := trimCut A J B
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlog.eventually_ge_atTop (2048:ℝ),log_le_power (L+1:ℕ) η hη] with H hl hh
  change 2048 ≤ log H at hl
  rw [Real.rpow_natCast,pow_succ'] at hh
  have hₗ : 5 ≤ log H := by linarith
  have h₁ : 1 ≤ log H := by linarith
  have hₚ : 1 ≤ log H^L := one_le_pow₀ h₁
  have hw : 0 < log H^L := by positivity
  have hpow : 2*log H^L ≤ (H:ℝ)^η :=
    (mul_le_mul_of_nonneg_right (show 2 ≤ log H by linarith) hw.le).trans hh
  intro M N Q D K hN hNH hQ hD hDH hK hgeom ι _ I mods hW hmult T hT β F hβ hβR hF
  have hQH : Q ≤ H := by
    have h : 1 ≤ (H:ℝ)^η := (by linarith : (1:ℝ) ≤ 2*log H^L).trans hpow
    exact (Nat.cast_le.mp ((le_mul_of_one_le_right (Nat.cast_nonneg Q) h).trans hgeom)).trans hNH
  let C : ℝ := 1024*(M:ℝ)*(N:ℝ)^2*log H^(shortLogCost+logCost J)/((Q:ℝ)^2*log H^L)
  have hC : 0 ≤ C := by unfold C; positivity
  have hrow (b : ι) (hb : b ∈ I) (q : ℕ) (hq : q ∈ mods b) :
      ‖fullZero M N T (β b) F q - goodZero M N T (β b) F q‖ ≤ C := by
    have hq' := mem_Icc.mp (hW b hb hq)
    have hqL : (q:ℝ)*log H^L ≤ N := by
      calc
        _ ≤ (2*(Q:ℝ))*log H^L := mul_le_mul_of_nonneg_right (by exact_mod_cast hq'.2) hw.le
        _ = (Q:ℝ)*(2*log H^L) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg Q)).trans hgeom
    refine (trim_row_le (hN.trans_le hNH) hₗ hN hNH hD hDH (hQ.trans_le hq'.1) hqL
      (show 0 < L by unfold L trimCut; omega) hK hT (hβ b hb) (hβR b hb) hF).trans ?_
    unfold C
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg Q) (Nat.cast_le.mpr hq'.1) 2) hw.le)
  calc
    _ ≤ ∑ b ∈ I,∑ q ∈ mods b,C :=
      sum_le_sum fun b hb => sum_le_sum fun q hq => hrow b hb q hq
    _ = (∑ b ∈ I, ((mods b).card:ℝ))*C := by simp [sum_mul,nsmul_eq_mul]
    _ ≤ (2*(Q:ℝ)*log H^(2*2^B:ℕ))*C :=
      mul_le_mul_of_nonneg_right (count_moduli_le (hN.trans_le hNH) hₗ hQ hQH I mods hW hmult) hC
    _ = (2048:ℝ)*((M:ℝ)*(N:ℝ)^2/(Q*log H^A*log H)) := by
      dsimp [C,L,trimCut]
      simp only [pow_add,pow_one]
      field_simp
      ring
    _ ≤ _ := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      have hnonneg : 0 ≤ (M:ℝ)*(N:ℝ)^2*(Q*log H^A) := by positivity
      nlinarith only [mul_le_mul_of_nonneg_right hl hnonneg]

end Pascal.Zero
end

end SourceZeroTrimTotal

section SourceZeroFinal

noncomputable section
open Finset Filter Real TwinSwitch.ETwo TwinSwitch.Disp
open scoped Classical

namespace Pascal.Zero

def swCut (A J B : ℕ) : ℕ := bdhCut B (A+1+2*2^J+1)

 
theorem eventually_zero_error (A J B : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ H : ℕ in atTop,
    ∀ M N Q R S K : ℕ, 0 < N → N ≤ H → 0 < Q → 0 < R*S → 4*(R*S) ≤ H →
    trimCut (A+1) J B ≤ K → (Q:ℝ)*(H:ℝ)^η ≤ N →
    ∀ {ι : Type} [DecidableEq ι] (I : Finset ι) (mods : ι → Finset ℕ),
    (∀ b ∈ I, mods b ⊆ Icc Q (2*Q)) →
    (∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B) →
    ∀ (β : ι → ℕ → ℂ) (F : ℕ → ℝ),
    (∀ b ∈ I, Pascal.ColumnWeight H R S J K (β b)) →
    Pascal.ShortWeight H N K F →
    Pascal.Prime.SW H N (swCut A J B) 2 (swCut A J B) F →
    (∑ b ∈ I,∑ q ∈ mods b,(goodZero M N (bulkT R S) (β b) F q -
      mean M N (bulkT R S) (β b) F q).re) ≤ (M:ℝ)*(N:ℝ)^2/(Q*log H^A) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_bdh B (A+1+2*2^J+1) hη,sum_trim_error (A+1) J B hη,
    hlog.eventually_ge_atTop (3:ℝ),hlog.eventually_ge_atTop ((2:ℝ)^(2*2^J:ℕ))]
    with H hbdh htrim hl hlj
  change 3 ≤ log H at hl
  intro M N Q R S K hN hNH hQ hRS hRSH hK hgeom ι _ I mods hW hmult β F hβ hF hsw
  let T := bulkT R S
  have hT : T ⊆ Icc (R*S) (4*(R*S)) := filter_subset ..
  have htH : T ⊆ Ioc 0 H := fun t ht => mem_Ioc.mpr
    ⟨hRS.trans_le (mem_Icc.mp (hT ht)).1,(mem_Icc.mp (hT ht)).2.trans hRSH⟩
  have hb := sum_full_mean_le (A:=A+1) (M:=M) I mods (hN.trans_le hNH) hQ hW hmult hgeom F
    (hbdh N K F hN hNH hF hsw) hlj T htH β (fun b hb => (hβ b hb).size)
  have ht := htrim M N Q (R*S) K hN hNH hQ hRS (by nlinarith) hK hgeom
    I mods hW hmult T hT β F (fun b hb => (hβ b hb).size) (fun b hb => (hβ b hb).rough) hF
  calc
    _ ≤ ∑ b ∈ I,∑ q ∈ mods b, ((fullZero M N T (β b) F q - mean M N T (β b) F q).re +
        ‖fullZero M N T (β b) F q - goodZero M N T (β b) F q‖) := by
      refine sum_le_sum fun b _ => sum_le_sum fun q _ => ?_
      have hh := Complex.re_le_norm (-(fullZero M N T (β b) F q - goodZero M N T (β b) F q))
      simp only [Complex.sub_re,Complex.neg_re,norm_neg] at *
      linarith
    _ ≤ (2*(M:ℝ)/Q)*((N:ℝ)^2/log H^(A+1)) +
        (M:ℝ)*(N:ℝ)^2/(Q*log H^(A+1)) := by simp only [sum_add_distrib]; exact add_le_add hb ht
    _ = 3*((M:ℝ)*(N:ℝ)^2/(Q*log H^A*log H)) := by rw [pow_succ]; ring
    _ ≤ _ := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      have hnonneg : 0 ≤ (M:ℝ)*(N:ℝ)^2*(Q*log H^A) := by positivity
      nlinarith only [mul_le_mul_of_nonneg_right hl hnonneg]

end Pascal.Zero
end

end SourceZeroFinal
