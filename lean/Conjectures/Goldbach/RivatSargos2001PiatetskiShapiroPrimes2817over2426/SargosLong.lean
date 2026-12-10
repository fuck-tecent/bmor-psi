import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.FifthSampling
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.FifthMomentGrowth
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.CriticalIntervals
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.FifthCompletion

/-! Normalization of fifth derivative scale and joining consecutive intervals. -/
namespace RivatSargos2001
open Finset
noncomputable section

/-- Uniform estimates on every shortened interval of at most B integers extend
to any length N with a factor at most 1+N/B. -/
theorem join_short_intervals (B : ℕ) (hB : 0 < B) (z : ℤ → ℂ) {P : ℝ} (hP : 0 ≤ P)
    (hs : ∀ (a : ℤ) (d : ℕ), d ≤ B → ‖∑ j ∈ range d,z (a+j)‖ ≤ P)
    (a : ℤ) (N : ℕ) :
    ‖∑ j ∈ range N,z (a+j)‖ ≤ ((N:ℝ)/(B:ℝ)+1)*P := by
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  induction N using Nat.strong_induction_on generalizing a with
  | ind N ih =>
    by_cases hn : N ≤ B
    · apply (hs a N hn).trans
      linarith only [mul_nonneg (div_nonneg (Nat.cast_nonneg N) hb.le) hP]
    · have hBN : B ≤ N := by omega
      have hlt : N-B < N := by omega
      have he : (∑ j ∈ range N,z (a+j))=(∑ j ∈ range B,z (a+j))+
          ∑ j ∈ range (N-B),z ((a+B)+j) := by
        conv_lhs => rw [show N=B+(N-B) by omega,sum_range_add]
        push_cast
        simp only [add_assoc]
      rw [he]
      apply (norm_add_le _ _).trans
      apply ((add_le_add (hs a B le_rfl) (ih (N-B) hlt (a+B)))).trans_eq
      rw [Nat.cast_sub hBN]
      field_simp
      ring

/-- Choose one dyadic scale for a positive fifth derivative of size at most one.
The near-critical length, derivative comparison and final saving are simultaneous. -/
theorem fifth_dyadic_scale {lam : ℝ} (hl : 0 < lam) (h1 : lam ≤ 1) :
    ∃ k : ℕ, let T := (2:ℝ)^k
      1/T^16 ≤ lam ∧ lam ≤ 65536/T^16 ∧ T^7 ≤ 128*lam^(-(7/16:ℝ)) ∧
        T^(-(7/12:ℝ)) ≤ lam^(7/192:ℝ) := by
  let W := lam^(-(1/16:ℝ))
  have hw : 1 ≤ W := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl h1 (by norm_num)
  have hw0 := zero_lt_one.trans_le hw
  obtain ⟨n,hn,hm⟩ := exists_nat_pow_near hw (show (1:ℝ)<2 by norm_num)
  use n+1
  let T := (2:ℝ)^(n+1)
  have ht : 0 < T := by dsimp [T]; positivity
  have hlow : W ≤ T := hm.le
  have hhigh : T ≤ 2*W := by dsimp [T]; rw [pow_succ]; linarith only [hn]
  have hW16 : lam*W^16=1 := by
    dsimp [W]
    rw [← Real.rpow_mul_natCast hl.le,show -(1/16:ℝ)*(16:ℕ)=(-1:ℝ) by norm_num,Real.rpow_neg_one]
    exact mul_inv_cancel₀ hl.ne'
  have hW7 : W^7=lam^(-(7/16:ℝ)) := by
    dsimp [W]
    rw [←Real.rpow_mul_natCast hl.le]
    norm_num
  change 1/T^16 ≤ lam ∧ lam ≤ 65536/T^16 ∧ T^7 ≤ _ ∧ T^(-(7/12:ℝ)) ≤ _
  constructor
  · apply (div_le_iff₀ (pow_pos ht 16)).mpr
    linarith only [hW16,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0.le hlow 16) hl.le]
  constructor
  · apply (le_div_iff₀ (pow_pos ht 16)).mpr
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hhigh 16) hl.le
    rw [mul_pow] at hh
    linarith only [hW16,hh]
  constructor
  · have hh := pow_le_pow_left₀ ht.le hhigh 7
    rw [mul_pow,hW7] at hh
    norm_num at hh ⊢
    exact hh
  · have hh := Real.rpow_le_rpow_of_nonpos hw0 hlow (show -(7/12:ℝ) ≤ 0 by norm_num)
    apply hh.trans_eq
    dsimp [W]
    rw [← Real.rpow_mul hl.le]
    norm_num

end
end RivatSargos2001

/-! The sharp long-interval test in the fifth derivative criterion. -/
namespace RivatSargos2001
open Finset
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_neg)
noncomputable section
open scoped Classical

/-- Convert the critical moment estimate into a signed fifth derivative test on
every interval above 128 times the critical length. -/
theorem long_fifth_from_growth (j₀ : ℕ) {A t c : ℝ}
    (hA : 1 ≤ A) (hA' : 2*(65536*A)+2 ≤ (2:ℝ)^j₀) (ht : 0 < t) (hc : 0 < c)
    (hg : ∀ k : ℕ, fifthMomentFactor k j₀ (65536*A) ≤ c*((2:ℝ)^k)^(12*t))
    {lam : ℝ} (hl : 0 < lam) (hl1 : lam ≤ 1) (N : ℕ)
    (hN : 128*lam^(-(7/16:ℝ)) ≤ (N:ℝ)) (a : ℤ)
    (f : ℕ → ℝ → ℝ) (hf : ∀ j < 5, ∀ x, HasDerivAt (f j) (f (j+1) x) x)
    (h5 : ∀ x, f 5 x ∈ Set.Icc lam (A*lam)) :
    ‖∑ n ∈ range N,eK (f 0 ((a:ℝ)+n))‖ ≤
      (2*(2^12*5^6*c)^(1/12:ℝ))*((N:ℝ)^(1+t)*lam^(7/192:ℝ)) := by
  obtain ⟨k,hlo,hhi,hlen,hsave⟩ := fifth_dyadic_scale hl hl1
  let T := (2:ℝ)^k
  let B := (2^k:ℕ)^7
  let Q := ((2:ℝ)^12*5^6*c)^(1/12:ℝ)
  let P := Q*T^(77/12+t)
  have hT : 1 ≤ T := one_le_pow₀ (by norm_num)
  have ht0 := zero_lt_one.trans_le hT
  have hB : 0 < B := by dsimp [B]; positivity
  have hBR : (B:ℝ)=T^7 := by simp [B,T]
  have hb : 0 < (B:ℝ) := by exact_mod_cast hB
  have hBN : (B:ℝ) ≤ N := hBR ▸ hlen.trans hN
  have hTN : T ≤ (N:ℝ) := by
    rw [hBR] at hBN
    exact (show T ≤ T^7 by simpa only [pow_one] using pow_le_pow_right₀ hT (show 1 ≤ 7 by decide)).trans hBN
  have hn := ht0.trans_le hTN
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have hnew (x : ℝ) : f 5 x ∈ Set.Icc (1/T^16) ((65536*A)*(1/T^16)) := by
    refine ⟨hlo.trans (h5 x).1,(h5 x).2.trans ?_⟩
    apply (mul_le_mul_of_nonneg_left hhi (zero_le_one.trans hA)).trans_eq
    ring
  have hPpow : P^12=(2^12*5^6*c)*T^(12*t)*T^77 := by
    dsimp only [P,Q]
    rw [mul_pow,←Real.rpow_mul_natCast (show 0 ≤ (2:ℝ)^12*5^6*c by positivity),
      ←Real.rpow_mul_natCast ht0.le,show (1/12:ℝ)*(12:ℕ)=1 by norm_num,Real.rpow_one,
      show (77/12+t)*(12:ℕ)=(12*t+77:ℝ) by push_cast; ring,Real.rpow_add ht0,Real.rpow_ofNat]
    ring
  let z := fun m : ℤ => eK (f 0 m)
  have hshort (b : ℤ) (d : ℕ) (hd : d ≤ B) : ‖∑ n ∈ range d,z (b+n)‖ ≤ P := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) hP.le (by decide : 12 ≠ 0)).mp
    rw [hPpow]
    have hh := fifth_critical_interval k j₀ (A := 65536*A) (by linarith) hA' b d hd f hf hnew
    dsimp only [z]
    push_cast
    apply hh.trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hg k)
      (show 0 ≤ (2:ℝ)^12*5^6 by positivity)) (pow_nonneg ht0.le 77)).trans_eq
    dsimp only [T]
    ring
  have hj := join_short_intervals B hB z hP.le hshort a N
  have hcj : (N:ℝ)/(B:ℝ)+1 ≤ 2*((N:ℝ)/(B:ℝ)) := by
    have hu : 1 ≤ (N:ℝ)/(B:ℝ) := (one_le_div hb).mpr hBN
    linarith
  have hp2 : P=(B:ℝ)*Q*T^(-(7/12:ℝ))*T^t := by
    dsimp only [P]
    rw [hBR,←Real.rpow_natCast T 7]
    calc
      _ = Q*T^((7:ℝ)+(-(7/12:ℝ))+t) := by norm_num
      _ = _ := by rw [Real.rpow_add ht0,Real.rpow_add ht0]; ring
  have hj' : ‖∑ n ∈ range N,eK (f 0 ((a:ℝ)+n))‖ ≤ 2*((N:ℝ)/(B:ℝ))*P := by
    simpa only [z,Int.cast_add,Int.cast_natCast] using
      hj.trans (mul_le_mul_of_nonneg_right hcj hP.le)
  apply hj'.trans
  rw [hp2, Real.rpow_add hn,Real.rpow_one]
  calc
    _ = 2*Q*(N:ℝ)*T^t*T^(-(7/12:ℝ)) := by field_simp
    _ ≤ 2*Q*(N:ℝ)*(N:ℝ)^t*lam^(7/192:ℝ) := by gcongr
    _ = _ := by ring

private theorem fifthSum_range (N : ℕ) (f : ℝ → ℝ) :
    fifthSum N f = ∑ j ∈ range N,eK (f (1+(j:ℝ))) := by
  unfold fifthSum
  refine sum_bij (fun n _ => n-1) ?_ ?_ ?_ ?_
  · intro n hn
    have h := mem_Ioc.mp hn
    apply mem_range.mpr
    omega
  · intro n hn m hm h
    have h₁ := mem_Ioc.mp hn
    have h₂ := mem_Ioc.mp hm
    omega
  · intro j hj
    refine ⟨j+1,mem_Ioc.mpr ⟨by omega,by have := mem_range.mp hj; omega⟩,by omega⟩
  · intro n hn
    have h := (mem_Ioc.mp hn).1
    congr 2
    rw [Nat.cast_sub h]
    push_cast
    ring

/-- Sargos's long-interval fifth derivative test. The constant is uniform in λ,
the length, and the phase. All derivative bounds are imposed just on [1,N]. -/
theorem sargos_long_fifth {A t : ℝ} (hA : 1 ≤ A) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam : ℝ}, 0 < lam → lam ≤ 1 → ∀ N : ℕ,
      128*lam^(-(7/16:ℝ)) ≤ (N:ℝ) → ∀ f : ℝ → ℝ, ContDiffOn ℝ 5 f (Set.Icc 1 (N:ℝ)) →
      (∀ x ∈ Set.Icc 1 (N:ℝ), |iteratedDerivWithin 5 f (Set.Icc 1 (N:ℝ)) x| ∈ Set.Icc lam (A*lam)) →
      ‖fifthSum N f‖ ≤ C*((N:ℝ)^(1+t)*lam^(7/192:ℝ)) := by
  have hbig : 1 ≤ 65536*A := by linarith only [hA]
  obtain ⟨j₀,hj⟩ := pow_unbounded_of_one_lt (2*(65536*A)+2) (show (1:ℝ)<2 by norm_num)
  obtain ⟨c,hc,hg⟩ := fifth_moment_factor_growth (12*t) (by positivity) j₀ hbig
  refine ⟨2*(2^12*5^6*c)^(1/12:ℝ),by positivity,?_⟩
  intro lam hl hl1 N hN f hf h5
  have hL : 1 ≤ lam^(-(7/16:ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl hl1 (by norm_num)
  have hlen : (1:ℝ) < N := by linarith only [hL,hN]
  obtain ⟨g,hreg,he,hder⟩ := extend_phase_Icc 5 hlen hf
  let G := fun j : ℕ => iteratedDeriv j g
  have hband (x : ℝ) : |G 5 x| ∈ Set.Icc lam (A*lam) := by
    dsimp only [G]
    rw [hder x]
    exact h5 _ (Set.projIcc _ _ hlen.le x).property
  have hchain j (hj : j < 5) (x : ℝ) : HasDerivAt (G j) (G (j+1) x) x := by
    change HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j+1) g x) x
    rw [iteratedDeriv_succ]
    exact ((hreg.differentiable_iteratedDeriv j (by exact_mod_cast hj)) x).hasDerivAt
  have heSum : fifthSum N f=∑ j ∈ range N,eK (G 0 (1+(j:ℝ))) := by
    rw [fifthSum_range]
    apply sum_congr rfl
    intro j hj
    have hj' : ((j+1:ℕ):ℝ) ≤ N := by exact_mod_cast mem_range.mp hj
    have hx : 1+(j:ℝ) ∈ Set.Icc 1 (N:ℝ) := ⟨by have := Nat.cast_nonneg (α := ℝ) j; linarith,by push_cast at hj'; linarith⟩
    simpa [G] using congrArg eK (he hx).symm
  rw [heSum]
  by_cases hsign : ∀ x, 0 ≤ G 5 x
  · have hh := long_fifth_from_growth j₀ hA hj.le ht hc hg hl hl1 N hN 1 G hchain
      (fun x => by simpa only [abs_of_nonneg (hsign x)] using hband x)
    simpa only [Int.cast_one] using hh
  · push Not at hsign
    obtain ⟨s,hs⟩ := hsign
    have hn (x : ℝ) : G 5 x ≤ 0 := by
      by_contra! hp
      have hcont : ContinuousOn (G 5) Set.univ := (hreg.continuous_iteratedDeriv' 5).continuousOn
      obtain ⟨v,_,hv⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ s) (Set.mem_univ x)
        hcont (show (0:ℝ) ∈ Set.Icc (G 5 s) (G 5 x) from ⟨hs.le,hp.le⟩)
      have h := (hband v).1
      rw [hv,abs_zero] at h
      linarith only [hl,h]
    have hh := long_fifth_from_growth j₀ hA hj.le ht hc hg hl hl1 N hN 1 (fun j x => -G j x)
      (fun j hj x => (hchain j hj x).neg)
      (fun x => by simpa only [abs_of_nonpos (hn x)] using hband x)
    rw [←Complex.norm_conj,map_sum]
    simpa only [Int.cast_one,←eK_neg] using hh

/-- Rivat–Sargos Lemma 10 after completion. The shortened intervals also retain
the sharp long-interval exponent, with the additive completion error. -/
theorem sargos_fifth_lemma10 {A t : ℝ} (hA : 1 ≤ A) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam : ℝ}, 0 < lam → lam ≤ 1 → ∀ {M : ℕ}, 1 ≤ M →
      ∀ {f : ℝ → ℝ}, ContDiffOn ℝ 5 f (Set.Icc 1 (M:ℝ)) →
      (∀ x ∈ Set.Icc 1 (M:ℝ), |iteratedDerivWithin 5 f (Set.Icc 1 (M:ℝ)) x| ∈ Set.Icc lam (A*lam)) →
      ‖fifthSum M f‖ ≤ C*(M:ℝ)^(4*t)*((M:ℝ)*lam^(7/192:ℝ)+lam^(-(77/192:ℝ))) := by
  obtain ⟨B,hB,hS⟩ := sargos_long_fifth hA ht
  let C := max 1 (2*(128:ℝ)*B*((2+1/t)*(3*128:ℝ)^(2*t)))
  refine ⟨C,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro lam hl hl1 M hM f hf hf'
  apply fifth_lemma10_of_long 128 (by decide) hl hl1 ht hB.le (lo := lam) (hi := A*lam) _ hM hf hf'
  intro N hN g hreg hband
  have hN' : 128*lam^(-(7/16:ℝ)) ≤ (N:ℝ) := by exact_mod_cast hN
  have hL : 1 ≤ lam^(-(7/16:ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl hl1 (by norm_num)
  have hlen : (1:ℝ) < N := by linarith only [hN',hL]
  apply hS hl hl1 N hN' g hreg.contDiffOn
  intro x hx
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlen) hreg.contDiffAt hx]
  exact hband x hx


end
end RivatSargos2001
