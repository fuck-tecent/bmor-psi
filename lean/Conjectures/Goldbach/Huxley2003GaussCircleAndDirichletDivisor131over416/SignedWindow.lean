import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.HotGrid

/-!
Sub1. Joint circle/divisor signed reciprocal aperture at sparse grid points.
The 5 sectors use the exact χ₄ formula and reciprocal hyperbola. The two
unconditional derivative cuts leave only A = n*N / den s > a*U² and
a²*A > U⁶ with n ≤ floor(a/U), a = floor(b/2)+1, b = floor(sqrt(N)/2^i).
This forces a>N^(167/416) and den s*N^(31/624)<n≤N^(77/416).
Weyl shifts carry arbitrary linear twists unchanged in norm, and the four
residue characters cost no extra factor. Integer rounding costs ≤32.
No arbitrary coefficients, circle-arc sums or squared cutoff are required.
The final implication requires HotWindowControl, which is NOT asserted.
-/

/- TwistedWeyl -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


/-- Price paid for replacing a real numerator by a nearby integer, uniformly
    in the linear twist. -/
theorem numerator_round {A B : ℝ} (h : |A-B| ≤ 2) (w : ℝ)
    {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ 2*a) :
    ‖∑ m ∈ Icc a b, e (A/m+w*m)‖ ≤ ‖∑ m ∈ Icc a b, e (B/m+w*m)‖ + 32 := by
  have ha0 : (0:ℝ) < a := by positivity
  apply (norm_le_norm_sub_add _ (∑ m ∈ Icc a b, e (B/m+w*m))).trans
  rw [← sum_sub_distrib]
  apply (add_le_add_left (norm_sum_le _ _) _).trans
  rw [add_comm _ (32:ℝ)]
  apply add_le_add _ le_rfl
  calc
    _ ≤ ∑ _m ∈ Icc a b, (16:ℝ)/a := by
      refine sum_le_sum fun m hm => ?_
      have hma : (a:ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hm).1
      have hm0 := ha0.trans_le hma
      have he : e (A/m+w*m) - e (B/m+w*m) =
          e (B/m+w*m) * (e ((A-B)/m)-1) := by
        rw [mul_sub,mul_one,← e_add]
        congr 2
        ring
      rw [he,norm_mul,norm_e,one_mul]
      refine (phase_lipschitz _).trans ?_
      have hd := distToInt_le_abs_sub_int ((A-B)/m) 0
      rw [Int.cast_zero,sub_zero,abs_div,abs_of_pos hm0] at hd
      exact (mul_le_mul (by linarith [Real.pi_le_four] : 2*Real.pi ≤ 8)
        (hd.trans (div_le_div₀ (by norm_num) h ha0 hma)) (distToInt_nonneg _)
        (by norm_num)).trans_eq (by ring)
    _ = ((Icc a b).card:ℝ)*(16/a) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (2*(a:ℝ))*(16/a) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show (Icc a b).card ≤ 2*a by
        rw [Nat.card_Icc];omega)) (by positivity)
    _ = 32 := by field_simp;ring

def vCost : ℝ := 12 * (20 * 350208 + 20)

theorem shifted_cost {M a b d : ℕ} (w : ℝ) (hM : 2 ≤ M) (ha : 2 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 2*a) (hd : 1 ≤ d) (hda : d ≤ a) :
    ‖∑ m ∈ (Icc a b).filter (fun m => m+d ≤ b),
      e ((M:ℝ)/((m+d:ℕ):ℝ) + w*((m+d:ℕ):ℝ)) * star (e ((M:ℝ)/m+w*m))‖ ≤
      vCost * (Real.sqrt ((d:ℝ)*M)/a + (a:ℝ)^2/Real.sqrt ((d:ℝ)*M)) := by
  have he : (∑ m ∈ (Icc a b).filter (fun m => m+d ≤ b),
      e ((M:ℝ)/((m+d:ℕ):ℝ) + w*((m+d:ℕ):ℝ)) * star (e ((M:ℝ)/m+w*m))) =
      e (w*d) * (∑ m ∈ (Icc a b).filter (fun m => m+d ≤ b),
        e (hyperbolaPhase M (m+d)) * star (e (hyperbolaPhase M m))) := by
    rw [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rewrite [e_neg,e_neg,← e_add,← e_add,← e_add]
    congr 1
    unfold hyperbolaPhase
    push_cast
    ring
  rw [he,norm_mul,norm_e,one_mul]
  simpa only [Nat.cast_one,one_mul,mul_one,vCost] using
    norm_hyperbola_diff_expSum_vdc2 hM ha hab hb hd hda (le_refl 1)

theorem twisted_shift_square {M a b R : ℕ} (w : ℝ) (hM : 2 ≤ M) (ha : 2 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 2*a) (hR : 1 ≤ R) (hRa : R ≤ a) :
    ‖∑ m ∈ Icc a b, e ((M:ℝ)/m+w*m)‖^2 ≤
      4*(a:ℝ)^2/R + 4*vCost*Real.sqrt ((R:ℝ)*M)
      + 8*vCost*(a:ℝ)^3/Real.sqrt ((R:ℝ)*M) := by
  let z := fun m : ℕ => e ((M:ℝ)/m+w*m)
  have hz : ∀ m, ‖z m‖ ≤ 1 := fun m => (norm_e _).le
  have hW := weyl_differencing_Icc z hz hab hR
  have hC : 0 < vCost := by unfold vCost; norm_num
  have hR0 : (0:ℝ) < R := by positivity
  have hM0 : (0:ℝ) < M := by positivity
  have ha0 : (0:ℝ) < a := by positivity
  have hsum : (∑ d ∈ Icc 1 (R-1),
      ‖∑ m ∈ (Icc a b).filter (fun m => m+d ≤ b), z (m+d)*star (z m)‖) ≤
      vCost*((R:ℝ)*(Real.sqrt ((R:ℝ)*M)/a)+
        ((a:ℝ)^2/Real.sqrt M)*(2*Real.sqrt R)) := by
    calc
      _ ≤ ∑ d ∈ Icc 1 (R-1), vCost*(Real.sqrt ((R:ℝ)*M)/a+
          ((a:ℝ)^2/Real.sqrt M)*(1/Real.sqrt d)) := by
        refine sum_le_sum fun d hd => ?_
        obtain ⟨hd1,hdR⟩ := mem_Icc.mp hd
        have hdR' : d ≤ R := by omega
        refine (shifted_cost w hM ha hab hb hd1 (hdR'.trans hRa)).trans ?_
        apply mul_le_mul_of_nonneg_left _ hC.le
        apply add_le_add
        · gcongr
        · rw [Real.sqrt_mul (Nat.cast_nonneg d)]
          exact le_of_eq (by ring)
      _ = vCost*(((Icc 1 (R-1)).card:ℝ)*(Real.sqrt ((R:ℝ)*M)/a)+
          ((a:ℝ)^2/Real.sqrt M)*(∑ d ∈ Icc 1 (R-1), 1/Real.sqrt d)) := by
        rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
      _ ≤ _ := by
        have hc : (Icc 1 (R-1)).card ≤ R := by rw [Nat.card_Icc];omega
        have hs := (sum_Icc_inv_sqrt_le (R-1)).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
            (Nat.cast_le.mpr (Nat.sub_le R 1) : ((R-1:ℕ):ℝ) ≤ R)) (by norm_num))
        gcongr
  have h1 : (((b-a+R:ℕ):ℝ)/R) ≤ 2*(a:ℝ)/R :=
    div_le_div_of_nonneg_right (by exact_mod_cast (show b-a+R ≤ 2*a by omega)) hR0.le
  have h2 : ((b-a+1:ℕ):ℝ) ≤ 2*(a:ℝ) := by exact_mod_cast (show b-a+1 ≤ 2*a by omega)
  refine (hW.trans (mul_le_mul h1 (add_le_add h2
    (mul_le_mul_of_nonneg_left hsum (by norm_num))) (by positivity) (by positivity))).trans_eq ?_
  rw [Real.sqrt_mul hR0.le]
  have hs := Real.sq_sqrt hR0.le
  field_simp [(Real.sqrt_pos.mpr hR0).ne',(Real.sqrt_pos.mpr hM0).ne']
  linear_combination 8*(a:ℝ)^3*vCost*hs

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- CubicBudget -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


theorem cubic_budget {a R M U Q : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hM : 0 < M) (hu : 0 < U) (_hq : 0 < Q)
    (h1 : R*U^2 ≤ a^2) (h2 : a^2 ≤ 4*R*U^2)
    (h3 : M ≤ 2*Q) (h4 : Q ≤ 4*M) (h5 : a*U^2 ≤ Q) (h6 : a^2*Q ≤ U^6) :
    4*a^2/R + 4*vCost*Real.sqrt (R*M) + 8*vCost*a^3/Real.sqrt (R*M) ≤
      (200000*U)^2 := by
  have hC : 0 < vCost := by unfold vCost; norm_num
  have hu2 := sq_pos_of_pos hu
  have hlow : a^3 ≤ 16*(R*M) := by
    apply le_of_mul_le_mul_right _ hu2
    calc
      _ = a^2*(a*U^2) := by ring
      _ ≤ 4*R*U^2*(4*M) := mul_le_mul h2 (h5.trans h4) (by positivity) (by positivity)
      _ = _ := by ring
  have hhigh : R*M ≤ 2*U^4 := by
    apply le_of_mul_le_mul_right _ hu2
    calc
      _ = R*U^2*M := by ring
      _ ≤ a^2*(2*Q) := mul_le_mul h1 h3 hM.le (by positivity)
      _ ≤ 2*U^6 := by linarith only [h6]
      _ = _ := by ring
  have hs : Real.sqrt (R*M) ≤ 2*U^2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith only [hhigh,show 0 ≤ U^4 by positivity]
  have hc : a^3/Real.sqrt (R*M) ≤ 32*U^2 := by
    calc
      _ ≤ 16*Real.sqrt (R*M) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [hlow,Real.sq_sqrt (show 0 ≤ R*M by positivity)]
      _ ≤ _ := by linarith only [hs]
  have hd : 4*a^2/R ≤ 16*U^2 := by
    rw [div_le_iff₀ hR]
    linarith only [h2]
  have he : 8*vCost*a^3/Real.sqrt (R*M) ≤ 8*vCost*(32*U^2) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  have hf := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4*vCost by positivity)
  unfold vCost at he hf ⊢
  linarith only [hd,hf,he,hu2]

theorem vdc3_twisted_band {a b : ℕ} {U Q A : ℝ}
    (w : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a)
    (hu : 1 ≤ U) (hua : U ≤ a) (hau : (a:ℝ) ≤ U^2)
    (hq : 2 ≤ Q) (hA : A ≤ Q) (hA' : Q ≤ 4*A)
    (h5 : (a:ℝ)*U^2 ≤ Q) (h6 : (a:ℝ)^2*Q ≤ U^6) :
    ‖∑ m ∈ Icc a b, e (A/m+w*m)‖ ≤ 200032*U := by
  let K := ⌊(a:ℝ)/U⌋₊
  let R := K^2
  let M := ⌊A⌋₊ + 2
  have hu0 : 0 < U := by linarith
  have hq0 : 0 < Q := by linarith
  have hA0 : 0 ≤ A := by linarith
  have ha0 : (0:ℝ) < a := by positivity
  have hk : 1 ≤ K := Nat.le_floor (by
    simpa using (one_le_div hu0).mpr hua)
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hKlo : (K:ℝ)*U ≤ a := (le_div_iff₀ hu0).mp (Nat.floor_le (by positivity))
  have hKhi : (a:ℝ) ≤ 2*(K:ℝ)*U := by
    have hh : (a:ℝ) < ((K:ℝ)+1)*U :=
      (div_lt_iff₀ hu0).mp (Nat.lt_floor_add_one _)
    exact hh.le.trans (mul_le_mul_of_nonneg_right (by linarith only [hk']) hu0.le)
  have hR : 1 ≤ R := one_le_pow₀ hk
  have h1 : (R:ℝ)*U^2 ≤ (a:ℝ)^2 := by
    unfold R
    rw [Nat.cast_pow,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hKlo 2
  have h2 : (a:ℝ)^2 ≤ 4*(R:ℝ)*U^2 := by
    refine (pow_le_pow_left₀ ha0.le hKhi 2).trans_eq ?_
    unfold R
    rw [Nat.cast_pow];ring
  have hRa : R ≤ a := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hu0)
    exact h1.trans (by nlinarith only [mul_le_mul_of_nonneg_left hau ha0.le])
  have hM : 2 ≤ M := by unfold M; omega
  have hm : (M:ℝ) = (⌊A⌋₊:ℝ)+2 := by unfold M;push_cast;rfl
  have h3 : (M:ℝ) ≤ 2*Q := by linarith only [hm, Nat.floor_le hA0,hA,hq]
  have h4 : Q ≤ 4*(M:ℝ) := by linarith only [hm,hA',Nat.lt_floor_add_one A]
  have hr : |A-(M:ℝ)| ≤ 2 := abs_le.mpr
    ⟨by linarith only [hm,Nat.floor_le hA0],by linarith only [hm,Nat.lt_floor_add_one A]⟩
  have hw := (twisted_shift_square w hM ha hab hb hR hRa).trans
    (cubic_budget ha0 (by positivity) (by positivity) hu0 hq0 h1 h2 h3 h4 h5 h6)
  have hs : ‖∑ m ∈ Icc a b, e ((M:ℝ)/m+w*m)‖ ≤ 200000*U :=
    le_of_sq_le_sq hw (by positivity)
  exact (numerator_round hr w (by omega : 1 ≤ a) hb).trans (by linarith only [hs,hu])

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- SafeSector -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


theorem vdc2_twisted_band {a b : ℕ} {U A : ℝ} (w : ℝ) (ha : 2 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 2*a) (hu : 1 ≤ U) (hau : (a:ℝ) ≤ U^2)
    (hA : (a:ℝ)^2 ≤ 4*A) (hQ : A ≤ (a:ℝ)*U^2) :
    ‖∑ m ∈ Icc a b, e (A/m+w*m)‖ ≤ 7800*U := by
  have ha0 : (0:ℝ) < a := by positivity
  have hA0 : 0 < A := by nlinarith only [hA,sq_pos_of_pos ha0]
  have hu0 : 0 < U := by linarith
  have h1 : Real.sqrt (A/(a:ℝ)) ≤ U := by
    rw [Real.sqrt_le_left hu0.le,div_le_iff₀ ha0,mul_comm]
    exact hQ
  have h2 : (a:ℝ)^((3:ℝ)/2) / Real.sqrt A ≤ 2*U := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : (a:ℝ) ≤ 2*Real.sqrt A := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt hA0.le]
      linarith only [hA]
    have h4 : Real.sqrt a ≤ U := (Real.sqrt_le_left hu0.le).mpr hau
    calc
      _ = Real.sqrt a * (a:ℝ) := by
        rw [Real.sqrt_eq_rpow,show (3:ℝ)/2 = 1/2+1 by norm_num,Real.rpow_add ha0,Real.rpow_one]
      _ ≤ U * (2*Real.sqrt A) := mul_le_mul h4 h3 ha0.le hu0.le
      _ = _ := by ring
  exact (vdc2_twisted w hA0 ha hab hb).trans (by linarith only [h1,h2])

/-- The remaining frequencies violate *both* derivative cutoffs, with the
    exact denominator of the sector. -/
def inside (s : Sector) (N a n : ℕ) : Prop :=
  let A := (n:ℝ)*N/den s
  (a:ℝ)*(U N)^2 < A ∧ (U N)^6 < (a:ℝ)^2*A

theorem safe_twist (s : Sector) (w : ℝ) {N a b n : ℕ}
    (hN : 2 ≤ N) (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) (hcap : b ≤ N.sqrt)
    (hn : 1 ≤ n) (hua : U N ≤ a) (hout : ¬inside s N a n) :
    ‖∑ m ∈ Icc a b, e (((n:ℝ)*N/den s)/m+w*m)‖ ≤ 200032*U N := by
  let A := (n:ℝ)*N/den s
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnX : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hU : 1 ≤ U N := Real.one_le_rpow hnX (by norm_num)
  have ha2 : (2:ℝ) ≤ a := by exact_mod_cast ha
  have haX : (a:ℝ)^2 ≤ N := by
    exact_mod_cast ((Nat.pow_le_pow_left (hab.trans hcap) 2).trans (Nat.sqrt_le' N))
  have haU : (a:ℝ) ≤ (U N)^2 := by
    have h := Real.le_sqrt_of_sq_le haX
    rw [Real.sqrt_eq_rpow] at h
    unfold U
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul (by positivity)]
    exact h.trans (Real.rpow_le_rpow_of_exponent_le hnX (by norm_num))
  have hA : (a:ℝ)^2 ≤ 4*A := by
    obtain ⟨hd1,hd4⟩ := den_bounds s
    have hd : 0 < den s := by linarith
    have hh : (N:ℝ)/4 ≤ A := div_le_div₀ (by positivity)
      (le_mul_of_one_le_left (by positivity) hn1) hd hd4
    linarith only [haX,hh]
  by_cases h : A ≤ (a:ℝ)*(U N)^2
  · exact (vdc2_twisted_band w ha hab hb hU haU hA h).trans (by linarith only [hU])
  have h' : (a:ℝ)^2*A ≤ (U N)^6 :=
    le_of_not_gt (fun hv => hout ⟨lt_of_not_ge h,hv⟩)
  have hA2 : 2 ≤ A := ha2.trans ((le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ hU)).trans (le_of_not_ge h))
  exact vdc3_twisted_band w ha hab hb hU hua haU hA2 le_rfl
    (by linarith only [hA2]) (le_of_not_ge h) h'

theorem safe_sector (s : Sector) {N a b n : ℕ}
    (hN : 2 ≤ N) (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) (hcap : b ≤ N.sqrt)
    (hn : 1 ≤ n) (hua : U N ≤ a) (hout : ¬inside s N a n) :
    ‖∑ m ∈ Icc a b with owns s m, e (n * arg s N m)‖ ≤ 200032 * U N := by
  let f := fun m:ℕ => e (n * arg s N m)
  have ht (w : ℝ) : ‖∑ m ∈ Icc a b, f m * e (w*m)‖ ≤ 200032 * U N := by
    have he : (∑ m ∈ Icc a b, f m * e (w*m)) =
        e (n*shift s) * (∑ m ∈ Icc a b, e (((n:ℝ)*N/den s)/m + w*m)) := by
      rw [mul_sum]
      refine sum_congr rfl fun m _ => ?_
      unfold f
      rw [← e_add,← e_add]
      congr 1
      unfold arg hyperbolaPhase
      ring
    rw [he,norm_mul,norm_e,one_mul]
    exact safe_twist s w hN ha hab hb hcap hn hua hout
  by_cases h1 : s=1
  · simpa only [owns,ite_eq_left h1,beq_iff_eq,f] using
      mod_four_le (Icc a b) f ht (by norm_num : 1<4)
  by_cases h3 : s=3
  · simpa only [owns,ite_eq_right h1,ite_eq_left h3,beq_iff_eq,f] using
      mod_four_le (Icc a b) f ht (by norm_num : 3<4)
  have he0 : e 0 = 1 := by simp [e]
  simpa [owns,h1,h3,f,he0] using ht 0

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- Aperture -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


theorem inside_forces_high (s : Sector) {N a n : ℕ} (hN : 2 ≤ N)
    (hin : inside s N a n) :
    den s * (N:ℝ)^((31:ℝ)/624) < n := by
  obtain ⟨h1,h2⟩ := hin
  let A := (n:ℝ)*N/den s
  change (a:ℝ)*(U N)^2 < A at h1
  change (U N)^6 < (a:ℝ)^2*A at h2
  have hx : (0:ℝ) < N := by positivity
  have hu : 0 < U N := by unfold U; positivity
  have hd : 0 < den s := lt_of_lt_of_le zero_lt_one (den_bounds s).1
  have hA : 0 ≤ A := by unfold A; positivity
  have hc : (U N)^10 < A^3 := by
    calc
      _ = (U N)^6*(U N)^4 := by ring
      _ < (a:ℝ)^2*A*(U N)^4 := mul_lt_mul_of_pos_right h2 (by positivity)
      _ = ((a:ℝ)*(U N)^2)^2*A := by ring
      _ ≤ A^2*A := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1.le 2) hA
      _ = _ := by ring
  have he : ((N:ℝ)^((31:ℝ)/624)*(N:ℝ))^3 = (U N)^10 := by
    rw [← Real.rpow_add_one hx.ne',← Real.rpow_natCast _ 3,← Real.rpow_mul hx.le]
    unfold U
    rw [← Real.rpow_natCast _ 10,← Real.rpow_mul hx.le]
    norm_num
  by_contra! hh
  have hv : A ≤ (N:ℝ)^((31:ℝ)/624)*(N:ℝ) := by
    unfold A
    rw [div_le_iff₀ hd]
    exact (mul_le_mul_of_nonneg_right hh hx.le).trans_eq (by ring)
  exact hc.not_ge ((pow_le_pow_left₀ hA hv 3).trans_eq he)

theorem inside_forces_large (s : Sector) {N a n : ℕ} (hN : 2 ≤ N)
    (hn : n ≤ cut N a) (hin : inside s N a n) :
    den s * (U N)^7 < (a:ℝ)^3*N ∧ (N:ℝ)^((167:ℝ)/416) < a := by
  obtain ⟨_,h2⟩ := hin
  have hx : (0:ℝ) < N := by positivity
  have hu : 0 < U N := by unfold U; positivity
  obtain ⟨hd1,_⟩ := den_bounds s
  have hd : 0 < den s := lt_of_lt_of_le zero_lt_one hd1
  have hna : (n:ℝ)*U N ≤ a := (le_div_iff₀ hu).mp
    ((Nat.cast_le.mpr hn).trans (Nat.floor_le (by positivity)))
  have h : den s*(U N)^7 < (a:ℝ)^3*N := by
    calc
      _ = (U N)^6*(den s*U N) := by ring
      _ < (a:ℝ)^2*(n*N/den s)*(den s*U N) := mul_lt_mul_of_pos_right h2 (by positivity)
      _ = (a:ℝ)^2*N*(n*U N) := by field_simp
      _ ≤ (a:ℝ)^2*N*a := mul_le_mul_of_nonneg_left hna (by positivity)
      _ = _ := by ring
  refine ⟨h,?_⟩
  have he : ((N:ℝ)^((167:ℝ)/416))^3*(N:ℝ) = (U N)^7 := by
    rw [← Real.rpow_natCast _ 3,← Real.rpow_mul hx.le,← Real.rpow_add_one hx.ne']
    unfold U
    rw [← Real.rpow_natCast _ 7,← Real.rpow_mul hx.le]
    norm_num
  by_contra! hh
  exact h.not_ge (((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hh 3) hx.le).trans_eq he).trans
      (le_mul_of_one_le_left (by positivity) hd1))

theorem cut_cap {N a : ℕ} (hN : 2 ≤ N) (hcap : a ≤ N.sqrt) :
    (cut N a:ℝ) ≤ (N:ℝ)^((77:ℝ)/416) := by
  have hx : (0:ℝ) < N := by positivity
  have hu : 0 < U N := by unfold U; positivity
  have ha : (a:ℝ) ≤ Real.sqrt N :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast
      ((Nat.pow_le_pow_left hcap 2).trans (Nat.sqrt_le' N)))
  calc
    _ ≤ (a:ℝ) / U N := Nat.floor_le (by positivity)
    _ ≤ Real.sqrt N / U N := div_le_div_of_nonneg_right ha hu.le
    _ = _ := by
      unfold U
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx]
      norm_num

theorem inside_monotone (s : Sector) (N a : ℕ) {n l : ℕ} (hn : n ≤ l)
    (h : inside s N a n) : inside s N a l := by
  have hd : 0 < den s := lt_of_lt_of_le zero_lt_one (den_bounds s).1
  have hh : (n:ℝ)*N/den s ≤ l*N/den s := by gcongr
  exact ⟨h.1.trans_le hh,h.2.trans_le (mul_le_mul_of_nonneg_left hh (by positivity))⟩

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- LiveMass -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


def segment (s : Sector) (a b : ℕ) : Finset ℕ :=
  (Icc a b).filter fun m => owns s m

def live (s : Sector) (N a L : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 L).filter (inside s N a)

theorem mem_live {s : Sector} {N a L n : ℕ} :
    n ∈ live s N a L ↔ (1 ≤ n ∧ n ≤ L) ∧ inside s N a n := by
  classical
  simp only [live,mem_filter,mem_Icc]

/-- Every contributing n is in a terminal interval, and both endpoint tests
    include the actual sector denominator. No K² tail is retained. -/
theorem live_range {s : Sector} {N a L n : ℕ}
    (hN : 2 ≤ N) (ha : a ≤ N.sqrt) (hL : L ≤ cut N a) (hn : n ∈ live s N a L) :
    (N:ℝ)^((167:ℝ)/416) < a ∧ den s*(U N)^7 < (a:ℝ)^3*N ∧
    den s * (N:ℝ)^((31:ℝ)/624) < n ∧ (n:ℝ) ≤ (N:ℝ)^((77:ℝ)/416) ∧
    ∀ l ∈ Icc n L, l ∈ live s N a L := by
  obtain ⟨⟨h1,h2⟩,h3⟩ := mem_live.mp hn
  obtain ⟨h4,h5⟩ := inside_forces_large s hN (h2.trans hL) h3
  refine ⟨h5,h4,inside_forces_high s hN h3,
    (Nat.cast_le.mpr (h2.trans hL)).trans (cut_cap hN ha),?_⟩
  intro l hl
  obtain ⟨hnl,hll⟩ := mem_Icc.mp hl
  exact mem_live.mpr ⟨⟨h1.trans hnl,hll⟩,inside_monotone s N a hnl h3⟩

def liveSum (s : Sector) (N a b L : ℕ) : ℂ :=
  ∑ n ∈ live s N a L, freq (segment s a b) (arg s N) n

def liveMass (s : Sector) (N a b : ℕ) : ℝ :=
  ∑ L ∈ Icc 1 (cut N a), ‖liveSum s N a b L‖/(L:ℝ)^2

theorem liveMass_zero (s : Sector) {N a b : ℕ} (hN : 2 ≤ N)
    (ha : (a:ℝ) ≤ (N:ℝ)^((167:ℝ)/416)) : liveMass s N a b = 0 := by
  refine sum_eq_zero fun L hL => ?_
  have h : live s N a L = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨⟨_,h2⟩,h3⟩ := mem_live.mp hn
    exact (inside_forces_large s hN (h2.trans (mem_Icc.mp hL).2) h3).2.not_ge ha
  simp [liveSum,h]

theorem prefix_live (s : Sector) {N a b : ℕ}
    (hN : 2 ≤ N) (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) (hcap : b ≤ N.sqrt)
    (hua : U N ≤ a) (L : ℕ) :
    prefixSize (segment s a b) (arg s N) L ≤
      (L:ℝ)*(200032*U N)+‖liveSum s N a b L‖ := by
  classical
  let f := freq (segment s a b) (arg s N)
  let R := (Icc 1 L).filter (fun n => ¬inside s N a n)
  have hs : ∑ n ∈ Icc 1 L, f n = ∑ n ∈ R, f n + liveSum s N a b L := by
    rw [add_comm]
    exact (sum_filter_add_sum_filter_not (Icc 1 L) (inside s N a) f).symm
  have hc : (R.card:ℝ) ≤ L := by
    exact_mod_cast ((card_filter_le (Icc 1 L) (fun n => ¬inside s N a n)).trans
      (by simp [Nat.card_Icc] : (Icc 1 L).card ≤ L))
  have hu : 0 ≤ U N := by unfold U; positivity
  change ‖∑ n ∈ Icc 1 L, f n‖ ≤ _
  rw [hs]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ R, 200032*U N := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn1,hn2⟩ := mem_filter.mp hn
      exact safe_sector s hN ha hab hb hcap (mem_Icc.mp hn1).1 hua hn2
    _ = (R.card:ℝ)*(200032*U N) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

theorem soft_live (s : Sector) {N a b : ℕ}
    (hN : 2 ≤ N) (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) (hcap : b ≤ N.sqrt)
    (hua : U N ≤ a) (hK : 1 ≤ cut N a) :
    SoftPrefix (segment s a b) (arg s N) (cut N a)
      (2*(200032*U N*(1+Real.log N)+liveMass s N a b)) := by
  have hKN := (cut_bounds hN ((hab.trans hcap).trans (Nat.sqrt_le_self N))).1
  have hl := Real.log_le_log (by exact_mod_cast hK : (0:ℝ) < cut N a)
    (by exact_mod_cast hKN : (cut N a:ℝ) ≤ N)
  have hu : 0 ≤ U N := by unfold U; positivity
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  calc
    _ ≤ ∑ L ∈ Icc 1 (cut N a), (200032*U N*(1/(L:ℝ))+
        ‖liveSum s N a b L‖/(L:ℝ)^2) := by
      refine sum_le_sum fun L hL => ?_
      have hL0 : (0:ℝ) < L := by exact_mod_cast (mem_Icc.mp hL).1
      refine (div_le_div_of_nonneg_right (prefix_live s hN ha hab hb hcap hua L)
        (sq_nonneg _)).trans_eq ?_
      field_simp
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left
        ((sum_Icc_inv_le _ hK).trans (add_le_add le_rfl hl)) (by positivity)) le_rfl

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- WindowBound -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


theorem short_segment_bound (s : Sector) (N a b : ℕ) (hb : b ≤ 2*a) :
    |∑ m ∈ segment s a b, saw (arg s N m)| ≤ (a:ℝ)+1 := by
  have hc : ((segment s a b).card:ℝ) ≤ 2*(a:ℝ)+1 := by
    exact_mod_cast ((card_filter_le (Icc a b) (fun m => owns s m = true)).trans
      (by rw [Nat.card_Icc]; omega : (Icc a b).card ≤ 2*a+1))
  calc
    _ ≤ ∑ m ∈ segment s a b, |saw (arg s N m)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ segment s a b, (1:ℝ)/2 := sum_le_sum fun _ _ => abs_saw_le _
    _ = ((segment s a b).card:ℝ)*(1/2) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by linarith only [hc]

theorem live_segment (s : Sector) {N a b : ℕ} {Y : ℝ} (hN : 2 ≤ N)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) (hcap : b ≤ N.sqrt)
    (hY : 0 ≤ Y) (hy : liveMass s N a b ≤ Y) :
    |∑ m ∈ segment s a b, saw (arg s N m)| ≤
      15000000*(U N+Y)*(1+Real.log N)^2 := by
  have hx : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hu : 1 ≤ U N := Real.one_le_rpow hx (by norm_num)
  have hu0 : 0 < U N := by linarith
  have hl := Real.log_nonneg hx
  have h0 : 0 ≤ liveMass s N a b := sum_nonneg fun _ _ => by positivity
  obtain ⟨hKN,haK⟩ := cut_bounds hN ((hab.trans hcap).trans (Nat.sqrt_le_self _))
  by_cases hk : 2 ≤ cut N a
  · have hk1 : (1:ℝ) ≤ cut N a := by exact_mod_cast (show 1 ≤ cut N a by omega)
    have hk2 : (2:ℝ) ≤ cut N a := by exact_mod_cast hk
    have hk0 : (0:ℝ) < cut N a := by linarith
    have hklog := Real.log_nonneg hk1
    have hlk := Real.log_le_log hk0 (by exact_mod_cast hKN : (cut N a:ℝ) ≤ N)
    have ha2 : 2 ≤ a := by
      have h : (cut N a:ℝ) ≤ a :=
        (Nat.floor_le (by positivity : 0 ≤ (a:ℝ)/U N)).trans (div_le_self (by positivity) hu)
      exact hk.trans (by exact_mod_cast h)
    have hua : U N ≤ a := (one_le_div hu0).mp
      (hk1.trans (Nat.floor_le (by positivity : 0 ≤ (a:ℝ)/U N)))
    have hcard : ((segment s a b).card:ℝ) ≤ 2*(a:ℝ) := by
      exact_mod_cast ((card_filter_le (Icc a b) (fun m => owns s m = true)).trans
        (by rw [Nat.card_Icc]; omega : (Icc a b).card ≤ 2*a))
    have hdiv : ((segment s a b).card:ℝ)/(cut N a) ≤ 4*U N := by
      rw [div_le_iff₀ hk0]
      linarith only [hcard,haK,mul_le_mul_of_nonneg_right hk1 hu0.le]
    have hsoft := soft_live s hN ha2 hab hb hcap hua (by omega)
    refine (soft_signed_saw _ _ hk (by positivity) hsoft).trans ?_
    conv_rhs => rw [pow_two (1+Real.log N),← mul_assoc]
    apply mul_le_mul _ (add_le_add le_rfl hlk) (by positivity) (by positivity)
    linarith only [hdiv,hy,hY,hu0,mul_nonneg hY hl,mul_nonneg hu0.le hl]
  · have h1 : (cut N a:ℝ) ≤ 1 := by exact_mod_cast (show cut N a ≤ 1 by omega)
    have h : (a:ℝ) < 2*U N := by
      linarith only [haK,mul_le_mul_of_nonneg_right h1 hu0.le]
    refine (short_segment_bound s N a b hb).trans ?_
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith)))
    linarith only [h,hu,hY]

/-- Exact halving chain (M/2, M], each point covered once. -/
theorem canonical_blocks (f : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) (P : ℕ) :
    ∀ M : ℕ, (∃ i : ℕ, M = P/2^i) →
      (∀ i b : ℕ, b = P/2^i → 1 ≤ b → |∑ m ∈ Icc (b/2+1) b, f m| ≤ B) →
      |∑ m ∈ Icc 1 M, f m| ≤ B*((Nat.log 2 M:ℝ)+1) := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    rintro ⟨i,hi⟩ h
    by_cases hM : M < 2
    · rw [Nat.log_of_lt hM,Nat.cast_zero,zero_add,mul_one]
      rcases (show M=0 ∨ M=1 by omega) with rfl|rfl
      · simpa using hB
      · exact h i 1 hi le_rfl
    have hh : M/2 = P/2^(i+1) := by rw [hi,Nat.div_div_eq_div_mul,pow_succ]
    have h1 := ih (M/2) (by omega) ⟨i+1,hh⟩ h
    have h2 := h i M hi (by omega)
    have hl : (Nat.log 2 (M/2):ℝ)+1 ≤ Nat.log 2 M := by
      have h3 := Nat.log_pos (by norm_num : 1 < 2) (by omega : 2 ≤ M)
      exact_mod_cast (show Nat.log 2 (M/2)+1 ≤ Nat.log 2 M by rw [Nat.log_div_base];omega)
    have hU : Icc 1 M = Icc 1 (M/2) ∪ Icc (M/2+1) M := by
      ext m; simp only [mem_union,mem_Icc];omega
    have hD : Disjoint (Icc 1 (M/2)) (Icc (M/2+1) M) := by
      rw [disjoint_left]
      intro m h3 h4
      simp only [mem_Icc] at h3 h4;omega
    rw [hU,sum_union hD]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left hl hB]


def WindowBound (N : ℕ) (Y : ℝ) : Prop :=
  ∀ s : Sector, ∀ i b : ℕ, b = N.sqrt/2^i → 1 ≤ b →
    (N:ℝ)^((167:ℝ)/416) < ((b/2+1:ℕ):ℝ) →
      liveMass s N (b/2+1) b ≤ Y

def vC : ℝ := 15000000*(2/Real.log 2)
def vD : ℝ := 20+16*vC

theorem vC_pos : 0 < vC := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold vC;positivity

theorem vD_pos : 0 < vD := by
  have := vC_pos
  unfold vD;positivity

theorem sector_window (s : Sector) {N : ℕ} {Y : ℝ} (hN : 2 ≤ N) (hY : 0 ≤ Y)
    (h : WindowBound N Y) :
    |oscillation s N| ≤ vC*(U N+Y)*(1+Real.log N)^3 := by
  let f : ℕ → ℝ := fun m => if owns s m then saw (arg s N m) else 0
  let B := 15000000*(U N+Y)*(1+Real.log N)^2
  have hu : 0 < U N := by unfold U; positivity
  have hl := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N)
  have hB : 0 ≤ B := by unfold B;positivity
  have hh : ∀ i b : ℕ, b = N.sqrt/2^i → 1 ≤ b → |∑ m ∈ Icc (b/2+1) b, f m| ≤ B := by
    intro i b hb h1
    have hcap : b ≤ N.sqrt := hb.le.trans (Nat.div_le_self _ _)
    have hy : liveMass s N (b/2+1) b ≤ Y := by
      by_cases ha : (N:ℝ)^((167:ℝ)/416) < ((b/2+1:ℕ):ℝ)
      · exact h s i b hb h1 ha
      · rw [liveMass_zero s hN (le_of_not_gt ha)]
        exact hY
    simpa only [f,segment,sum_filter] using
      live_segment s hN (show 1 ≤ b/2+1 by omega) (by omega) (by omega) hcap hY hy
  have hh' := canonical_blocks f hB N.sqrt N.sqrt ⟨0,by simp⟩ hh
  have hosc : oscillation s N = ∑ m ∈ Icc 1 N.sqrt, f m := by
    simp only [oscillation,row,sum_filter,f]
  rw [hosc]
  have ht : (Nat.log 2 N.sqrt:ℝ)+1 ≤ 2/Real.log 2*(1+Real.log N) := by
    refine (natLog_add_one_le N N.sqrt hN (Nat.sqrt_le_self _)).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (by
      have h0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity)
  refine (hh'.trans (mul_le_mul_of_nonneg_left ht hB)).trans_eq ?_
  unfold B vC;ring

theorem both_window {N : ℕ} {Y : ℝ} (hN : 2 ≤ N) (hY : 0 ≤ Y)
    (h : WindowBound N Y) :
    bothErrors N ≤ vD*(U N+Y)*(1+Real.log N)^3 := by
  have h1 : 1 ≤ N := by omega
  have hx : (1:ℝ) ≤ N := by exact_mod_cast h1
  have hu : 1 ≤ U N := Real.one_le_rpow hx (by norm_num)
  have hl := Real.log_nonneg hx
  have hc0 : 1 ≤ (U N+Y)*(1+Real.log N)^3 :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
  have g := fun s => sector_window s hN hY h
  obtain ⟨h0,h0'⟩ := abs_le.mp (g 0)
  obtain ⟨h1a,h1'⟩ := abs_le.mp (g 1)
  obtain ⟨h2,h2'⟩ := abs_le.mp (g 2)
  obtain ⟨h3,h3'⟩ := abs_le.mp (g 3)
  obtain ⟨h4,h4'⟩ := abs_le.mp (g 4)
  have hc := circle_polar h1
  have hd := abs_divisorError_add_sawSum_le N h1
  rw [plain_eq] at hd
  rw [polar_eq] at hc
  obtain ⟨ha,hb⟩ := abs_le.mp hc
  obtain ⟨he,hf⟩ := abs_le.mp hd
  unfold bothErrors vD
  apply max_le <;> rw [abs_le] <;> constructor <;> linarith

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- WindowControl -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


/-- The hard input concerns only fixed halving blocks of the square-root cap
    at a sparse, independently selected set of left endpoints. -/
def HotWindowControl : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 23/2496 → ∃ C : ℝ, 0 < C ∧
    ∀ k X : ℕ, X = 2^k → 16 ≤ X → ∀ j ∈ hotGrid X,
      let N := j*mesh X
      WindowBound N (C*(N:ℝ)^(((131:ℝ)/416)+δ))

theorem window_absorb {N : ℕ} {C D δ : ℝ} (hN : 2 ≤ N)
    (hC : 0 < C) (_hD : 0 < D) (hd : 0 < δ)
    (hh : threshold N ≤ D*(N:ℝ)^(((131:ℝ)/416)+δ))
    (h : WindowBound N (C*(N:ℝ)^(((131:ℝ)/416)+δ))) :
    bothErrors N ≤ (vD*(1+C)*D/F₂)*(N:ℝ)^(((131:ℝ)/416)+2*δ) := by
  have hx : (0:ℝ) < N := by positivity
  have hx1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hl := Real.log_nonneg hx1
  have hu : 0 < U N := by unfold U;positivity
  have hv := vD_pos
  have hf := F₂_pos
  have hC' : U N + C*(N:ℝ)^(((131:ℝ)/416)+δ) ≤ (1+C)*U N*(N:ℝ)^δ := by
    rw [Real.rpow_add hx]
    have hU : U N ≤ U N*(N:ℝ)^δ := le_mul_of_one_le_right hu.le (Real.one_le_rpow hx1 hd.le)
    change U N + C*(U N*(N:ℝ)^δ) ≤ _
    linarith only [hU]
  calc
    _ ≤ _ := both_window hN (by positivity) h
    _ ≤ vD*((1+C)*U N*(N:ℝ)^δ)*(1+Real.log N)^3 := by gcongr
    _ = vD*(1+C)*(N:ℝ)^δ/F₂*threshold N := by
      unfold threshold
      field_simp
    _ ≤ vD*(1+C)*(N:ℝ)^δ/F₂*(D*(N:ℝ)^(((131:ℝ)/416)+δ)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by
      rw [show ((131:ℝ)/416)+2*δ = δ+(((131:ℝ)/416)+δ) by ring,Real.rpow_add hx δ]
      ring

theorem hotGridControl_of_windows (h : HotWindowControl) : HotGridControl := by
  intro ε he hw
  have hd : 0 < ε/2 := half_pos he
  obtain ⟨C,hC,hc⟩ := h _ hd (by linarith only [hw])
  obtain ⟨D,hD,hd'⟩ := threshold_le_eps hd
  have hv := vD_pos
  have hf := F₂_pos
  refine ⟨vD*(1+C)*D/F₂,by positivity,fun k X hx hX j hj => ?_⟩
  have h1 := (mem_filter.mp hj).2.1
  have hN : 2 ≤ j*mesh X := by omega
  simpa only [mul_div_cancel₀ ε (by norm_num : (2:ℝ) ≠ 0)] using
    window_absorb hN hC hD hd (hd' _ hN) (hc k X hx hX j hj)

/-- Conditional endpoint, not a proof that every hot block passes. -/
theorem frozen_of_hot_windows (h : HotWindowControl) : Frozen :=
  frozen_of_hotGridControl (hotGridControl_of_windows h)

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
