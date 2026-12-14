import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part021
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part001
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.AnalyticToolsSummationAbel

section
namespace DiAdditiveResearch.Signed
open Real Complex DISoft DISoft.SR Finset
open scoped InnerProductSpace ComplexConjugate
noncomputable section

theorem single_diag_bound (m n : ℕ) (s : ℂ) (hs : 1/2 ≤ s.re) (ht : s.re ≤ 3/2) :
    ‖Diag m n (singleCoeff m) (singleCoeff n) s‖ ≤ 24 := by
  have hsum : ‖∑ j ∈ Icc 1 (min m n), singleCoeff m j * singleCoeff n j‖ ≤ 1 := by
    by_cases hm : m ∈ Icc 1 (min m n)
    · rw [sum_eq_single m]
      · by_cases h : m=n <;> simp [singleCoeff,h]
      · intro j _ hj; simp [singleCoeff,hj]
      · exact fun H => (H hm).elim
    · rw [sum_eq_zero (fun j hj => by
          have h : j ≠ m := by rintro rfl; exact hm hj
          simp [singleCoeff,h])]
      simp
  unfold Diag
  rw [norm_mul,show (-2*s-1)=(-(2*s)-1) by ring]
  exact (mul_le_mul (DISoft.diag_factor_bound s (by linarith) (by linarith)) hsum
    (norm_nonneg _) (by norm_num)).trans_eq (mul_one _)

theorem single_remainder_bound {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {s : ℂ}
    (hs : 1/2 < s.re) (ht : s.re ≤ 3/2) :
    ‖RemR m n (singleCoeff m) (singleCoeff n) rKl s‖ ≤
      (Real.pi*(∑' j:ℕ,((j+1:ℕ):ℝ)^(-2:ℝ)))*((m:ℝ)*n)^2 := by
  have hz : Summable (fun j:ℕ => ((j+1:ℕ):ℝ)^(-2:ℝ)) :=
    (summable_nat_add_iff (f:=fun j:ℕ => (j:ℝ)^(-2:ℝ)) 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))
  have hmajor := hz.mul_left (Real.pi*((m*n:ℕ):ℝ))
  have hterms := hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_remTerm_le_unif m n hs)
  have hr : ‖rKl m n s‖ ≤ Real.pi*((m*n:ℕ):ℝ)*(∑' j:ℕ,((j+1:ℕ):ℝ)^(-2:ℝ)) :=
    (norm_tsum_le_tsum_norm hterms).trans ((hterms.tsum_le_tsum (norm_remTerm_le_unif m n hs) hmajor).trans_eq (tsum_mul_left))
  have hmn : 1 ≤ m*n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hpow : ‖((m*n:ℕ):ℂ)^(s-1/2:ℂ)‖ ≤ ((m*n:ℕ):ℝ) := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < m*n)]
    apply (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hmn) (z:=1) ?_).trans_eq (Real.rpow_one _)
    simp; linarith
  unfold RemR
  rw [sum_eq_single m]
  · rw [sum_eq_single n]
    · simp only [singleCoeff,ite_true,one_mul,norm_mul]
      exact (mul_le_mul hpow hr (norm_nonneg _) (by positivity)).trans_eq (by push_cast; ring)
    · intro j _ hj; simp [singleCoeff,hj]
    · exact fun H => (H (mem_Icc.mpr ⟨hn,le_rfl⟩)).elim
  · intro i _ hi; simp [singleCoeff,hi]
  · exact fun H => (H (mem_Icc.mpr ⟨hm,le_rfl⟩)).elim

theorem uniform_positive_continuation {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ∀ w : ℂ, w.re ∈ Set.Icc a 2 →
      ‖hardKlContinuation m n w‖ ≤ (C*((m:ℝ)*n)^2)*(1+|w.im|)^(1/2:ℝ) := by
  let δ := a/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let B := max (3/δ^2) (3/(2*δ))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let J := ∑' j:ℕ,((j+1:ℕ):ℝ)^(-2:ℝ)
  have hJ : 0 ≤ J := tsum_nonneg (fun _ => Real.rpow_nonneg (by positivity) _)
  obtain ⟨G,hG,hΓ⟩ := DISoft.A_inv_bound_sqrt
  let C := G*(5184*Real.pi*B + 24 + Real.pi*J)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro m n hm hn
  have hmn : 1 ≤ m*n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  let b := (m:ℝ)*n
  have hb : 1 ≤ b := by change 1 ≤ (m:ℝ)*n; exact_mod_cast hmn
  have he : b ≤ b^2 := by nlinarith [sq_nonneg (b-1)]
  have he' : 1 ≤ b^2 := hb.trans he
  have bound (s : ℂ) (hs : 1/2+δ ≤ s.re) (ht : s.re ≤ 3/2) :
      ‖Fstar m n (singleCoeff m) (singleCoeff n) rKl s‖ ≤ (C*b^2)*(1+|s.im|)^(1/2:ℝ) := by
    have hres : ‖s‖ * ‖res Tc (lam s)‖ ≤ B := by
      have hr := norm_res_Tc_le (lam_mem_slit (s:=s) (by linarith))
      exact (mul_le_mul_of_nonneg_left hr (norm_nonneg s)).trans
        ((show ‖s‖*(1 / slitDist (1/4) (s*(1-s))) = ‖s‖/slitDist (1/4) (s*(1-s)) by ring).le.trans
        (spectral_height_ratio hδ hs ht))
    have hu := (norm_Uv_le' m (singleCoeff m) (κ:=1/2) (by norm_num) le_rfl
      (s:=s) (by linarith) (by linarith)).trans (sqrt_size_single hm)
    have hv := (norm_Hp_le' n (singleCoeff n) (κ:=1/2) (by norm_num) le_rfl
      (s:=conj s) (by rw [Complex.conj_re]; linarith) (by rw [Complex.conj_re]; linarith)).trans (sqrt_size_single hn)
    have main := resolvent_pair_height s (res Tc (lam s)) _ _ hu hv hres
    have di := single_diag_bound m n s (by linarith) ht
    have rem := single_remainder_bound hm hn (s:=s) (by linarith) ht
    unfold Fstar
    rw [norm_mul]
    apply (mul_le_mul (hΓ s (by linarith) (by linarith)) (norm_sub_le_of_le (norm_sub_le_of_le main di) rem)
      (norm_nonneg _) (by positivity)).trans
    have base : 4*Real.pi*((36*(n:ℝ))*(36*(m:ℝ)))*B + 24 + (Real.pi*J)*b^2 ≤
        (5184*Real.pi*B + 24 + Real.pi*J)*b^2 := by
      have hbnd := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 5184*Real.pi*B)
      dsimp only [b] at *
      linarith only [hbnd,he']
    calc _ ≤ (G*(1+|s.im|)^(1/2:ℝ))*((5184*Real.pi*B + 24 + Real.pi*J)*b^2) :=
              mul_le_mul_of_nonneg_left base (by positivity)
         _ = _ := by dsimp only [C]; ring
  have normalized := DIHard.normalized_growth hmn ha bound
  rw [abs_of_nonneg (mul_nonneg hC (sq_nonneg b))] at normalized
  exact normalized
end
end DiAdditiveResearch.Signed
end

section
namespace DiAdditiveResearch.Signed
open Complex DISoft DISoft.SR Set MeasureTheory
noncomputable section

theorem positive_kl_eq_signed (m n c : ℕ) [NeZero c] : kl n m c = signedKl c m n := by
  rw [kl_eq_sum_units]
  unfold signedKl
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [klPsi_eq_psiZ (NeZero.ne c)]
  congr 1
  push_cast
  simp only [ZMod.natCast_zmod_val]
  ring

theorem signed_positive_coeff (m n c : ℕ) :
    hardKlCoeffs n m c = modulusTerm m (n:ℤ) c / (c:ℂ) := by
  cases c with
  | zero => simp [hardKlCoeffs]
  | succ j =>
    change kl n m (j+1) / _ = signedKl (j+1) m n / _
    rw [positive_kl_eq_signed]

theorem uniform_positive_modulus_sum {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ∀ X : ℕ, 1 ≤ X →
      ‖∑ c ∈ Finset.Icc 1 X, modulusTerm m n c / (c:ℂ)‖ ≤
        C*((m:ℝ)*n)^2*(X:ℝ)^(1/6+ε) := by
  let e := min (ε/4) (1/8:ℝ)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  obtain ⟨B,hB,hstrip⟩ := uniform_positive_continuation he
  obtain ⟨K,hK,hval⟩ := signed_coefficient_bound he
  let J := (∫ t:ℝ,(1+|t|)^((1/2-e)-3/2))
  have hJ : 0 ≤ J := integral_nonneg (fun _ => Real.rpow_nonneg (by positivity) _)
  let D := 4*(1+1/e)^2*J
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨1+B*D+2*K,by positivity,?_⟩
  intro m n hm hn X hX
  let W := ((m:ℝ)*n)^2
  have m1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have w1 : 1 ≤ W := one_le_pow₀ (one_le_mul_of_one_le_of_one_le m1 n1)
  have hroot : Real.sqrt m ≤ W := by
    have hm2 : (m:ℝ) ≤ (m:ℝ)^2 := by nlinarith [sq_nonneg ((m:ℝ)-1)]
    have hs : Real.sqrt m ≤ (m:ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity,hm2⟩
    exact hs.trans (hm2.trans (pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) n1) 2))
  have coeff (c : ℕ) (hc : 1 ≤ c) : ‖hardKlCoeffs n m c‖ ≤ K*W*(c:ℝ)^(-1/2+e) := by
    rw [signed_positive_coeff]
    exact (hval m n hm c hc).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hroot hK) (Real.rpow_nonneg (by positivity) _))
  have grow (w : ℂ) (hw : w.re ∈ Icc e 2) : ‖hardKlContinuation n m w‖ ≤
      (B*W)*(1+|w.im|)^(1/2:ℝ) := by simpa only [W,mul_comm (n:ℝ) (m:ℝ)] using hstrip n m hn hm w hw
  have bound := DiQuantifiedPerron.hard_one_sixth_explicit (hardKlCoeffs n m) (hardKlContinuation n m)
    (hardKl_summable n m (by norm_num)) (hardKl_diff n m hn hm)
    (fun t => hardKl_agrees n m hn hm (by simp)) ε hε (B*W) (K*W)
    (by positivity) (by positivity) grow coeff X hX
  simp only [signed_positive_coeff] at bound
  apply bound.trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
  change 1+(4*(B*W)*(1+1/e)^2)*J + 2*(K*W) ≤ (1+B*D+2*K)*W
  dsimp only [D]
  linarith only [w1]
end
end DiAdditiveResearch.Signed
end

section
namespace DiAdditiveResearch.Signed
open Complex Finset
open scoped ComplexConjugate
noncomputable section

def klDensity (p q : ℤ) : ℕ → ℂ
  | 0 => 0
  | c+1 => signedKl (c+1) p q / ((c+1:ℕ):ℂ)

theorem klDensity_neg (p q : ℤ) (c : ℕ) : klDensity (-p) (-q) c = conj (klDensity p q c) := by
  cases c with
  | zero => simp [klDensity]
  | succ c =>
    simp only [klDensity, map_div₀,conjugate_signedKl,map_natCast]

theorem klDensity_nat (p : ℕ) (q : ℤ) (c : ℕ) :
    klDensity p q c = modulusTerm p q c / (c:ℂ) := by cases c <;> simp [klDensity,modulusTerm]

theorem uniform_signed_modulus_sum {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ p q : ℤ, p ≠ 0 → q ≠ 0 → ∀ X : ℕ, 1 ≤ X →
      ‖∑ c ∈ Icc 1 X, klDensity p q c‖ ≤ C*((p.natAbs:ℝ)*q.natAbs)^3*(X:ℝ)^(1/6+ε) := by
  obtain ⟨B,hB,HB⟩ := uniform_positive_modulus_sum hε
  obtain ⟨D,hD,HD⟩ := uniform_opposite_modulus_sum hε
  let C := max B D
  have hC : 0 < C := hB.trans_le (le_max_left ..)
  refine ⟨C,hC,?_⟩
  have right (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (X : ℕ) (hX : 1 ≤ X) :
      ∀ t ∈ ({(q:ℤ),-(q:ℤ)} : Set ℤ),
        ‖∑ c ∈ Icc 1 X, klDensity p t c‖ ≤ C*((p:ℝ)*q)^3*(X:ℝ)^(1/6+ε) := by
    have p1 : (1:ℝ) ≤ p := by exact_mod_cast hp
    have q1 : (1:ℝ) ≤ q := by exact_mod_cast hq
    intro t ht
    simp only [klDensity_nat]
    rcases (show t=(q:ℤ) ∨ t= -(q:ℤ) from ht) with rfl | rfl
    · apply (HB p q hp hq X hX).trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (le_max_left ..)
        (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le p1 q1) (by decide : 2 ≤ 3))
        (by positivity) hC.le
    · apply (HD p q hp hq X hX).trans
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (le_max_right ..)
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p1 (by decide : 2 ≤ 3)) (by positivity))
        (by positivity) hC.le
  intro p q hp hq X hX
  have pa : 1 ≤ p.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hp)
  have qa : 1 ≤ q.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hq)
  have signs (n : ℤ) : n = (n.natAbs:ℤ) ∨ n = -(n.natAbs:ℤ) := by
    cases n with
    | ofNat n => exact Or.inl rfl
    | negSucc n => exact Or.inr rfl
  rcases signs p with ppos | pneg
  · calc _ = ‖∑ c ∈ Icc 1 X, klDensity (p.natAbs:ℤ) q c‖ := by conv_lhs => rw [ppos]
         _ ≤ _ := right _ _ pa qa X hX q (signs q)
  · have he (c : ℕ) : klDensity p q c = conj (klDensity (p.natAbs:ℤ) (-q) c) := by
      rw [← klDensity_neg,neg_neg,← pneg]
    simp only [he,← map_sum,RCLike.norm_conj]
    apply right _ _ pa qa X hX (-q)
    rcases signs q with h | h
    · exact Or.inr (congrArg Neg.neg h)
    · exact Or.inl (by rw [h,neg_neg]; simp)

theorem weighted_modulus_from_prefix (c W : ℕ → ℂ) {L : ℕ} (hL : 1 ≤ L) {A : ℝ}
    (H : ∀ X ∈ Icc 1 L, ‖∑ a ∈ Icc 1 X, c a‖ ≤ A) :
    ‖∑ a ∈ Icc 1 L, c a * W a‖ ≤ A*(‖W L‖+∑ a ∈ Ico 1 L, ‖W (a+1)-W a‖) := by
  rw [AnalyticNumberTheory.AnalyticTools.Summation.abel_discrete_Icc c W hL]
  refine (norm_sub_le ..).trans ?_
  rw [mul_add]
  apply add_le_add
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (H L (mem_Icc.mpr ⟨hL,le_rfl⟩)) (norm_nonneg _)
  · apply (norm_sum_le ..).trans
    rw [mul_sum]
    apply sum_le_sum
    intro a ha
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (H a (mem_Icc.mpr ⟨(mem_Ico.mp ha).1,(mem_Ico.mp ha).2.le⟩)) (norm_nonneg _)

theorem signed_modulus_abel {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ p q : ℤ, p ≠ 0 → q ≠ 0 → ∀ (L : ℕ) (W : ℕ → ℂ), 1 ≤ L →
      ‖∑ a ∈ Icc 1 L, conj (klDensity p q a)*W a‖ ≤
      (C*((p.natAbs:ℝ)*q.natAbs)^3*(L:ℝ)^(1/6+ε))*(‖W L‖+∑ a ∈ Ico 1 L, ‖W (a+1)-W a‖) := by
  obtain ⟨C,hC,H⟩ := uniform_signed_modulus_sum hε
  refine ⟨C,hC,?_⟩
  intro p q hp hq L W hL
  apply weighted_modulus_from_prefix _ _ hL
  intro X hX
  rw [← map_sum,RCLike.norm_conj]
  apply (H p q hp hq X (mem_Icc.mp hX).1).trans
  gcongr
  exact_mod_cast (mem_Icc.mp hX).2
end
end DiAdditiveResearch.Signed
end
