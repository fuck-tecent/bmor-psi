import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk024

-- FaltArchProjectiveWedge
section
namespace DotFaltActualTensorJet
noncomputable def realReflectedMinor (g : ℕ) (x y z t : ℝ)
    (ij : WedgeCoords g × WedgeCoords g) : ℝ :=
    |powOrdinate g x (-y) ij.1 * powOrdinate g z t ij.2 -
      powOrdinate g x (-y) ij.2 * powOrdinate g z t ij.1| /
        (realProjectiveScale g x * realProjectiveScale g z)
noncomputable def realRothProjectiveDistance (g : ℕ) (x y z t : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (realReflectedMinor g x y z t)
theorem minor_le_realRothProjectiveDistance (g : ℕ) (x y z t : ℝ)
    (i j : WedgeCoords g) :
    |powOrdinate g x (-y) i * powOrdinate g z t j -
       powOrdinate g x (-y) j * powOrdinate g z t i| ≤
      (realProjectiveScale g x * realProjectiveScale g z) *
        realRothProjectiveDistance g x y z t := by
  have h := Finset.le_sup' (f:=realReflectedMinor g x y z t)
    (Finset.mem_univ (i,j))
  exact ((div_le_iff₀ (mul_pos (realProjectiveScale_pos _ _) (realProjectiveScale_pos _ _))).mp h).trans_eq
    (mul_comm _ _)
theorem realRothProjectiveDistance_pos (g : ℕ) (x y z t : ℝ) (hxz : x≠z) :
    0<realRothProjectiveDistance g x y z t := by
  let i : WedgeCoords g := Sum.inl ⟨0,by omega⟩
  let j : WedgeCoords g := Sum.inl ⟨1,by omega⟩
  have hw := minor_le_realRothProjectiveDistance g x y z t i j
  have h : |z-x|≤(realProjectiveScale g x * realProjectiveScale g z)*
      realRothProjectiveDistance g x y z t := by simpa [i,j,powOrdinate] using hw
  by_contra! hh
  exact (not_le_of_gt (abs_pos.mpr (sub_ne_zero.mpr hxz.symm)))
    (h.trans (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (realProjectiveScale_pos _ _).le (realProjectiveScale_pos _ _).le) hh))
end DotFaltActualTensorJet
end

-- FaltNonarchWedgeOverExtension
section
namespace DotFaltActualTensorJet
variable {K : Type*} [NormedField K]
def IsNormedWedgeMax {ι : Type*} (X Y : ι → K) (d : ℝ) : Prop :=
  (∀ i j, ‖X i*Y j-X j*Y i‖≤d) ∧ ∃ i j, ‖X i*Y j-X j*Y i‖=d
theorem nonarch_wedge_max_of_power_ordinate
    (hna : ∀ a b : K, ‖a+b‖≤max ‖a‖ ‖b‖)
    (g : ℕ) (x y z t : K) (hx : ‖x‖≤1) (hz : ‖z‖≤1)
    (hy : ‖y‖≤1) (ht : ‖t‖≤1) :
    IsNormedWedgeMax (powOrdinate g x y) (powOrdinate g z t) (max ‖z-x‖ ‖t-y‖) := by
  let P := powOrdinate g x y
  let Q := powOrdinate g z t
  let M := max ‖z-x‖ ‖t-y‖
  have hD (n : ℕ) : ‖z^n-x^n‖≤‖z-x‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show z^(n+1)-x^(n+1)=z*(z^n-x^n)+(z-x)*x^n by simp [pow_succ]; ring]
      refine (hna _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans ih
      · rw [norm_mul,norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)
  have hp : ∀ i, ‖P i‖≤1 := by
    intro i
    rcases i with i|i
    · change ‖x^i.val‖≤1
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hx
    · exact hy
  have hw : ∀ i, ‖Q i-P i‖≤M := by
    intro i
    rcases i with i|i
    · exact (hD i.val).trans (le_max_left _ _)
    · exact le_max_right _ _
  refine ⟨?_,?_⟩
  · intro i j
    change ‖P i*Q j-P j*Q i‖≤M
    rw [show P i*Q j-P j*Q i=P i*(Q j-P j)-P j*(Q i-P i) by ring,sub_eq_add_neg]
    refine (hna _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hp i)).trans (hw j)
    · rw [norm_neg,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hp j)).trans (hw i)
  · let i : WedgeCoords g := Sum.inl ⟨0,by omega⟩
    let j : WedgeCoords g := Sum.inl ⟨1,by omega⟩
    let k : WedgeCoords g := Sum.inr 0
    by_cases h : ‖t-y‖≤‖z-x‖
    · exact ⟨i,j,by simp [i,j,powOrdinate,max_eq_left h]⟩
    · exact ⟨i,k,by simp [i,k,powOrdinate,max_eq_right (le_of_not_ge h)]⟩
theorem nonarch_affine_pencil_factor_is_wedge
    (hna : ∀ a b : K, ‖a+b‖≤max ‖a‖ ‖b‖)
    (g : ℕ) (a b x y : K) (ha : ‖a‖≤1) (hb : ‖b‖≤1)
    (hx : ‖x‖≤1) (hy : ‖y‖≤1) :
    IsNormedWedgeMax (powOrdinate g a b) (powOrdinate g x y)
      ((Polynomial.C (-(x-a))*Polynomial.X+Polynomial.C (y-b-(x-a)*x^g)).gaussNorm
        (normRingSeminorm K) 1) := by
  rw [DotFaltReciprocity.gauss_linear_eq_max_norm,norm_neg,max_comm,
    DotFaltIncidence.affine_pencil_gauss_nonarch_extension hna g x y a b hx,max_comm]
  exact nonarch_wedge_max_of_power_ordinate hna g a b x y ha hx hb hy
end DotFaltActualTensorJet
end

-- FaltPencilFactorsChart
section
open Polynomial
namespace DotFaltIncidence
variable {K : Type*} [NormedField K]
theorem pencil_factors_reciprocal_chart (g : ℕ) (a b x y u v : K)
    (hx : x*u=1) (hy : x^(g+1)*v=y) :
    (C (-(x^g*(1-a*x))) * X + C (y-b*x^(g+1)) : K[X]) =
        C (x^(g+1)) * (C (a-u)*X+C (v-b)) ∧
    (C (-1)*X+C (y-x^(g+1)) : K[X]) =
        C (x^(g+1)) * (C (-u^(g+1))*X+C (v-1)) := by
  have hxu : x^(g+1)*u=x^g := by rw [pow_succ,mul_assoc,hx,mul_one]
  have hp : x^(g+1)*u^(g+1)=1 := by rw [←mul_pow,hx,one_pow]
  have hs : -(x^g*(1-a*x)) = x^(g+1)*(a-u) := by
    conv_rhs => rw [mul_sub, hxu]
    rw [pow_succ]
    ring
  constructor
  · simp only [mul_add,←mul_assoc,←C_mul,←C_mul,←hs,mul_sub,hy]
    <;> ring
  · simp only [mul_add,←mul_assoc,←C_mul,←C_mul,mul_neg,hp,mul_sub,hy,mul_one] <;> ring
theorem pencil_factor_at_infinity_gauss (a b : K) :
    (C a*X+C b).gaussNorm (normRingSeminorm K) 1 = max ‖a‖ ‖b‖ :=
  DotFaltReciprocity.gauss_linear_eq_max_norm a b
end DotFaltIncidence
end

-- FaltWeightedDenominators
section
namespace DotFaltRewrite
theorem denominator_power_relation {d : ℕ} {c : ℤ} {x y : ℚ}
    (h : y ^ 2 = x ^ d + (c : ℚ)) : y.den ^ 2 = x.den ^ d := by
  simpa only [Rat.add_intCast_den, Rat.den_pow] using congrArg Rat.den h
theorem weighted_denominators {d : ℕ} (ho : Odd d) {c : ℤ} {x y : ℚ}
    (h : y ^ 2 = x ^ d + (c : ℚ)) :
    ∃ b : ℕ, 0 < b ∧ x.den = b ^ 2 ∧ y.den = b ^ d := by
  have hden := denominator_power_relation h
  have hs : IsSquare x.den := by
    apply Nat.isSquare_iff_even_factorization.mpr
    intro p _
    have he := congrArg (fun n : ℕ => n.factorization p) hden
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at he
    have hv : Even (d * x.den.factorization p) := by
      rw [← he]
      exact (by decide : Even (2 : ℕ)).mul_right _
    rcases hv with ⟨v, hv⟩
    obtain ⟨k, hk⟩ := ho
    refine ⟨v - k * x.den.factorization p, ?_⟩
    rw [hk, add_mul, mul_assoc, one_mul] at hv
    omega
  obtain ⟨b, hb⟩ := hs
  have hx : x.den = b ^ 2 := by simpa only [pow_two] using hb
  have hb0 : 0 < b := by
    by_contra! hz
    have h0 : b = 0 := by omega
    exact x.den_ne_zero (by simpa [h0] using hx)
  refine ⟨b, hb0, hx, Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0) ?_⟩
  calc
    y.den ^ 2 = x.den ^ d := hden
    _ = (b ^ d) ^ 2 := by rw [hx, ← pow_mul, ← pow_mul, mul_comm 2 d]
end DotFaltRewrite
end

-- FaltTrimExplicitHeightGuard
section
namespace DotFaltHeight
theorem local_height (g : ℕ) {a b c K : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 1 ≤ K)
    (hy : b ^ 2 ≤ K * max (a ^ (2*g+1)) c)
    (hx : a ^ (2*g+1) ≤ K * max (b ^ 2) c) :
    |2 * Real.log (max 1 (max (a^g) b)) -
      (2*g+1 : ℕ) * Real.log (max 1 a)| ≤ Real.log (K * max 1 c) := by
  let V := max 1 (max (a^g) b)
  let W := max 1 a
  let L := K * max 1 c
  have hV : 1 ≤ V := le_max_left _ _
  have hW : 1 ≤ W := le_max_left _ _
  have hL : 1 ≤ L := by dsimp [L]; exact one_le_mul_of_one_le_of_one_le hK (le_max_left _ _)
  have hV0 : 0 < V := lt_of_lt_of_le zero_lt_one hV
  have hW0 : 0 < W := lt_of_lt_of_le zero_lt_one hW
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hWd : 1 ≤ W^(2*g+1) := one_le_pow₀ hW
  have hV2 : 1 ≤ V^2 := one_le_pow₀ hV
  have haW : a ≤ W := le_max_right _ _
  have hbV : b ≤ V := (le_max_right _ _).trans (le_max_right _ _)
  have hpa : a^(2*g+1) ≤ W^(2*g+1) := by gcongr
  have hVtoW : V^2 ≤ L * W^(2*g+1) := by
    have hbase : W^(2*g+1) ≤ L * W^(2*g+1) := by
      simpa using mul_le_mul_of_nonneg_right hL (le_trans zero_le_one hWd)
    have hpa2 : (a^g)^2 ≤ W^(2*g+1) := by
      calc
        (a^g)^2 ≤ (W^g)^2 := by gcongr
        _ ≤ _ := by rw [← pow_mul, show 2*g+1 = g*2+1 by omega, pow_succ]; nlinarith [mul_nonneg (pow_nonneg hW0.le (g*2)) (sub_nonneg.mpr hW)]
    have hb2 : b^2 ≤ L * W^(2*g+1) := by
      refine hy.trans ?_
      dsimp [L]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (zero_le_one.trans hK)
      · apply hpa.trans
        simpa using (mul_le_mul_of_nonneg_right (le_max_left 1 c)
          (zero_le_one.trans hWd))
      · apply (le_max_right 1 c).trans
        simpa using (mul_le_mul_of_nonneg_left hWd
          (zero_le_one.trans (le_max_left 1 c)))
    rcases le_total (a^g) b with h | h
    · have he : max (a^g) b = b := max_eq_right h
      change (max 1 (max (a^g) b))^2 ≤ _
      rw [he]
      rcases le_total 1 b with hb1 | hb1
      · simpa [max_eq_right hb1] using hb2
      · simpa [max_eq_left hb1] using hWd.trans hbase
    · change (max 1 (max (a^g) b))^2 ≤ _
      rw [max_eq_left h]
      rcases le_total 1 (a^g) with ha1 | ha1
      · simpa [max_eq_right ha1] using hpa2.trans hbase
      · simpa [max_eq_left ha1] using hWd.trans hbase
  have hWtoV : W^(2*g+1) ≤ L * V^2 := by
    have hbase : V^2 ≤ L * V^2 := by
      simpa using mul_le_mul_of_nonneg_right hL (sq_nonneg V)
    change (max 1 a)^(2*g+1) ≤ _
    rcases le_total a 1 with h | h
    · simpa [max_eq_left h] using hV2.trans hbase
    · rw [max_eq_right h]
      refine hx.trans ?_
      dsimp [L]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (zero_le_one.trans hK)
      · have hh : b^2 ≤ V^2 := by gcongr
        apply hh.trans
        simpa using (mul_le_mul_of_nonneg_right (le_max_left 1 c) (sq_nonneg V))
      · apply (le_max_right 1 c).trans
        simpa using (mul_le_mul_of_nonneg_left hV2
          (zero_le_one.trans (le_max_left 1 c)))
  change |2 * Real.log V - (2*g+1 : ℕ) * Real.log W| ≤ Real.log L
  have h1 := Real.log_le_log (pow_pos hV0 2) hVtoW
  have h2 := Real.log_le_log (pow_pos hW0 (2*g+1)) hWtoV
  rw [Real.log_mul hL0.ne' (pow_ne_zero _ hW0.ne'), Real.log_pow, Real.log_pow] at h1
  rw [Real.log_mul hL0.ne' (pow_ne_zero _ hV0.ne'), Real.log_pow, Real.log_pow] at h2
  norm_num at h1 h2 ⊢
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem real_place_height (g : ℕ) {x y c : ℝ}
    (h : y^2 = x^(2*g+1)+c) :
    |2 * Real.log (max 1 (max (|x|^g) |y|)) -
      (2*g+1 : ℕ) * Real.log (max 1 |x|)| ≤ Real.log (2 * max 1 |c|) := by
  have hsum : ∀ a b : ℝ, a+b ≤ 2 * max a b :=
    fun a b => by linarith [le_max_left a b, le_max_right a b]
  have h' : x^(2*g+1) = y^2-c := by linarith only [h]
  apply local_height g (abs_nonneg x) (abs_nonneg y) (by norm_num)
  · calc
      |y|^2 = |y^2| := (abs_pow _ _).symm
      _ ≤ |x|^(2*g+1) + |c| := by rw [h, ← abs_pow]; exact abs_add_le _ _
      _ ≤ _ := hsum _ _
  · calc
      |x|^(2*g+1) = |x^(2*g+1)| := (abs_pow _ _).symm
      _ ≤ |y|^2 + |c| := by rw [h', ← abs_pow]; exact abs_sub _ _
      _ ≤ _ := hsum _ _
theorem x_height_norm_sq {d g hx hNP r B C : ℝ}
    (hd : 0 < d) (hg : 0 < g)
    (hchart : |2*hNP - d*hx| ≤ B)
    (hnorm : |hNP - d/(2*g)*r^2| ≤ C*(1+r)) :
    |hx - r^2/g| ≤ (B+2*C*(1+r))/d := by
  rw [le_div_iff₀ hd, ← abs_of_pos hd, ← abs_mul]
  have he : (hx-r^2/g)*d =
      (hNP - d/(2*g)*r^2) + (hNP - d/(2*g)*r^2) - (2*hNP-d*hx) := by
    field_simp
    ring
  rw [he]
  calc
    _ ≤ |(hNP - d/(2*g)*r^2) + (hNP - d/(2*g)*r^2)| +
        |2*hNP-d*hx| := abs_sub _ _
    _ ≤ (|hNP - d/(2*g)*r^2| + |hNP - d/(2*g)*r^2|) + B :=
        by linarith [abs_add_le (hNP - d/(2*g)*r^2) (hNP - d/(2*g)*r^2)]
    _ ≤ _ := by linarith
open scoped BigOperators
theorem finite_height_sum {ι : Type*} (s : Finset ι) (hNP hx loss : ι → ℝ)
    (d : ℝ) (h : ∀ i ∈ s, |2*hNP i - d*hx i| ≤ loss i) :
    |2*(∑ i ∈ s, hNP i) - d*(∑ i ∈ s, hx i)| ≤ ∑ i ∈ s, loss i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)
end DotFaltHeight
end

-- FaltRationalNPHeight
section
namespace DotFaltRationalHeight
abbrev Ix (g : ℕ) := Fin (g + 1) ⊕ Unit
def coords (g : ℕ) (x y : ℚ) : Ix g → ℚ :=
  Sum.elim (fun i => x ^ i.val) (fun _ => y)
def integerCoords (g b : ℕ) (x y : ℚ) : Ix g → ℤ :=
  Sum.elim (fun i => x.num ^ i.val * (b : ℤ) ^ (2 * g + 1 - 2 * i.val)) (fun _ => y.num)
theorem coords_scaled (g b : ℕ) (x y : ℚ) (hb : 0 < b)
    (hx : x.den = b^2) (hy : y.den = b^(2*g+1)) (i : Ix g) :
    (integerCoords g b x y i : ℚ) = (b : ℚ)^(2*g+1) * coords g x y i := by
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  rcases i with i | i
  · change ((x.num ^ i.val * (b : ℤ) ^ (2*g+1-2*i.val) : ℤ) : ℚ) =
      (b : ℚ)^(2*g+1) * x ^ i.val
    push_cast
    have e : x = (x.num : ℚ) / (b : ℚ)^2 := by
      rw [← Nat.cast_pow, ← hx, x.num_div_den]
    conv_rhs => rw [e, div_pow, ← pow_mul, ← mul_div_assoc]
    apply (eq_div_iff (pow_ne_zero _ hbq)).2
    rw [mul_assoc, ← pow_add, show 2*g+1-2*i.val+2*i.val = 2*g+1 by omega]
    ring
  · change (y.num : ℚ) = (b : ℚ)^(2*g+1) * y
    rw [← Nat.cast_pow, ← hy]
    have e := (div_eq_iff (by exact_mod_cast y.den_ne_zero : (y.den : ℚ) ≠ 0)).mp y.num_div_den
    simpa only [mul_comm] using e
theorem coords_primitive (g b : ℕ) (x y : ℚ) (hy : y.den = b^(2*g+1)) :
    Finset.univ.gcd (integerCoords g b x y) = 1 := by
  rw [← Finset.normalize_gcd, normalize_eq_one]
  apply (Rat.isCoprime_num_den y).isUnit_of_dvd'
  · exact Finset.gcd_dvd (s := Finset.univ) (f := integerCoords g b x y)
      (b := Sum.inr ()) (Finset.mem_univ _)
  · have h := Finset.gcd_dvd (s := Finset.univ) (f := integerCoords g b x y)
      (b := Sum.inl ⟨0, by omega⟩) (Finset.mem_univ _)
    simpa [integerCoords, hy] using h
theorem raw_sup (g : ℕ) (x y : ℚ) :
    (⨆ i : Ix g, |(coords g x y i : ℝ)|) = max 1 (max (|(x : ℝ)|^g) |(y : ℝ)|) := by
  let M := max (1 : ℝ) (max (|(x : ℝ)|^g) |(y : ℝ)|)
  change _ = M
  apply le_antisymm
  · apply ciSup_le
    intro i
    rcases i with j | j
    · simpa only [coords, Sum.elim_inl, Rat.cast_pow, abs_pow] using
        (show |(x : ℝ)| ^ j.val ≤ M from by
          by_cases h : |(x : ℝ)| ≤ 1
          · exact (pow_le_one₀ (abs_nonneg _) h).trans (le_max_left _ _)
          · exact (pow_le_pow_right₀ (le_of_lt (lt_of_not_ge h)) (Nat.lt_succ_iff.mp j.isLt)).trans
              ((le_max_left _ _).trans (le_max_right _ _)))
    · simpa only [coords, Sum.elim_inr, M] using
        ((le_max_right (|(x : ℝ)|^g) |(y : ℝ)|).trans
          (le_max_right (1 : ℝ) (max (|(x : ℝ)|^g) |(y : ℝ)|)))
  · apply max_le
    · exact Finite.le_ciSup_of_le (Sum.inl ⟨0, by omega⟩)
        (by simp [coords])
    · apply max_le
      · exact Finite.le_ciSup_of_le (Sum.inl ⟨g, by omega⟩)
          (by simp [coords, abs_pow])
      · exact Finite.le_ciSup_of_le (Sum.inr ()) (by simp [coords])
theorem full_coords_height (g b : ℕ) (x y : ℚ) (hb : 0 < b)
    (hx : x.den = b^2) (hy : y.den = b^(2*g+1)) :
    Height.logHeight (coords g x y) =
      (2*g+1 : ℕ) * Real.log b + Real.log (max 1 (max (|(x : ℝ)|^g) |(y : ℝ)|)) := by
  let s : ℝ := (b : ℝ)^(2*g+1)
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hs : 0 < s := pow_pos hbR _
  have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have e : ((Int.cast : ℤ → ℚ) ∘ integerCoords g b x y) =
      (b : ℚ)^(2*g+1) • coords g x y := by
    funext i
    exact coords_scaled g b x y hb hx hy i
  have h := Rat.logHeight_eq_max_abs_of_gcd_eq_one (coords_primitive g b x y hy)
  rw [e, Height.logHeight_smul_eq_logHeight _ (pow_ne_zero _ hbQ)] at h
  rw [h]
  have hscaled (i : Ix g) : ((|integerCoords g b x y i| : ℤ) : ℝ) =
      s * |(coords g x y i : ℝ)| := by
    have he' : (integerCoords g b x y i : ℝ) = s * (coords g x y i : ℝ) := by
      dsimp [s]
      exact_mod_cast coords_scaled g b x y hb hx hy i
    rw [Int.cast_abs, he', abs_mul, abs_of_pos hs]
  rw [Finite.map_iSup_of_monotone _ Int.cast_mono]
  simp_rw [hscaled]
  have hm : (⨆ i : Ix g, s * |(coords g x y i : ℝ)|) =
      s * (⨆ i : Ix g, |(coords g x y i : ℝ)|) := by
    have hmono : Monotone (fun z : ℝ => s * z) := by
      intro a b h
      exact mul_le_mul_of_nonneg_left h hs.le
    exact (Finite.map_iSup_of_monotone (fun i : Ix g => |(coords g x y i : ℝ)|) hmono).symm
  rw [hm, raw_sup, Real.log_mul hs.ne' (by positivity)]
  simp only [s, Real.log_pow]
theorem x_height_denominator (b : ℕ) (x : ℚ) (hb : 0 < b) (hx : x.den = b^2) :
    Height.logHeight₁ x = 2 * Real.log b + Real.log (max 1 |(x : ℝ)|) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have he : (x.num : ℝ) = (b : ℝ)^2 * (x : ℝ) := by
    have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
    have h := (div_eq_iff hd).mp x.num_div_den
    rw [hx, Nat.cast_pow, mul_comm] at h
    exact_mod_cast h
  rw [Rat.logHeight₁_eq_log_max, Nat.cast_max, hx, Nat.cast_pow]
  rw [show (x.num.natAbs : ℝ) = |(x.num : ℝ)| by simpa only [Int.cast_natCast, Int.cast_abs] using congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs x.num)]
  rw [he, abs_mul, abs_of_pos (pow_pos hbR _)]
  have e : max ((b : ℝ)^2 * |(x : ℝ)|) ((b : ℝ)^2) =
      (b : ℝ)^2 * max 1 |(x : ℝ)| := by rw [mul_max_of_nonneg _ _ (sq_nonneg (b : ℝ)), max_comm, mul_one]
  rw [e, Real.log_mul (pow_ne_zero _ hbR.ne') (by positivity), Real.log_pow]
  norm_num
theorem global_integral_coefficient_height (g : ℕ) {c : ℤ} {x y : ℚ}
    (h : y^2 = x^(2*g+1) + (c : ℚ)) :
    |2 * Height.logHeight (coords g x y) - (2*g+1 : ℕ) * Height.logHeight₁ x| ≤
      Real.log (2 * max 1 |(c : ℝ)|) := by
  obtain ⟨b, hb, hx, hy⟩ := DotFaltRewrite.weighted_denominators (⟨g, by omega⟩ : Odd (2*g+1)) h
  rw [full_coords_height g b x y hb hx hy, x_height_denominator b x hb hx]
  convert DotFaltHeight.real_place_height g (by exact_mod_cast h :
      (y : ℝ)^2 = (x : ℝ)^(2*g+1) + (c : ℝ)) using 1; push_cast; ring_nf
end DotFaltRationalHeight
end

-- FaltRationalChordalGlobal
section
open scoped BigOperators
namespace DotFaltChordal
theorem log_factorization (N : ℕ) (hN : N ≠ 0) :
    Real.log (N:ℝ) = ∑ p ∈ N.factorization.support, (N.factorization p:ℝ)*Real.log (p:ℝ) := by
  have hProd := Nat.prod_factorization_pow_eq_self hN
  change (∏ p ∈ N.factorization.support, p^(N.factorization p)) = N at hProd
  have hProdR : (∏ p ∈ N.factorization.support, (p:ℝ)^(N.factorization p)) = (N:ℝ) := by
    exact_mod_cast hProd
  rw [← hProdR, Real.log_prod]
  · exact Finset.sum_congr rfl (fun p _ => Real.log_pow _ _)
  · intro p hp
    have hpr := Nat.prime_of_mem_primeFactors (by simpa only [Nat.support_factorization] using hp)
    exact pow_ne_zero _ (by exact_mod_cast hpr.ne_zero)
theorem rational_x_chordal_log_sum (x z : ℚ)
    (h : x.num * (z.den:ℤ) - z.num * (x.den:ℤ) ≠ 0) :
    let M := max x.num.natAbs x.den
    let W := max z.num.natAbs z.den
    let N := (x.num * (z.den:ℤ) - z.num * (x.den:ℤ)).natAbs;
    -Real.log ((N:ℝ)/((M:ℝ)*(W:ℝ))) +
      (∑ p ∈ N.factorization.support, (N.factorization p:ℝ)*Real.log (p:ℝ)) =
        Height.logHeight₁ x + Height.logHeight₁ z := by
  intro M W N
  have hN : N ≠ 0 := by
    intro hz
    exact h (Int.natAbs_eq_zero.mp hz)
  have hM : (0:ℝ) < M := by
    have hm : 0 < M := x.den_pos.trans_le (le_max_right _ _)
    exact_mod_cast hm
  have hW : (0:ℝ) < W := by
    have hw : 0 < W := z.den_pos.trans_le (le_max_right _ _)
    exact_mod_cast hw
  rw [← log_factorization N hN, Real.log_div (by exact_mod_cast hN) (mul_ne_zero hM.ne' hW.ne'),
    Real.log_mul hM.ne' hW.ne', Rat.logHeight₁_eq_log_max, Rat.logHeight₁_eq_log_max]
  change -(Real.log (N:ℝ) - (Real.log (M:ℝ)+Real.log (W:ℝ))) + Real.log (N:ℝ) =
    Real.log (M:ℝ)+Real.log (W:ℝ)
  ring
end DotFaltChordal
end

-- FaltReflectedGlobalOrder
section
open scoped BigOperators
namespace DotFaltChordal
noncomputable def finitePart (x : ℚ) : ℝ :=
  ∑ p ∈ x.den.factorization.support, (x.den.factorization p:ℝ)*Real.log (p:ℝ)
noncomputable def signedFiniteOrder (z : ℚ) : ℝ :=
  (∑ p ∈ z.num.natAbs.factorization.support,
    (z.num.natAbs.factorization p:ℝ)*Real.log (p:ℝ)) - finitePart z
theorem signed_finite_order_eq_real_log (z : ℚ) (hz : z ≠ 0) :
    signedFiniteOrder z = Real.log |(z:ℝ)| := by
  have hnum : z.num ≠ 0 := by
    intro h
    have := z.num_div_den
    rw [h, Int.cast_zero, zero_div] at this
    exact hz this.symm
  have hn : z.num.natAbs ≠ 0 := fun h => hnum (Int.natAbs_eq_zero.mp h)
  have hd : (z.den:ℝ) ≠ 0 := by exact_mod_cast z.den_ne_zero
  have hreal : (z.num:ℝ) / (z.den:ℝ) = (z:ℝ) := by exact_mod_cast z.num_div_den
  unfold signedFiniteOrder finitePart
  rw [← log_factorization _ hn, ← log_factorization _ z.den_ne_zero, ← hreal, abs_div,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ z.den), Real.log_div]
  · rw [Nat.cast_natAbs, Int.cast_abs]
  · exact abs_ne_zero.mpr (by exact_mod_cast hnum)
  · exact hd
noncomputable def reflectedArchParam (g : ℕ) (x y : ℚ) : ℝ :=
  if 1 < |(x:ℝ)| then 2*(y:ℝ)/((x:ℝ)^(g+1)) else 2*(y:ℝ)
theorem reflected_arch_log (g : ℕ) (x y : ℚ) (hy : y ≠ 0) :
    -Real.log |reflectedArchParam g x y| =
      -Real.log |((2*y:ℚ):ℝ)| + (g+1:ℕ)*Real.log (max 1 |(x:ℝ)|) := by
  have hyR : (y:ℝ) ≠ 0 := by exact_mod_cast hy
  by_cases hx : 1 < |(x:ℝ)|
  · have hxR : (x:ℝ) ≠ 0 := fun hz => by norm_num [hz] at hx
    unfold reflectedArchParam
    rw [if_pos hx, Rat.cast_mul, Rat.cast_ofNat, max_eq_right hx.le, abs_div,
      abs_pow, Real.log_div (abs_ne_zero.mpr (mul_ne_zero (by norm_num) hyR))
        (pow_ne_zero _ (abs_ne_zero.mpr hxR)), Real.log_pow]
    ring
  · unfold reflectedArchParam
    rw [if_neg hx, max_eq_left (le_of_not_gt hx), Rat.cast_mul, Rat.cast_ofNat,
      Real.log_one, mul_zero, add_zero]
theorem reflected_global_order (g : ℕ) {c : ℤ} {x y : ℚ}
    (h : y^2 = x^(2*g+1)+(c:ℚ)) (hy : y ≠ 0) :
    -Real.log |reflectedArchParam g x y| +
      signedFiniteOrder (2*y) + (g+1:ℕ)*finitePart x =
        (g+1:ℕ) * Height.logHeight₁ x := by
  have hd : Odd (2*g+1) := ⟨g,by omega⟩
  obtain ⟨b,hb,xb,_⟩ := DotFaltRewrite.weighted_denominators hd h
  unfold finitePart
  rw [reflected_arch_log g x y hy,
      signed_finite_order_eq_real_log _ (mul_ne_zero (by norm_num) hy), ← log_factorization _ x.den_ne_zero,
      DotFaltRationalHeight.x_height_denominator b x hb xb, xb,Nat.cast_pow,Real.log_pow]
  ring
end DotFaltChordal
end

-- FaltLocalOrbitRatio
section
open Polynomial
namespace DotFaltReciprocity
theorem local_orbit_product_of_rational_norm
    {L : Type*} [Field L] (e : ℚ →+* L) (p s : ℚ[X])
    (hp : p.Monic) (hs : (p.map e).Splits) :
    rootEval (p.map e) (s.map e) = e (Algebra.norm ℚ (AdjoinRoot.mk p s)) := by
  rw [map_norm_mk e p s hp,norm_mk_eq_rootEval_of_split _ _ (hp.map e) hs]
theorem local_orbit_ratio_of_rational_norm
    {L : Type*} [Field L] (e : ℚ →+* L) (p a b : ℚ[X])
    (hp : p.Monic) (hs : (p.map e).Splits) :
    rootEval (p.map e) (a.map e) / rootEval (p.map e) (b.map e) =
      e ((Algebra.norm ℚ (AdjoinRoot.mk p a))/(Algebra.norm ℚ (AdjoinRoot.mk p b))) := by
  rw [local_orbit_product_of_rational_norm e p a hp hs,
    local_orbit_product_of_rational_norm e p b hp hs,map_div₀]
end DotFaltReciprocity
end

-- FaltDerivativeGlobalHeight
section
namespace DotFaltChordal
theorem weighted_point_x_height (g : ℕ) {c : ℤ} {x y : ℚ}
    (h : y^2 = x^(2*g+1)+(c:ℚ)) :
    Height.logHeight₁ x = Real.log (max 1 |(x:ℝ)|) + finitePart x := by
  have hd : Odd (2*g+1) := ⟨g,by omega⟩
  obtain ⟨b,hb,xb,_⟩ := DotFaltRewrite.weighted_denominators hd h
  unfold finitePart
  rw [← log_factorization _ x.den_ne_zero, DotFaltRationalHeight.x_height_denominator b x hb xb,
    xb,Nat.cast_pow,Real.log_pow]
  ring
theorem differentiated_height_bound_of_local (g : ℕ) {c : ℤ} {x y z w e : ℚ}
    (hp : y^2=x^(2*g+1)+(c:ℚ)) (hq : w^2=z^(2*g+1)+(c:ℚ)) (he : e ≠ 0)
    (dL dR m lossL lossR gammaArch Γf eArch Ef : ℝ)
    (hArch : Real.log |(e:ℝ)| ≤
      (dL+m+lossL)/2*Real.log (max 1 |(x:ℝ)|) +
      (dR+m+lossR)/2*Real.log (max 1 |(z:ℝ)|) - m*gammaArch + eArch)
    (hf : -signedFiniteOrder e ≤
      (dL+m+lossL)/2*finitePart x + (dR+m+lossR)/2*finitePart z - m*Γf + Ef) :
    -(lossL/2*Height.logHeight₁ x + lossR/2*Height.logHeight₁ z + eArch+Ef) ≤
      dL/2*Height.logHeight₁ x + dR/2*Height.logHeight₁ z -
      m*(gammaArch+Γf-(Height.logHeight₁ x+Height.logHeight₁ z)/2) := by
  rw [signed_finite_order_eq_real_log e he] at hf
  rw [weighted_point_x_height g hp, weighted_point_x_height g hq]
  set X := Real.log (max 1 |(x:ℝ)|) with hX
  set Z := Real.log (max 1 |(z:ℝ)|) with hZ
  set Xf := finitePart x with hXf
  set Zf := finitePart z with hZf
  have hsum := add_le_add hArch hf
  rw [add_neg_cancel] at hsum
  nlinarith only [hsum]
end DotFaltChordal
end

-- FaltPadicRationalLogNorm
section
namespace DotFaltChordal
open scoped Padic
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem padic_rat_log_norm {q : ℚ} (hq : q ≠ 0) :
    Real.log ‖(q:ℚ_[p])‖ =
      ((q.den.factorization p:ℝ)-(q.num.natAbs.factorization p:ℝ))*Real.log (p:ℝ) := by
  have hp : Nat.Prime p := Fact.out
  rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hq),
    Padic.valuation_ratCast,padicValRat_def,padicValInt,
    Nat.multiplicity_eq_factorization hp,Nat.multiplicity_eq_factorization hp,Real.log_zpow]
  push_cast
  ring
theorem padic_rat_log_max_one (q : ℚ) :
    Real.log (max 1 ‖(q:ℚ_[p])‖) = (q.den.factorization p:ℝ)*Real.log (p:ℝ) := by
  by_cases hq : q=0
  · subst q
    simp
  · have hp : Nat.Prime p := Fact.out
    have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
    have hn : (q:ℚ_[p]) ≠ 0 := by exact_mod_cast hq
    have hlog := padic_rat_log_norm (p:=p) hq
    rcases Rat.num_or_den_zero_padicVal q hp with hnum | hden
    · rw [padicValInt,Nat.multiplicity_eq_factorization hp] at hnum
      rw [max_eq_right]
      · simpa [hnum] using hlog
      · rw [Padic.norm_eq_zpow_neg_valuation hn,Padic.valuation_ratCast,padicValRat_def,
          padicValInt,Nat.multiplicity_eq_factorization hp,Nat.multiplicity_eq_factorization hp,hnum]
        exact one_le_zpow₀ hp' (by omega)
    · rw [Nat.multiplicity_eq_factorization hp] at hden
      rw [max_eq_left]
      · simp [hden]
      · rw [Padic.norm_eq_zpow_neg_valuation hn,Padic.valuation_ratCast,padicValRat_def,
          padicValInt,Nat.multiplicity_eq_factorization hp,Nat.multiplicity_eq_factorization hp,hden]
        exact zpow_le_one_of_nonpos₀ hp' (by omega)
end DotFaltChordal
end

-- FaltFiniteGraphLogSum
section
namespace DotFaltChordal
open scoped BigOperators
noncomputable def facLog (n p : ℕ) : ℝ := (n.factorization p : ℝ) * Real.log p
theorem sum_facLog_extend (n : ℕ) (S : Finset ℕ) (h : n.factorization.support ⊆ S) :
    ∑ p ∈ S, facLog n p = ∑ p ∈ n.factorization.support, facLog n p := by
  symm
  apply Finset.sum_subset h
  intro p _ hp
  simp [facLog,Finsupp.notMem_support_iff.mp hp]
theorem finite_graph_log_sum (e x z : ℚ) (D : ℕ) (hD : D ≠ 0)
    (a b k : ℝ) (hk : 0 ≤ k) (S : Finset ℕ)
    (heN : e.num.natAbs.factorization.support ⊆ S) (heD : e.den.factorization.support ⊆ S)
    (hx : x.den.factorization.support ⊆ S) (hz : z.den.factorization.support ⊆ S)
    (hS : D.factorization.support ⊆ S) (L δ : ℕ → ℝ)
    (hL : ∀ p ∈ S, L p ≤ 3 * facLog D p)
    (hlocal : ∀ p ∈ S, facLog e.den p - facLog e.num.natAbs p ≤
      a*facLog x.den p + b*facLog z.den p + k*(L p+δ p)) :
    -signedFiniteOrder e ≤
      a*finitePart x+b*finitePart z+k*(3*Real.log D+∑ p ∈ S,δ p) := by
  have h := Finset.sum_le_sum hlocal
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [sum_facLog_extend _ _ heN, sum_facLog_extend _ _ heD,
    sum_facLog_extend _ _ hx, sum_facLog_extend _ _ hz] at h
  have hsum := Finset.sum_le_sum hL
  rw [← Finset.mul_sum, sum_facLog_extend _ _ hS] at hsum
  have hD' : (∑ p ∈ D.factorization.support, facLog D p) = Real.log D := by
    simpa [facLog] using (log_factorization D hD).symm
  rw [hD'] at hsum
  have hcomp := mul_le_mul_of_nonneg_left (add_le_add_right hsum (∑ p ∈ S,δ p)) hk
  unfold signedFiniteOrder finitePart
  simp only [facLog] at h
  linarith only [h,hcomp]
end DotFaltChordal
end

-- FaltOrbitNormLogCancellation
section
open scoped Padic BigOperators
namespace DotFaltReciprocity
open DotFaltChordal
noncomputable def ratFiniteLog (q : ℚ) (p : ℕ) : ℝ :=
  facLog q.den p - facLog q.num.natAbs p
theorem ratFiniteLog_eq_padic (q : ℚ) (hq : q≠0) (p : ℕ) [Fact (Nat.Prime p)] :
    ratFiniteLog q p = Real.log ‖(q:ℚ_[p])‖ := by
  rw [padic_rat_log_norm hq,ratFiniteLog,facLog,facLog]
  ring
theorem rational_orbit_norm_log_cancellation (q : ℚ) (hq : q≠0)
    (S : Finset ℕ) (hN : q.num.natAbs.factorization.support ⊆ S)
    (hD : q.den.factorization.support ⊆ S) :
    Real.log |(q:ℝ)| + ∑ p ∈ S, ratFiniteLog q p = 0 := by
  rw [←signed_finite_order_eq_real_log _ hq]
  simp only [ratFiniteLog,Finset.sum_sub_distrib]
  rw [sum_facLog_extend _ _ hN,sum_facLog_extend _ _ hD]
  unfold signedFiniteOrder finitePart facLog
  ring
end DotFaltReciprocity
end

-- FaltPadicClosedPointOrbitLog
section
open Polynomial
open scoped Padic
namespace DotFaltReciprocity
theorem padic_closed_point_orbit_log (p : ℕ) [Fact (Nat.Prime p)]
    (r a b : ℚ[X]) (hr : r.Monic)
    (hn : Algebra.norm ℚ (AdjoinRoot.mk r a) /
      Algebra.norm ℚ (AdjoinRoot.mk r b) ≠ 0) :
    let e : ℚ →+* PadicAlgCl p := (algebraMap ℚ_[p] (PadicAlgCl p)).comp (algebraMap ℚ ℚ_[p])
    Real.log ‖rootEval (r.map e) (a.map e) / rootEval (r.map e) (b.map e)‖ =
      ratFiniteLog (Algebra.norm ℚ (AdjoinRoot.mk r a) /
        Algebra.norm ℚ (AdjoinRoot.mk r b)) p := by
  intro e
  rw [local_orbit_ratio_of_rational_norm e r a b hr (IsAlgClosed.splits _),
    ratFiniteLog_eq_padic _ hn]
  congr 1
  exact PadicAlgCl.norm_extends p _
end DotFaltReciprocity
end

-- FaltPadicClosedPointIntegers
section
open scoped Padic
namespace DotFaltReciprocity
variable (p : ℕ) [Fact (Nat.Prime p)]
abbrev ClosedPointIntegers := ((PadicAlgCl.valued p).v.valuationSubring : Type)
noncomputable def closedPointAbsoluteValue : AbsoluteValue (ClosedPointIntegers p) ℝ :=
  { add_le' x y := norm_add_le (x : PadicAlgCl p) (y : PadicAlgCl p),
    toFun x := ‖(x : PadicAlgCl p)‖,
    map_mul' x y := norm_mul (x : PadicAlgCl p) (y : PadicAlgCl p),
    nonneg' x := norm_nonneg (x : PadicAlgCl p),
    eq_zero' x := by
      constructor
      · intro h
        apply Subtype.ext
        exact norm_eq_zero.mp h
      · rintro rfl
        exact norm_zero
  }
theorem closedPointAbsoluteValue_nonarch :
    IsNonarchimedean (closedPointAbsoluteValue p) :=
  fun x y => by
    change ‖(x : PadicAlgCl p)+(y : PadicAlgCl p)‖ ≤ max ‖(x : PadicAlgCl p)‖ ‖(y : PadicAlgCl p)‖
    exact PadicAlgCl.isNonarchimedean p (x : PadicAlgCl p) (y : PadicAlgCl p)
theorem closedPointAbsoluteValue_le_one (x : ClosedPointIntegers p) :
    closedPointAbsoluteValue p x ≤ 1 := by
  change ‖(x : PadicAlgCl p)‖≤1
  rw [←PadicAlgCl.valuation_coe]
  exact_mod_cast x.property
theorem closedPointAbsoluteValue_eq_one_of_residue_ne
    (x : ClosedPointIntegers p)
    (hx : IsLocalRing.residue (ClosedPointIntegers p) x ≠ 0) :
    closedPointAbsoluteValue p x = 1 := by
  apply le_antisymm (closedPointAbsoluteValue_le_one p x)
  by_contra! he
  apply hx
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply ((PadicAlgCl.valued p).v.mem_maximalIdeal_iff).mpr
  change ‖(x : PadicAlgCl p)‖<1 at he
  rw [←PadicAlgCl.valuation_coe] at he
  exact_mod_cast he
theorem closedPointResidue_ne_zero_of_norm_one
    (x : ClosedPointIntegers p) (hx : closedPointAbsoluteValue p x = 1) :
    IsLocalRing.residue (ClosedPointIntegers p) x ≠ 0 := by
  intro he
  have hlt := ((PadicAlgCl.valued p).v.mem_maximalIdeal_iff).mp
    (Ideal.Quotient.eq_zero_iff_mem.mp he)
  change ‖(x : PadicAlgCl p)‖=1 at hx
  rw [←PadicAlgCl.valuation_coe] at hx
  exact (not_lt_of_ge (by exact_mod_cast hx.ge)) hlt
end DotFaltReciprocity
end

-- FaltGoodIntegralPrincipalPencil
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity
variable {R : Type*} [CommRing R] [IsDomain R]
theorem unit_gauss_of_reduction {k : Type*} [Field k]
    (ν : AbsoluteValue R ℝ) (red : R →+* k)
    (hbound : ∀ x : R,ν x≤1)
    (hunit : ∀ x : R,red x≠0 → ν x=1)
    (p : R[X]) (hp : p.map red≠0) : p.gaussNorm ν 1=1 := by
  obtain ⟨i,hi⟩ := exists_eq_gaussNorm ν 1 p
  have htop : p.gaussNorm ν 1 ≤ 1 := by
    rw [hi,one_pow,mul_one]
    exact hbound _
  let j := (p.map red).natDegree
  have hj : red (p.coeff j)≠0 := by
    rw [←coeff_map,show j=(p.map red).natDegree from rfl,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hp
  have hlo := le_gaussNorm ν p (show (0:ℝ)≤1 by norm_num) j
  rw [hunit _ hj,one_pow,mul_one] at hlo
  exact le_antisymm htop hlo
theorem unit_gauss_extract_test_of_reduction {k : Type*} [Field k]
    (ν : AbsoluteValue R ℝ) (hna : IsNonarchimedean ν) (red : R →+* k)
    (hbound : ∀ x : R,ν x≤1) (hunit : ∀ x : R, red x≠0 → ν x=1)
    (x : R[X]) (r s : (R[X])[X]) (hr : r.Monic) (a : R) (ha : s.eval x=C a)
    (hn : (Algebra.norm (R[X]) (AdjoinRoot.mk r s)).map red≠0) :
    (Algebra.norm (R[X]) (AdjoinRoot.mk ((X-C x)*r) s)).gaussNorm ν 1=ν a := by
  rw [norm_split_monic_test_factor x r s hr,ha,
    gaussNorm_mul hna zero_lt_one,gaussNorm_C,unit_gauss_of_reduction ν red hbound hunit _ hn,mul_one]
theorem good_affine_principal_pencil_gauss_over_integral_ring
    {k E : Type*} [Field k] [Field E] [IsAlgClosed E]
    (red : R →+* k) (emb : k →+* E)
    (ν : AbsoluteValue R ℝ) (hna : IsNonarchimedean ν)
    (hbound : ∀ z : R,ν z≤1) (hunit : ∀ z : R,red z≠0 → ν z=1)
    (g : ℕ) (hg : 0<g) (x y c : R) (a b : (R)[X])
    (hc : y^2=(X^(2*g+1)+C c : (R)[X]).eval x)
    (hc0 : emb (red c)≠0) (h2 : (2:E)≠0) (hd : ((2*g+1:ℕ):E)≠0)
    (hsec : a.map (emb.comp red)≠0 ∨ b.map (emb.comp red)≠0) :
    let q : ((R)[X])[X] := C (C y)+(X-C (C x))*(X^g+C (X:(R)[X]))
    let s := a.map C+b.map C*q
    (Algebra.norm ((R)[X])
      (AdjoinRoot.mk (q^2-(X^(2*g+1)+C (C c))) s)).gaussNorm ν 1 =
      ν (a.eval x+b.eval x*y) := by
  intro q s
  let e := emb.comp red
  have hce : (e y)^2=(X^(2*g+1)+C (e c) : E[X]).eval (e x) := by
    simpa only [eval_add,eval_pow,eval_X,eval_C,map_add,map_pow] using congrArg e hc
  have hsm := affine_pencil_smooth_residue g (e c) (e x) (e y) hc0 h2 hd hce
  have hnorm := affine_section_norm_ne_zero g (e c) (a.map e) (b.map e) hsec
  obtain ⟨r,hr,hrm,hprim⟩ := affine_universal_residue_determinant red emb g hg x y c a b hc hsm hnorm
  change q^2-(X^(2*g+1)+C (C c))=_ at hr
  have hs (f : (R)[X]) : (f.map C).eval (C x)=C (f.eval x) := by
    rw [eval_map,←eval₂_id,hom_eval₂,RingHom.comp_id]
  have htest : s.eval (C x)=C (a.eval x+b.eval x*y) := by
    have hq : q.eval (C x)=C y := by simp [q]
    simp only [s,eval_add,eval_mul,hs,hq,map_add,map_mul]
  rw [hr]
  exact unit_gauss_extract_test_of_reduction ν hna red hbound hunit (C x) r s hrm _ htest hprim
theorem good_reciprocal_principal_pencil_gauss_over_integral_ring
    {k E : Type*} [Field k] [Field E] [IsAlgClosed E]
    (red : R →+* k) (emb : k →+* E)
    (ν : AbsoluteValue R ℝ) (hna : IsNonarchimedean ν)
    (hbound : ∀ z : R,ν z≤1) (hunit : ∀ z : R,red z≠0 → ν z=1)
    (g : ℕ) (hg : 0<g) (x y c cI : R) (hI : cI*c=1) (a b : (R)[X])
    (hc : y^2=(X+C c*X^(2*g+2) : (R)[X]).eval x)
    (h2 : (2:E)≠0) (hd : ((2*g+1:ℕ):E)≠0)
    (hsec : a.map (emb.comp red)≠0 ∨ b.map (emb.comp red)≠0) :
    let q : ((R)[X])[X] := C (C y)+C (X:(R)[X])*(X-C (C x))
    let s := a.map C+b.map C*q
    (Algebra.norm ((R)[X])
      (AdjoinRoot.mk (C (C cI)*((X+C (C c)*X^(2*g+2))-q^2)) s)).gaussNorm ν 1 =
      ν (a.eval x+b.eval x*y) := by
  intro q s
  let e := emb.comp red
  have hce : (e y)^2=(X+C (e c)*X^(2*g+2) : E[X]).eval (e x) := by
    simpa only [eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow] using congrArg e hc
  have hsm := reciprocal_pencil_smooth_residue g (e c) (e x) (e y) h2 hd hce
  obtain ⟨r,hr,hrm,hprim⟩ := reciprocal_universal_residue_determinant red emb (2*g+2) (by omega)
    x y c cI hI a b hc hsm hsec
  change C (C cI)*((X+C (C c)*X^(2*g+2))-q^2)=_ at hr
  have hs (f : (R)[X]) : (f.map C).eval (C x)=C (f.eval x) := by
    rw [eval_map,←eval₂_id,hom_eval₂,RingHom.comp_id]
  have htest : s.eval (C x)=C (a.eval x+b.eval x*y) := by
    have hq : q.eval (C x)=C y := by simp [q]
    simp only [s,eval_add,eval_mul,hs,hq,map_add,map_mul]
  rw [hr]
  exact unit_gauss_extract_test_of_reduction ν hna red hbound hunit (C x) r s hrm _ htest hprim
end DotFaltIncidence
end

-- FaltClosedPointPrincipalGauss
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity
variable (p : ℕ) [Fact (Nat.Prime p)]
private theorem unit_reduces_to_nonzero (x : (ClosedPointIntegers p)) (h : (closedPointAbsoluteValue p) x=1) : (RingHom.comp (algebraMap (IsLocalRing.ResidueField (ClosedPointIntegers p)) (AlgebraicClosure (IsLocalRing.ResidueField (ClosedPointIntegers p)))) (IsLocalRing.residue (ClosedPointIntegers p))) x≠0 :=
  fun hz => closedPointResidue_ne_zero_of_norm_one p x h
    ((algebraMap (IsLocalRing.ResidueField (ClosedPointIntegers p)) (AlgebraicClosure (IsLocalRing.ResidueField (ClosedPointIntegers p)))).injective (by simpa only [RingHom.comp_apply,map_zero] using hz))
theorem closed_point_affine_principal_gauss
    (g : ℕ) (hg : 0<g) (x y c : (ClosedPointIntegers p)) (A B : (ClosedPointIntegers p)[X])
    (hc : y^2=(X^(2*g+1)+C c : (ClosedPointIntegers p)[X]).eval x)
    (hC : (closedPointAbsoluteValue p) c=1) (h₂ : (closedPointAbsoluteValue p) (2:(ClosedPointIntegers p))=1) (hd : (closedPointAbsoluteValue p) ((2*g+1:ℕ):(ClosedPointIntegers p))=1)
    (hsec : A.map (RingHom.comp (algebraMap (IsLocalRing.ResidueField (ClosedPointIntegers p)) (AlgebraicClosure (IsLocalRing.ResidueField (ClosedPointIntegers p)))) (IsLocalRing.residue (ClosedPointIntegers p))) ≠ 0 ∨ B.map (RingHom.comp (algebraMap (IsLocalRing.ResidueField (ClosedPointIntegers p)) (AlgebraicClosure (IsLocalRing.ResidueField (ClosedPointIntegers p)))) (IsLocalRing.residue (ClosedPointIntegers p))) ≠ 0) :
    let q : ((ClosedPointIntegers p)[X])[X] := C (C y)+(X-C (C x))*(X^g+C (X:(ClosedPointIntegers p)[X]))
    let s := A.map C+B.map C*q
    (Algebra.norm ((ClosedPointIntegers p)[X]) (AdjoinRoot.mk (q^2-(X^(2*g+1)+C (C c))) s)).gaussNorm (closedPointAbsoluteValue p) 1 =
      (closedPointAbsoluteValue p) (A.eval x+B.eval x*y) := by
  have hh₂ : (2:(AlgebraicClosure (IsLocalRing.ResidueField (ClosedPointIntegers p))))≠0 := by simpa only [map_ofNat] using unit_reduces_to_nonzero p (2:(ClosedPointIntegers p)) h₂
  have hhd : ((2*g+1:ℕ):(AlgebraicClosure (IsLocalRing.ResidueField (ClosedPointIntegers p))))≠0 := by
    have hx := unit_reduces_to_nonzero p ((2*g+1:ℕ):(ClosedPointIntegers p)) hd
    simpa only [map_natCast] using hx
  exact good_affine_principal_pencil_gauss_over_integral_ring (IsLocalRing.residue (ClosedPointIntegers p)) (algebraMap (IsLocalRing.ResidueField (ClosedPointIntegers p)) (AlgebraicClosure (IsLocalRing.ResidueField (ClosedPointIntegers p)))) (closedPointAbsoluteValue p)
    (closedPointAbsoluteValue_nonarch p) (closedPointAbsoluteValue_le_one p)
    (closedPointAbsoluteValue_eq_one_of_residue_ne p) g hg x y c A B hc
    (unit_reduces_to_nonzero p c hC) hh₂ hhd hsec
theorem closed_point_reciprocal_principal_gauss
    (g : ℕ) (hg : 0<g) (x y c cI : (ClosedPointIntegers p)) (hI : cI*c=1) (A B : (ClosedPointIntegers p)[X])
    (hc : y^2=(X+C c*X^(2*g+2) : (ClosedPointIntegers p)[X]).eval x)
    (h₂ : (closedPointAbsoluteValue p) (2:(ClosedPointIntegers p))=1) (hd : (closedPointAbsoluteValue p) ((2*g+1:ℕ):(ClosedPointIntegers p))=1) (hsec : A.map (RingHom.comp (algebraMap (IsLocalRing.ResidueField (ClosedPointIntegers p)) (AlgebraicClosure (IsLocalRing.ResidueField (ClosedPointIntegers p)))) (IsLocalRing.residue (ClosedPointIntegers p))) ≠ 0 ∨ B.map (RingHom.comp (algebraMap (IsLocalRing.ResidueField (ClosedPointIntegers p)) (AlgebraicClosure (IsLocalRing.ResidueField (ClosedPointIntegers p)))) (IsLocalRing.residue (ClosedPointIntegers p))) ≠ 0) :
    let q : ((ClosedPointIntegers p)[X])[X] := C (C y)+C (X:(ClosedPointIntegers p)[X])*(X-C (C x))
    let s := A.map C+B.map C*q
    (Algebra.norm ((ClosedPointIntegers p)[X])
      (AdjoinRoot.mk (C (C cI)*((X+C (C c)*X^(2*g+2))-q^2)) s)).gaussNorm (closedPointAbsoluteValue p) 1 =
      (closedPointAbsoluteValue p) (A.eval x+B.eval x*y) := by
  have hh₂ : (2:(AlgebraicClosure (IsLocalRing.ResidueField (ClosedPointIntegers p))))≠0 := by simpa only [map_ofNat] using unit_reduces_to_nonzero p (2:(ClosedPointIntegers p)) h₂
  have hhd : ((2*g+1:ℕ):(AlgebraicClosure (IsLocalRing.ResidueField (ClosedPointIntegers p))))≠0 := by
    have hx := unit_reduces_to_nonzero p ((2*g+1:ℕ):(ClosedPointIntegers p)) hd
    simpa only [map_natCast] using hx
  exact good_reciprocal_principal_pencil_gauss_over_integral_ring (IsLocalRing.residue (ClosedPointIntegers p)) (algebraMap (IsLocalRing.ResidueField (ClosedPointIntegers p)) (AlgebraicClosure (IsLocalRing.ResidueField (ClosedPointIntegers p)))) (closedPointAbsoluteValue p)
    (closedPointAbsoluteValue_nonarch p) (closedPointAbsoluteValue_le_one p)
    (closedPointAbsoluteValue_eq_one_of_residue_ne p) g hg x y c cI hI A B hc hh₂ hhd hsec
end DotFaltIncidence
end

-- FaltClosedPointDiscriminantUnits
section
open scoped Padic
namespace DotFaltReciprocity
variable (p : ℕ) [Fact (Nat.Prime p)]
theorem closed_point_intCast_unit_norm (a : ℤ) (ha : ¬ (p:ℤ) ∣ a) :
    closedPointAbsoluteValue p (a:ClosedPointIntegers p)=1 := by
  have ha0 : a≠0 := fun h => ha (h ▸ dvd_zero _)
  have h0 : (a:ℤ_[p])≠0 := by exact_mod_cast ha0
  have hval := DotFaltBadPrimeScale.valuation_intCast_zero_of_not_dvd (p:=p) a ha
  have hu : ‖(a:ℤ_[p])‖=1 := by
    rw [PadicInt.norm_eq_zpow_neg_valuation h0,hval]
    simp
  change ‖(a:PadicAlgCl p)‖=1
  rw [←map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)),PadicAlgCl.norm_extends,
    ←PadicInt.coe_intCast,PadicInt.norm_coe]
  exact hu
theorem closed_point_good_discriminant_units (g : ℕ) (c : ℤ)
    (h : ¬ (p:ℤ) ∣ 2*(2*(g:ℤ)+1)*c) :
    closedPointAbsoluteValue p (c:ClosedPointIntegers p)=1 ∧
    closedPointAbsoluteValue p (2:ClosedPointIntegers p)=1 ∧
    closedPointAbsoluteValue p ((2*g+1:ℕ):ClosedPointIntegers p)=1 := by
  have hc : ¬(p:ℤ)∣c := fun hd => h (dvd_mul_of_dvd_right hd _)
  have h₂ : ¬(p:ℤ)∣(2:ℤ) := fun hd => h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
  have hd : ¬(p:ℤ)∣2*(g:ℤ)+1 := fun hD =>
    h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hD _) _)
  refine ⟨closed_point_intCast_unit_norm p c hc,by
    simpa using closed_point_intCast_unit_norm p 2 h₂,?_⟩
  have he : ((2*g+1:ℕ):ℤ) = 2*(g:ℤ)+1 := by push_cast; ring
  have h' := closed_point_intCast_unit_norm p ((2*g+1:ℕ):ℤ) (by rwa [he])
  simpa only [Int.cast_natCast] using h'
end DotFaltReciprocity
end

-- FaltNonarchPencilChartUnit
section
open Polynomial
namespace DotFaltIncidence
variable {K : Type*} [NormedField K]
theorem nonarch_affine_test_on_reciprocal_unit
    (hna : ∀ x y : K, ‖x+y‖≤max ‖x‖ ‖y‖)
    (g : ℕ) (a b u v : K) (ha : ‖a‖≤1) (hb : ‖b‖≤1)
    (hu : ‖u‖<1) (hv : ‖v‖<1) :
    (C (-(1-a*u)*u^g)*X+C (v-b*u^(g+1)-(1-a*u))).gaussNorm
      (normRingSeminorm K) 1=1 := by
  have hau : ‖a*u‖<1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans_lt hu
  have h1 : ‖1-a*u‖=1 := by
    rw [sub_eq_add_neg,add_comm]
    simpa only [norm_one] using norm_add_eq_right_of_nonarch_lt hna (-(a*u)) 1
      (by rwa [norm_neg,norm_one])
  have hbu : ‖b*u^(g+1)‖<1 := by
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) hb).trans_lt
      (pow_lt_one₀ (norm_nonneg _) hu (by omega))
  have hdiff : ‖v-b*u^(g+1)‖<1 := by
    rw [sub_eq_add_neg]
    exact (hna _ _).trans_lt (max_lt hv (by rwa [norm_neg]))
  have hconst : ‖v-b*u^(g+1)-(1-a*u)‖=1 := by
    rw [sub_eq_add_neg]
    exact (norm_add_eq_right_of_nonarch_lt hna _ _ (by rwa [norm_neg,h1])).trans
      (by rwa [norm_neg])
  have hslope : ‖-(1-a*u)*u^g‖≤1 := by
    rw [norm_mul,norm_neg,h1,one_mul,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hu.le
  rw [DotFaltReciprocity.gauss_linear_eq_max_norm,hconst,max_eq_right hslope]
theorem nonarch_reciprocal_test_wedge
    (hna : ∀ x y : K, ‖x+y‖≤max ‖x‖ ‖y‖)
    (g : ℕ) (a b u v : K) (ha : ‖a‖≤1) (hb : ‖b‖≤1)
    (hu : ‖u‖≤1) (hv : ‖v‖≤1) :
    DotFaltActualTensorJet.IsNormedWedgeMax
      (DotFaltActualTensorJet.powOrdinate g a b) (DotFaltActualTensorJet.powOrdinate g u v)
      ((C (a-u)*X+C (v-b)).gaussNorm (normRingSeminorm K) 1) := by
  rw [DotFaltReciprocity.gauss_linear_eq_max_norm,norm_sub_rev]
  exact DotFaltActualTensorJet.nonarch_wedge_max_of_power_ordinate hna g a b u v ha hu hb hv
end DotFaltIncidence
end

-- FaltNonarchMixedWedge
section
open Polynomial
namespace DotFaltActualTensorJet
variable {K : Type*} [NormedField K]
theorem nonarch_mixed_normalized_wedge_one
    (hna : ∀ x y : K, ‖x+y‖≤max ‖x‖ ‖y‖)
    (g : ℕ) (x y u v : K)
    (hx : ‖x‖≤1) (hy : ‖y‖≤1) (hu : ‖u‖<1) (hv : ‖v‖≤1) :
    IsNormedWedgeMax (powOrdinate g x y)
      (powOrdinate g u v ∘ reversePowers g) 1 := by
  let P := powOrdinate g x y
  let Q := powOrdinate g u v
  have hbd (a b : K) (ha : ‖a‖≤1) (hb : ‖b‖≤1) (j : WedgeCoords g) :
      ‖powOrdinate g a b j‖≤1 := by
    cases j with
    | inl k =>
      change ‖a^k.val‖≤1
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) ha
    | inr k => exact hb
  have hdiv (j k : WedgeCoords g) :
      ‖P j*Q (reversePowers g k)-P k*Q (reversePowers g j)‖≤1 := by
    rw [sub_eq_add_neg]
    refine (hna _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact mul_le_one₀ (hbd x y hx hy j) (norm_nonneg _) (hbd u v hu.le hv _)
    · rw [norm_neg,norm_mul]
      exact mul_le_one₀ (hbd x y hx hy k) (norm_nonneg _) (hbd u v hu.le hv _)
  refine ⟨hdiv,?_⟩
  let j : WedgeCoords g := Sum.inl ⟨0,by omega⟩
  let k : WedgeCoords g := Sum.inl ⟨g+1,by omega⟩
  have hlast : (Fin.rev (⟨g+1,by omega⟩ : Fin (g+2))).val=0 := by simp [Fin.val_rev]
  have hfirst : (Fin.rev (⟨0,by omega⟩ : Fin (g+2))).val=g+1 := by simp [Fin.val_rev]
  refine ⟨j,k,?_⟩
  have hp : ‖x^(g+1)*u^(g+1)‖<1 := by
    rw [norm_mul,norm_pow,norm_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hx)).trans_lt
      (pow_lt_one₀ (norm_nonneg _) hu (by omega))
  change ‖P j*Q (reversePowers g k)-P k*Q (reversePowers g j)‖=1
  simp only [P,Q,j,k,reversePowers,powOrdinate,Sum.map_inl,Sum.elim_inl,hlast,hfirst,
    pow_zero,one_mul]
  rw [sub_eq_add_neg,add_comm]
  simpa only [norm_one] using
    DotFaltIncidence.norm_add_eq_right_of_nonarch_lt hna (-(x^(g+1)*u^(g+1))) 1
      (by rwa [norm_neg,norm_one])
end DotFaltActualTensorJet
end

-- FaltArchWedgeOverExtension
section
namespace DotFaltActualTensorJet
variable {K : Type*} [NormedField K]
theorem bounded_arch_wedge_of_power_ordinate
    (g : ℕ) (a b x y : K) (R D : ℝ) (hR : 1≤R)
    (ha : ‖a‖≤R) (hb : ‖b‖≤R) (hx : ‖x‖≤R)
    (hD : IsNormedWedgeMax (powOrdinate g a b) (powOrdinate g x y) D) :
    max ‖x-a‖ ‖y-b‖≤D ∧
      D≤2*R^(g+1)*((g+1:ℕ)*R^(g+1))*max ‖x-a‖ ‖y-b‖ := by
  let i : WedgeCoords g := Sum.inl ⟨0,by omega⟩
  let j : WedgeCoords g := Sum.inl ⟨1,by omega⟩
  let t : WedgeCoords g := Sum.inr 0
  have hxD : ‖x-a‖≤D := by simpa [i,j,powOrdinate] using hD.1 i j
  have hyD : ‖y-b‖≤D := by simpa [i,t,powOrdinate] using hD.1 i t
  refine ⟨max_le hxD hyD,?_⟩
  let M := R^(g+1)
  let C := ((g+1:ℕ):ℝ)*M
  let δ := max ‖x-a‖ ‖y-b‖
  have hM : 1≤M := one_le_pow₀ hR
  have hC : 1≤C := by dsimp [C]; exact one_le_mul_of_one_le_of_one_le (by simp) hM
  have hP : ∀ i,‖powOrdinate g a b i‖≤M := by
    intro i
    rcases i with i|i
    · change ‖a^i.val‖≤M
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) ha _).trans
        (pow_le_pow_right₀ hR (by have := i.isLt; omega))
    · exact hb.trans (by simpa only [pow_one] using pow_le_pow_right₀ hR (by omega : 1≤g+1))
  have hP' : ∀ i,‖powOrdinate g x y i-powOrdinate g a b i‖≤C*δ := by
    intro i
    rcases i with i|i
    · have hi : i.val≤g+1 := by have := i.isLt; omega
      refine (DotFaltIncidence.bounded_normed_pow_difference a x R hR ha hx i.val).trans ?_
      apply mul_le_mul _ (le_max_left _ _) (norm_nonneg _) (zero_le_one.trans hC)
      exact mul_le_mul (by exact_mod_cast hi)
        (pow_le_pow_right₀ hR hi) (pow_nonneg (zero_le_one.trans hR) _) (by positivity)
    · exact (le_max_right ‖x-a‖ ‖y-b‖).trans
        (le_mul_of_one_le_left ((norm_nonneg _).trans (le_max_right _ _)) hC)
  obtain ⟨s,t,hst⟩ := hD.2
  rw [←hst]
  have h := DotFaltIncidence.normed_wedge_le_of_difference
    (powOrdinate g a b) (powOrdinate g x y) M (C*δ) hP hP' s t
  exact h.trans_eq (by simp only [C,M,δ]; ring)
end DotFaltActualTensorJet
end

-- FaltArchAffineGaussWedge
section
open Polynomial
namespace DotFaltActualTensorJet
variable {K : Type*} [NormedField K]
theorem arch_affine_gauss_comparable_to_wedge
    (g : ℕ) (a b x y : K) (R D : ℝ) (hR : 1≤R)
    (ha : ‖a‖≤R) (hb : ‖b‖≤R) (hx : ‖x‖≤R)
    (hD : IsNormedWedgeMax (powOrdinate g a b) (powOrdinate g x y) D) :
    let P := (C (-(x-a))*X+C (y-b-(x-a)*x^g)).gaussNorm (normRingSeminorm K) 1
    P≤(1+R^g)*D ∧
      D≤(2*R^(g+1)*((g+1:ℕ)*R^(g+1))*(1+R^g))*P := by
  intro P
  have hP : P=max ‖y-b-(x-a)*x^g‖ ‖x-a‖ := by
    dsimp only [P]
    rw [DotFaltReciprocity.gauss_linear_eq_max_norm,norm_neg,max_comm]
  obtain ⟨h₁,h₂⟩ := DotFaltIncidence.normed_scalar_shear_compare
    (y-b) (x-a) (x^g) (R^g) (by positivity)
    (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hx _)
  obtain ⟨hd₁,hd₂⟩ := bounded_arch_wedge_of_power_ordinate g a b x y R D hR ha hb hx hD
  constructor
  · rw [hP]
    refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rwa [max_comm]
  · rw [hP]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (show
      0≤2*R^(g+1)*((g+1:ℕ)*R^(g+1)) by positivity)
    rw [max_comm ‖y-b‖ ‖x-a‖] at h₃
    nlinarith only [hd₂,h₃]
end DotFaltActualTensorJet
end

-- FaltMixedArchWedgeBox
section
namespace DotFaltActualTensorJet
variable {K : Type*} [NormedField K]
theorem mixed_arch_wedge_box
    (g : ℕ) (x y u v : K) (A B D : ℝ)
    (hu : ‖x*u‖≤1/2)
    (hA : ∀ i,‖powOrdinate g x y i‖≤A) (hB : ∀ i,‖powOrdinate g u v i‖≤B)
    (hD : IsNormedWedgeMax (powOrdinate g x y)
      (powOrdinate g u v ∘ reversePowers g) D) :
    1/2≤D ∧ D≤2*A*B := by
  let P := powOrdinate g x y
  let Q := powOrdinate g u v
  let j : WedgeCoords g := Sum.inl ⟨0,by omega⟩
  let k : WedgeCoords g := Sum.inl ⟨g+1,by omega⟩
  have hlast : (Fin.rev (⟨g+1,by omega⟩ : Fin (g+2))).val=0 := by simp [Fin.val_rev]
  have hfirst : (Fin.rev (⟨0,by omega⟩ : Fin (g+2))).val=g+1 := by simp [Fin.val_rev]
  have hminor := hD.1 j k
  change ‖P j*Q (reversePowers g k)-P k*Q (reversePowers g j)‖≤D at hminor
  simp only [P,Q,j,k,reversePowers,powOrdinate,Sum.map_inl,Sum.elim_inl,hlast,hfirst,
    pow_zero,one_mul,←mul_pow] at hminor
  have hp : ‖(x*u)^(g+1)‖≤1/2 := by
    rw [norm_pow]
    have hxp : ‖x*u‖^(g+1)≤‖x*u‖ := by
      have hh := pow_le_pow_of_le_one (norm_nonneg (x*u)) (hu.trans (by norm_num)) (by omega : 1≤g+1)
      simpa only [pow_one] using hh
    exact hxp.trans hu
  have hl := norm_add_le ((1:K) - (x*u)^(g+1)) ((x*u)^(g+1))
  rw [sub_add_cancel,norm_one] at hl
  refine ⟨by linarith only [hminor,hp,hl],?_⟩
  obtain ⟨s,t,he⟩ := hD.2
  rw [←he]
  change ‖P s*Q (reversePowers g t)-P t*Q (reversePowers g s)‖≤_
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have hn : 0≤A := (norm_nonneg _).trans (hA s)
  have hs := mul_le_mul (hA s) (hB (reversePowers g t)) (norm_nonneg _) hn
  have ht := mul_le_mul (hA t) (hB (reversePowers g s)) (norm_nonneg _) hn
  exact (add_le_add hs ht).trans_eq (by ring)
end DotFaltActualTensorJet
end

-- FaltProjectiveTupleReciprocalScale
section
namespace DotFaltActualTensorJet
variable {K : Type*} [NormedField K]
theorem projective_tuple_reciprocal_scale (g : ℕ) (x y u v : K)
    (hxu : x*u=1) (hyv : v=u^(g+1)*y) (i : WedgeCoords g) :
    powOrdinate g u v (reversePowers g i)=u^(g+1)*powOrdinate g x y i := by
  cases i with
  | inr j => exact hyv
  | inl j =>
    change u^(Fin.rev j).val=u^(g+1)*x^j.val
    rw [Fin.val_rev]
    have hj := j.isLt
    have hsum : g+1=(g+2-(j.val+1))+j.val := by omega
    have hu : u*x=1 := (mul_comm _ _).trans hxu
    have hp : u^j.val*x^j.val=1 := by rw [←mul_pow,hu,one_pow]
    conv_rhs => rw [hsum,pow_add,mul_assoc,hp,mul_one]
theorem normed_wedge_max_scale
    {ι : Type*} (P Q : ι → K) (D : ℝ) (a b : K)
    (h : IsNormedWedgeMax P Q D) :
    IsNormedWedgeMax (fun i => a*P i) (fun i => b*Q i) (‖a‖*‖b‖*D) := by
  have hscale (i j : ι) :
      ‖a*P i*(b*Q j)-a*P j*(b*Q i)‖=(‖a‖*‖b‖)*‖P i*Q j-P j*Q i‖ := by
    rw [show a*P i*(b*Q j)-a*P j*(b*Q i)=(a*b)*(P i*Q j-P j*Q i) by ring,norm_mul,norm_mul]
  refine ⟨fun i j => ?_,?_⟩
  · rw [hscale]
    exact mul_le_mul_of_nonneg_left (h.1 i j) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · obtain ⟨i,j,hij⟩ := h.2
    exact ⟨i,j,by rw [hscale,hij]⟩
end DotFaltActualTensorJet
end

-- FaltGoodPointFactorRatio
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity DotFaltActualTensorJet
variable {K : Type*} [NormedField K]
theorem good_affine_factor_ratio_affine
    (hna : ∀ a b : K, ‖a+b‖≤max ‖a‖ ‖b‖)
    (g : ℕ) (a b x y : K) (ha : ‖a‖≤1) (hb : ‖b‖≤1)
    (hx : ‖x‖≤1) (hy : ‖y‖≤1) :
    IsNormedWedgeMax (powOrdinate g a b) (powOrdinate g x y)
      ((affineTestFactor g a b x y).gaussNorm (normRingSeminorm K) 1 /
       (referenceFactor g x y).gaussNorm (normRingSeminorm K) 1) := by
  rw [referenceFactor,affine_reference_factor_gauss hna g x y hx hy,div_one]
  exact nonarch_affine_pencil_factor_is_wedge hna g a b x y ha hb hx hy
theorem good_reciprocal_factor_ratio_affine
    (hna : ∀ a b : K, ‖a+b‖≤max ‖a‖ ‖b‖)
    (g : ℕ) (c a b x y : K) (ha : ‖a‖<1) (hb : ‖b‖≤1)
    (hx : ‖x‖≤1) (hy : ‖y‖≤1) (hc : ‖c‖=1)
    (hcurve : y^2=x^(2*g+1)+c) :
    IsNormedWedgeMax (powOrdinate g x y) (powOrdinate g a b ∘ reversePowers g)
      ((reciprocalTestFactor g a b x y).gaussNorm (normRingSeminorm K) 1 /
       (referenceFactor g x y).gaussNorm (normRingSeminorm K) 1) := by
  obtain ⟨hl,hu⟩ := reciprocal_pencil_mixed_nonarch_extension hna g c a b x y ha hb hx hc.le hcurve
  rw [hc] at hl
  rw [referenceFactor,affine_reference_factor_gauss hna g x y hx hy,div_one,
    reciprocalTestFactor,gauss_linear_eq_max_norm,norm_neg,max_comm,le_antisymm hu hl]
  exact nonarch_mixed_normalized_wedge_one hna g x y a b hx hy ha hb
end DotFaltIncidence
end
