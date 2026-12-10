import Mathlib
import Conjectures.Goldbach.GrhGoldbachExceptionDensity

-- Adapted from goldbach-proofs 47edad56, lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtLaplaceExpMinorArc.lean
-- (Apache-2.0). Keep the rational approximant and bounded-scale estimates,
-- vary the totient exponent and allow Y up to twice the reference scale.
open GoldbachDensity GoldbachDensityCircle AddCircle
open scoped BigOperators

private theorem profile_bound {X Y : ℝ} {q Q : ℕ} {b A ε : ℝ} (he:0<ε) (he':ε<1/8)
    (hY : 0 < Y) (hYX : Y ≤ 2*X) (hq : 0 < q) (hQ : 0 < Q)
    (hA : 1 ≤ A) (hφ : (q:ℝ)/q.totient ≤ A*(q:ℝ)^ε)
    (hmin : Q < q ∨ (Q:ℝ)/X < |b|) :
    ‖majorProfile Y q b‖ ≤ (2*A)*(X/(Q:ℝ)^(1-ε)) := by
  let z : ℂ := ((Y⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(b:ℂ)*Complex.I
  have hz₁ : Y⁻¹ ≤ ‖z‖ := by
    simpa [z, Complex.mul_re,Complex.mul_im] using Complex.re_le_norm z
  have hz₂ : |b| ≤ ‖z‖ := by
    have h := Complex.abs_im_le_norm z
    have hzi : z.im = -(2*Real.pi*b) := by simp [z,Complex.mul_re,Complex.mul_im]
    rw [hzi,abs_neg,abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)] at h
    exact (le_mul_of_one_le_left (abs_nonneg b) (by linarith [Real.pi_gt_three])).trans h
  have hz : 0 < ‖z‖ := (inv_pos.mpr hY).trans_le hz₁
  have hX : 0<X := by linarith
  have hT : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hT1 : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hQr : (0:ℝ) < Q := by exact_mod_cast hQ
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hs := Real.rpow_pos_of_pos hQr (1-ε)
  have ht := Real.rpow_pos_of_pos hqr (1-ε)
  change ‖((ArithmeticFunction.moebius q:ℤ):ℂ)/(q.totient:ℂ)/z‖ ≤ _
  rw [norm_div,norm_div,Complex.norm_natCast]
  calc
    _ ≤ (1/(q.totient:ℝ))/‖z‖ := by gcongr; exact norm_moebius_le q
    _ ≤ _ := by
      rcases hmin with hl|hb
      · have hφ' : 1/(q.totient:ℝ)≤A/(q:ℝ)^(1-ε) := calc
          _ = ((q:ℝ)/q.totient)/(q:ℝ) := by field_simp
          _ ≤ (A*(q:ℝ)^ε)/(q:ℝ) := div_le_div_of_nonneg_right hφ hqr.le
          _ = _ := by rw [Real.rpow_sub hqr,Real.rpow_one];field_simp
        have hsu := Real.rpow_le_rpow hQr.le (show (Q:ℝ)≤q by exact_mod_cast hl.le) (show 0≤1-ε by linarith)
        calc
          _ ≤ (1/(q.totient:ℝ))/Y⁻¹ := div_le_div_of_nonneg_left (by positivity) (inv_pos.mpr hY) hz₁
          _ = Y*(1/(q.totient:ℝ)) := by simp [div_eq_mul_inv,mul_comm]
          _ ≤ (2*X)*(A/(Q:ℝ)^(1-ε)) := mul_le_mul hYX (hφ'.trans (div_le_div_of_nonneg_left (by linarith) hs hsu)) (by positivity) (by positivity)
          _ = _ := by ring
      · have hden : (Q:ℝ)/X ≤ ‖z‖ := hb.le.trans hz₂
        have hsQ : (Q:ℝ)^(1-ε)≤Q := by
          simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤Q by exact_mod_cast hQ) (show 1-ε≤1 by linarith)
        calc
          _ ≤ 1/‖z‖ := by gcongr;exact div_le_one_of_le₀ hT1 hT.le
          _ ≤ 1/((Q:ℝ)/X) := one_div_le_one_div_of_le (by positivity) hden
          _ = X/Q := by field_simp
          _ ≤ X/(Q:ℝ)^(1-ε) := div_le_div_of_nonneg_left hX.le hs hsQ
          _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith)

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceExpMinorSharp : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let Λ := ArithmeticFunction.vonMangoldt
    let D := fun (Y t : ℝ) =>
      ∑' n : ℕ, (Λ n : ℂ)*(Real.exp (-(n : ℝ)/Y) : ℂ)*e (t*(n : ℝ))
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2) →
    ∀ ε : ℝ, 0 < ε → ε < 1/8 →
      ∃ C : ℝ, 0 < C ∧ ∀ (X Y : ℝ) (Q : ℕ) (t : ℝ),
        1 ≤ X → 0 < Y → Y ≤ 2*X → 0 < Q →
        (∀ (q : ℕ) (a : ℤ), 0 < q → q ≤ Q → a.natAbs.Coprime q →
          (Q : ℝ)/X < |t-(a : ℝ)/(q : ℝ)|) →
        ‖D Y t‖ ≤ C*(X^(3/4+ε)+X/(Q : ℝ)^(1-ε))) := by
  classical
  intro e Λ D hgrh ε hε hε'
  let : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨L,hL,HE⟩ := rational_arc_error hgrh (η:=ε) hε
  obtain ⟨A,hA,HA⟩ := totient_ratio_bound (ε:=ε) hε
  let B := ∑' n : ℕ, ‖mangoldtWeight 256 n‖
  have hB : 0 ≤ B := tsum_nonneg (fun _ => norm_nonneg _)
  let C := B + 2*L + 2*(A+1)
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro X Y Q t hX hY hYX hQ hm
  have hpos : 0 < X := zero_lt_one.trans_le hX
  have hQpos : (0:ℝ) < Q := by exact_mod_cast hQ
  have hfrac : 0 ≤ X/(Q:ℝ)^(1-ε) := by positivity
  have hpow : 1 ≤ X^(3/4+ε:ℝ) := Real.one_le_rpow hX (by linarith)
  have hrepr : D Y t = positiveFrequencySeries (mangoldtWeight Y) (t:AddCircle (1:ℝ)) := by
    apply tsum_congr
    intro n
    rw [fourier_coe_apply]
    dsimp [mangoldtWeight,Λ,e]
    push_cast
    congr 2 <;> ring
  rw [hrepr]
  by_cases hy : 256 ≤ Y
  · let M := ⌊Real.sqrt Y⌋₊
    have hs := Real.sqrt_pos.mpr hY
    have hM : 0 < M := Nat.floor_pos.mpr (Real.one_le_sqrt.mpr (by linarith))
    obtain ⟨r,hr,hrM⟩ := Real.exists_rat_abs_sub_le_and_den_le t hM
    let f := Int.fract r
    let i : ℕ × ℕ := (f.den,f.num.natAbs)
    let b := t-(r:ℝ)
    have fd : f.den = r.den := Rat.den_intFract _
    have hn : 0 ≤ f.num := Rat.num_nonneg.mpr (Int.fract_nonneg r)
    have hcenter : arcCenter i = (f:ℝ) := by
      have h := congrArg (fun z : ℚ => (z:ℝ)) (Rat.num_div_den f)
      simpa [i,arcCenter, Int.natCast_natAbs,abs_of_nonneg hn] using h
    have hc : (t:AddCircle (1:ℝ)) = ((b+arcCenter i:ℝ):AddCircle (1:ℝ)) := by
      have hf : (f:ℝ) = (r:ℝ) - (⌊r⌋ : ℤ) := by
        change (((r - ⌊r⌋ : ℚ) : ℝ)) = _
        rw [Rat.cast_sub,Rat.cast_intCast]
      rw [hcenter,hf,show b+((r:ℝ)-(⌊r⌋:ℤ))=t-(⌊r⌋:ℤ) by dsimp [b];ring,AddCircle.coe_sub]
      have hz : (((⌊r⌋ : ℤ) : ℝ) : AddCircle (1:ℝ)) = 0 :=
        (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨⌊r⌋, by simp⟩
      rw [hz,sub_zero]
    have hiq : i.1 = r.den := fd
    have hq : 0 < i.1 := f.pos
    have hqR : (0:ℝ) < i.1 := by exact_mod_cast hq
    have hqs : (i.1:ℝ) ≤ Real.sqrt Y := by rw [hiq]; exact (Nat.cast_le.mpr hrM).trans (Nat.floor_le hs.le)
    have hβ : |b| ≤ (2/Real.sqrt Y)/i.1 := by
      rw [hiq]
      apply hr.trans
      have hh : Real.sqrt Y < (M:ℝ)+1 := Nat.lt_floor_add_one _
      rw [← div_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply (div_le_div_iff₀ (by positivity) hs).2
      linarith
    have herr := HE Y i b hy hq f.reduced hqs hβ
    have hmin : Q < i.1 ∨ (Q:ℝ)/X < |b| := by
      by_cases hh : i.1 ≤ Q
      · right
        have h := hm r.den r.num r.pos (hiq ▸ hh) r.reduced
        have heq := congrArg (fun z : ℚ => (z:ℝ)) (Rat.num_div_den r)
        push_cast at heq
        simpa [b,← heq] using h
      · exact Or.inl (by omega)
    have hφ : (i.1:ℝ)/i.1.totient ≤ (A+1)*(i.1:ℝ)^ε := (HA i.1 hq).trans (by gcongr;linarith)
    have hp := profile_bound hε hε' hY hYX hq hQ (by linarith : 1≤A+1) hφ hmin
    rw [hc]
    have hnorm := norm_le_insert' (positiveFrequencySeries (mangoldtWeight Y) ((b+arcCenter i:ℝ):AddCircle (1:ℝ))) (majorProfile Y i.1 b)
    have hpowYX : Y^(3/4+ε:ℝ) ≤ 2*X^(3/4+ε:ℝ) := by
      apply (Real.rpow_le_rpow hY.le hYX (by linarith : 0≤3/4+ε)).trans
      rw [Real.mul_rpow (by norm_num) hpos.le]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by linarith : 3/4+ε≤1)
    calc
      _ ≤ _ := hnorm
      _ ≤ (2*(A+1))*(X/(Q:ℝ)^(1-ε))+L*Y^(3/4+ε:ℝ) := add_le_add hp herr
      _ ≤ (2*(A+1))*(X/(Q:ℝ)^(1-ε))+L*(2*X^(3/4+ε:ℝ)) := by gcongr
      _ ≤ C*(X^(3/4+ε:ℝ)+X/(Q:ℝ)^(1-ε)) := by
        dsimp only [C]
        nlinarith only [mul_nonneg hB (add_nonneg (by positivity : 0≤ X^(3/4+ε:ℝ)) hfrac),
          mul_nonneg hL.le hfrac,mul_nonneg (by linarith : 0≤A+1) (by positivity : 0≤X^(3/4+ε:ℝ))]
  · have hd (n : ℕ) : ‖mangoldtWeight Y n * fourier (n:ℤ) (t:AddCircle (1:ℝ))‖ ≤ ‖mangoldtWeight 256 n‖ := by
      rw [norm_mul];simp only [fourier_apply, Circle.norm_coe, mul_one]
      rw [damped_norm,damped_norm]
      apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
      apply Real.exp_le_exp.mpr
      rw [neg_div,neg_div,neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hY (le_of_not_ge hy)
    have hsum := mangoldtWeight_summable (by norm_num : (1:ℝ)≤256)
    have hb : ‖positiveFrequencySeries (mangoldtWeight Y) (t:AddCircle (1:ℝ))‖ ≤ B :=
      tsum_of_norm_bounded hsum.hasSum hd
    calc
      _ ≤ B := hb
      _ ≤ C := by dsimp [C];linarith
      _ ≤ C*(X^(3/4+ε:ℝ)+X/(Q:ℝ)^(1-ε)) := le_mul_of_one_le_right hC.le (by linarith)
