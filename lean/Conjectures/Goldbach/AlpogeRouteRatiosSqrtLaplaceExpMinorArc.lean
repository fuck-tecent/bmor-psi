import Mathlib
import Conjectures.Goldbach.GrhGoldbachExceptionDensity

open GoldbachDensity GoldbachDensityCircle AddCircle
open scoped BigOperators

private theorem profile_bound {X Y : ℝ} {q Q : ℕ} {b A : ℝ}
    (hY : 0 < Y) (hYX : Y ≤ X) (hq : 0 < q) (hQ : 0 < Q)
    (hA : 1 ≤ A) (hφ : (q:ℝ)/q.totient ≤ A*Real.sqrt q)
    (hmin : Q < q ∨ (Q:ℝ)/X < |b|) :
    ‖majorProfile Y q b‖ ≤ A*(X/Real.sqrt Q) := by
  let z : ℂ := ((Y⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(b:ℂ)*Complex.I
  have hz₁ : Y⁻¹ ≤ ‖z‖ := by
    simpa [z, Complex.mul_re,Complex.mul_im] using Complex.re_le_norm z
  have hz₂ : |b| ≤ ‖z‖ := by
    have h := Complex.abs_im_le_norm z
    have hzi : z.im = -(2*Real.pi*b) := by simp [z,Complex.mul_re,Complex.mul_im]
    rw [hzi,abs_neg,abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)] at h
    exact (le_mul_of_one_le_left (abs_nonneg b) (by linarith [Real.pi_gt_three])).trans h
  have hz : 0 < ‖z‖ := (inv_pos.mpr hY).trans_le hz₁
  have hX := lt_of_lt_of_le hY hYX
  have hT : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hT1 : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hQr : (0:ℝ) < Q := by exact_mod_cast hQ
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hs := Real.sqrt_pos.mpr hQr
  have ht := Real.sqrt_pos.mpr hqr
  change ‖((ArithmeticFunction.moebius q:ℤ):ℂ)/(q.totient:ℂ)/z‖ ≤ _
  rw [norm_div,norm_div,Complex.norm_natCast]
  calc
    _ ≤ (1/(q.totient:ℝ))/‖z‖ := by gcongr; exact norm_moebius_le q
    _ ≤ _ := by
      rcases hmin with hl|hb
      · have hsu : Real.sqrt Q ≤ Real.sqrt q := Real.sqrt_le_sqrt (by exact_mod_cast hl.le)
        have hsq := Real.sq_sqrt hqr.le
        have hφ' : Real.sqrt q / q.totient ≤ A := by
          apply (div_le_iff₀ hT).mpr
          have hh := (div_le_iff₀ hT).mp hφ
          nlinarith only [hh,hsq,ht]
        calc
          _ ≤ (1/(q.totient:ℝ))/Y⁻¹ := div_le_div_of_nonneg_left (by positivity) (inv_pos.mpr hY) hz₁
          _ = (Y/Real.sqrt q)*(Real.sqrt q/q.totient) := by field_simp
          _ ≤ (X/Real.sqrt Q)*A := mul_le_mul (div_le_div₀ hX.le hYX hs hsu) hφ' (by positivity) (by positivity)
          _ = _ := mul_comm _ _
      · have hSQ : Real.sqrt Q ≤ Q := Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hQ))
        have hden : (Q:ℝ)/X ≤ ‖z‖ := hb.le.trans hz₂
        calc
          _ ≤ 1/‖z‖ := by gcongr; exact div_le_one_of_le₀ hT1 hT.le
          _ ≤ 1/((Q:ℝ)/X) := one_div_le_one_div_of_le (by positivity) hden
          _ = X/Q := by field_simp
          _ ≤ X/Real.sqrt Q := div_le_div_of_nonneg_left hX.le hs hSQ
          _ ≤ _ := le_mul_of_one_le_left (by positivity) hA

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceExpMinorArc : (by
  classical
  exact
    let Λ := ArithmeticFunction.vonMangoldt
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let w := fun (X : ℝ) (n : ℕ) =>
      (Real.sqrt ((n : ℝ)/X)*Λ n*Real.exp (-(n : ℝ)/X) : ℂ)
    let D := fun (Y t : ℝ) =>
      ∑' n : ℕ, (Λ n : ℂ)*(Real.exp (-(n : ℝ)/Y) : ℂ)*e (t*(n : ℝ))
    let minor := fun (X : ℝ) (Q : ℕ) (t : ℝ) =>
      ∀ (q : ℕ) (a : ℤ), 0 < q → q ≤ Q → a.natAbs.Coprime q →
        (Q : ℝ)/X < |t-(a : ℝ)/(q : ℝ)|
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2) →
    ∃ C : ℝ, 0 < C ∧ ∀ (X Y : ℝ) (Q : ℕ) (t : ℝ),
      1 ≤ X → 0 < Y → Y ≤ X → 0 < Q → minor X Q t →
      ‖D Y t‖ ≤ C*(X^(7/8 : ℝ)+X/Real.sqrt (Q : ℝ))) := by
  classical
  intro Λ e w D minor hgrh
  let : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨L,hL,HE⟩ := rational_arc_error hgrh (η:=1/8) (by norm_num)
  obtain ⟨A,hA,HA⟩ := totient_ratio_bound (ε:=1/2) (by norm_num)
  let B := ∑' n : ℕ, ‖mangoldtWeight 256 n‖
  have hB : 0 ≤ B := tsum_nonneg (fun _ => norm_nonneg _)
  let C := B + L + (A+1)
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro X Y Q t hX hY hYX hQ hm
  have hpos : 0 < X := zero_lt_one.trans_le hX
  have hQpos : (0:ℝ) < Q := by exact_mod_cast hQ
  have hfrac : 0 ≤ X/Real.sqrt Q := by positivity
  have hpow : 1 ≤ X^(7/8:ℝ) := Real.one_le_rpow hX (by norm_num)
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
    have hφ : (i.1:ℝ)/i.1.totient ≤ (A+1)*Real.sqrt i.1 := by
      have hh := HA i.1 hq
      rw [←Real.sqrt_eq_rpow] at hh
      linarith [Real.sqrt_nonneg (i.1:ℝ)]
    have hp := profile_bound hY hYX hq hQ (by linarith : 1 ≤ A+1) hφ hmin
    rw [hc]
    have hnorm := norm_le_insert' (positiveFrequencySeries (mangoldtWeight Y) ((b+arcCenter i:ℝ):AddCircle (1:ℝ))) (majorProfile Y i.1 b)
    have hpowYX := Real.rpow_le_rpow hY.le hYX (by norm_num : (0:ℝ) ≤ 7/8)
    rw [show (3/4+1/8:ℝ) = 7/8 by norm_num] at herr
    calc
      _ ≤ _ := hnorm
      _ ≤ (A+1)*(X/Real.sqrt Q) + L*Y^(7/8:ℝ) := add_le_add hp herr
      _ ≤ (A+1)*(X/Real.sqrt Q) + L*X^(7/8:ℝ) := by gcongr
      _ ≤ C*(X^(7/8:ℝ)+X/Real.sqrt Q) := by
        dsimp only [C]
        nlinarith only [mul_nonneg hB (add_nonneg (by positivity : 0 ≤ X^(7/8:ℝ)) hfrac),
          mul_nonneg hL.le hfrac,mul_nonneg (by linarith : 0≤A+1) (by positivity : 0≤X^(7/8:ℝ))]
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
      _ ≤ C*(X^(7/8:ℝ)+X/Real.sqrt Q) := le_mul_of_one_le_right hC.le (by linarith)
