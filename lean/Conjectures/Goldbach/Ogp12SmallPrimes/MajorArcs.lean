import Conjectures.Goldbach.Ogp12SmallPrimes.Polar
import Conjectures.Goldbach.Ogp12SmallPrimes.DiskFamily

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform

open NumberField Complex Filter Topology Finset Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open CMGold MaynardIdealAnalytic
open scoped Classical nonZeroDivisors
noncomputable section

private lemma form_budget {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : IsReduced a b A)
    {L : ℝ} {k : ℕ} (hl : 100 ≤ L) (hd : ((a * b : ℕ) : ℝ) ≤ L ^ k) :
    ((a * b : ℕ) : ℝ) ≤ L ^ (3 * k + 1) ∧ ((A 0 0).natAbs : ℝ) ≤ L ^ (3 * k + 1) ∧
    ((formLatIndex a b A * (2 * (a * b)) : ℕ) : ℝ) ≤ L ^ (3 * k + 1) ∧
    2 * Real.pi * (1 / (A 0 0 : ℝ) + (1 + |(A 0 1 : ℝ)| / (A 0 0 : ℝ)) / Real.sqrt (a * b : ℕ)) *
      Real.sqrt ((A 0 0).natAbs : ℝ) ≤ L ^ (3 * k + 1) := by
  let D : ℝ := (a * b : ℕ)
  have hD : 1 ≤ D := Nat.one_le_cast.mpr (Nat.mul_pos ha hb)
  have hlo : 1 ≤ (A 0 0 : ℝ) := by exact_mod_cast (show 1 ≤ A 0 0 from hA.pos)
  have hn : 1 ≤ ((A 0 0).natAbs : ℝ) := Nat.one_le_cast.mpr (Int.natAbs_pos.mpr hA.pos.ne')
  obtain ⟨hp, hq, _⟩ := isReduced_bounds (by exact_mod_cast ha) (by exact_mod_cast hb) hA
  have hp' : ((A 0 0).natAbs : ℝ) ≤ 2 * D := by
    have ht : (A 0 0).natAbs ≤ 2 * (a * b) := by
      have hu := hA.pos
      rw [← Nat.cast_mul] at hp
      omega
    unfold D; exact_mod_cast ht
  have hq' : |(A 0 1 : ℝ)| ≤ D := by
    unfold D; exact_mod_cast hq
  have hbound : 100 * D ^ 3 ≤ L ^ (3 * k + 1) := by
    rw [pow_succ' L, mul_comm 3 k, pow_mul]
    exact mul_le_mul hl (pow_le_pow_left₀ (by positivity) hd _) (by positivity) (by linarith)
  have hlip : 1 / (A 0 0 : ℝ) + (1 + |(A 0 1 : ℝ)| / (A 0 0 : ℝ)) / Real.sqrt D ≤ 3 * D := by
    have h1 := div_le_self (zero_le_one : (0 : ℝ) ≤ 1) hlo
    have h2 := (div_le_self (abs_nonneg (A 0 1 : ℝ)) hlo).trans hq'
    have h3 : 1 ≤ Real.sqrt D := by simpa using Real.sqrt_le_sqrt hD
    have h4 := div_le_self (by positivity : 0 ≤ 1 + |(A 0 1 : ℝ)| / (A 0 0 : ℝ)) h3
    linarith
  have hroot : Real.sqrt ((A 0 0).natAbs : ℝ) ≤ 2 * D :=
    ((Real.sqrt_le_left (Nat.cast_nonneg _)).mpr (le_self_pow₀ hn (by decide))).trans hp'
  have hd3 := le_self_pow₀ hD (by decide : (3 : ℕ) ≠ 0)
  have hpi := Real.pi_pos
  refine ⟨le_trans (by linarith) hbound, le_trans (by linarith) hbound, le_trans ?_ hbound,
    le_trans ?_ hbound⟩
  · simp only [formLatIndex, Nat.cast_mul, Nat.cast_ofNat]
    change 2 * ((a : ℝ) * b) * _ * (2 * ((a : ℝ) * b)) ≤ _
    rw [← Nat.cast_mul]
    calc
      _ ≤ 2 * D * (2 * D) * (2 * D) := by gcongr
      _ ≤ _ := by nlinarith only [show 0 ≤ D ^ 3 by positivity]
  · calc
      _ ≤ 2 * 4 * (3 * D) * (2 * D) := by gcongr; exact Real.pi_lt_four.le
      _ ≤ _ := by nlinarith only [pow_le_pow_right₀ hD (by decide : 2 ≤ 3), sq_nonneg D]

private def formWave (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

private lemma formWave_add (x y : ℝ) : formWave (x + y) = formWave x * formWave y := by
  rw [formWave, formWave, formWave, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma formWave_unit (x : ℝ) : ‖formWave x‖ = 1 := by
  have heq : 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [formWave, heq, Complex.norm_exp_ofReal_mul_I]

private lemma formWave_int (n : ℤ) : formWave (n : ℝ) = 1 := by
  rw [formWave, Complex.ofReal_intCast, mul_comm, Complex.exp_int_mul_two_pi_mul_I]

private lemma formWave_lip (x y : ℝ) : ‖formWave x - formWave y‖ ≤ 2 * Real.pi * |x - y| := by
  have h : formWave x - formWave y = formWave y * (formWave (x - y) - 1) := by
    rw [mul_sub, ← formWave_add, mul_one, add_sub_cancel]
  rw [h, norm_mul, formWave_unit, one_mul]
  have he : formWave (x - y) = Complex.exp (Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ)) := by
    unfold formWave; push_cast; congr 1; ring
  rw [he]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]

private lemma linear_polarTest (x y : ℝ) :
    PolarTest (fun z : ℂ => formWave (z.re * x + z.im * y)) (2 * Real.pi * (|x| + |y|)) := by
  refine ⟨fun z => (formWave_unit _).le, fun z w => (formWave_lip _ _).trans ?_⟩
  rw [mul_assoc (2 * Real.pi), add_sub_add_comm, ← sub_mul, ← sub_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, ← Complex.sub_re, ← Complex.sub_im, add_mul, mul_comm |x|, mul_comm |y|]
  gcongr
  · exact Complex.abs_re_le_norm _
  · exact Complex.abs_im_le_norm _

set_option maxHeartbeats 1000000 in
private theorem varying_band (hs : AngularSaving) (k E J : ℕ) :
    ∃ B : ℕ, ∀ᶠ Y : ℝ in atTop, ∀ a b : ℕ, 0 < a → 0 < b → B ≤ a * b →
    ((a * b : ℕ) : ℝ) ≤ Real.log Y ^ k →
    ∀ A : Matrix (Fin 2) (Fin 2) ℤ, IsReduced a b A → IsPrimitiveForm A →
    ∀ oddOnly : Bool, ∀ lower upper : ℕ, (upper : ℝ) ≤ Y →
    ∀ u : ℕ, 0 < u → (u : ℝ) ≤ Real.log Y ^ E →
    ∀ r s : ℤ, ∀ x y : ℝ, |x| ≤ Real.log Y ^ E / Real.sqrt Y → |y| ≤ Real.log Y ^ E / Real.sqrt Y →
    ‖∑' z : ℤ × ℤ, mobiusBandForm a b A oddOnly lower upper z *
      Complex.exp (2 * Real.pi * Complex.I * ((z.1 : ℝ) * (r / (u : ℝ) + x) + (z.2 : ℝ) * (s / (u : ℝ) + y)))‖ ≤
      Y / Real.log Y ^ J := by
  obtain ⟨B, hall⟩ := annulus_angular hs (3 * k + 1 + E) J
  refine ⟨B, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), log_large 100, hall] with Y hY1 hl hall
  intro a b ha hb hbB hbX A hA hprim
  have : NeZero (a * b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  let J_A : Ideal (𝓞 (ImagQuad (a * b))) := formIdeal ha hb A
  have hJ_A0 : J_A ≠ 0 := formIdeal_ne_zero ha hb hA hprim
  have hJ_Anorm : J_A.absNorm = (A 0 0).natAbs := formIdeal_absNorm ha hb hA hprim
  have hp_pos : 0 < (A 0 0).natAbs := Int.natAbs_pos.mpr hA.pos.ne'
  obtain ⟨ε, hε, hω⟩ := imagQuadPlace_emb_omega (a * b)
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεabs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  let m_A : ℕ := formLatIndex a b A
  have hm_A_pos : 0 < m_A := formLatIndex_pos ha hb hA
  let C_mod : ℝ := (m_A * (2 * (a * b)) : ℕ)
  let C_lip : ℝ := 2 * Real.pi * (1 / (A 0 0 : ℝ) + (1 + |(A 0 1 : ℝ)| / (A 0 0 : ℝ)) / Real.sqrt (a * b : ℕ)) *
      Real.sqrt ((J_A.absNorm : ℝ))
  obtain ⟨hD, hJ, hCmod_le, hClip_le⟩ := form_budget ha hb hA hl hbX
  have hl1 : 1 ≤ Real.log Y := by linarith
  have hgrow := pow_le_pow_right₀ hl1 (Nat.le_add_right (3 * k + 1) E)
  have hann := hall (a * b) hbB (hD.trans hgrow) J_A hJ_A0 (by rw [hJ_Anorm]; exact hJ.trans hgrow)
  have hClip_le : C_lip ≤ Real.log Y ^ (3 * k + 1) := by unfold C_lip; rw [hJ_Anorm]; exact hClip_le
  intro oddOnly lower upper hupY u hu huY r s x y hx hy
  have hY0 : 0 < Y := zero_lt_one.trans hY1
  have hl0 : 0 < Real.log Y := Real.log_pos hY1
  have hsqrtY : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY0

  let fDisc : ℤ × ℤ → ℂ := fun z =>
    let n := (quadForm A (vec2 z)).toNat
    (if (oddOnly = true → Odd n ∧ n.Coprime (a * b)) then (1 : ℂ) else 0) *
      formWave ((z.1 : ℝ) * (r / (u : ℝ)) + (z.2 : ℝ) * (s / (u : ℝ)))

  let g : 𝓞 (ImagQuad (a * b)) → ℂ := fun w =>
    if h : ∃ z : ℤ × ℤ, formEmbed ha hb A z = w then fDisc (Classical.choose h) else 0
  have hg_embed (z : ℤ × ℤ) : g (formEmbed ha hb A z) = fDisc z := by
    have hex : ∃ z' : ℤ × ℤ, formEmbed ha hb A z' = formEmbed ha hb A z := ⟨z, rfl⟩
    simp only [g, dite_eq_left hex]
    rw [formEmbed_injective ha hb hA (Classical.choose_spec hex)]

  let U : ℕ := m_A * (2 * (a * b) * u)
  have hU_pos : 0 < U := by unfold U; positivity
  have hg_per : PeriodicIdealWeight (a * b) U g := by
    refine ⟨fun w => ?_, fun w₁ w₂ hcong => ?_⟩
    · dsimp only [g]
      split_ifs
      · dsimp only [fDisc]
        rw [norm_mul, formWave_unit, mul_one]
        split_ifs <;> simp
      · simp
    · have hsub : w₁ - w₂ ∈ Ideal.span {(U : 𝓞 (ImagQuad (a * b)))} := Ideal.Quotient.eq.mp hcong
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hsub
      obtain ⟨v, hv⟩ := formLatIndex_mul_mem_range ha hb hA t
      have hdiff : w₁ - w₂ = formEmbed ha hb A
          (((2 * (a * b) * u : ℕ) : ℤ) * v.1, ((2 * (a * b) * u : ℕ) : ℤ) * v.2) := by
        rw [ht, formEmbed_smul, hv]
        unfold U m_A
        rw [Nat.cast_mul, Int.cast_natCast]
        ring
      have hshift_eq (z : ℤ × ℤ) :
          fDisc (z.1 + ((2 * (a * b) * u : ℕ) : ℤ) * v.1, z.2 + ((2 * (a * b) * u : ℕ) : ℤ) * v.2) =
            fDisc z := by
        let M : ℤ := (2 * (a * b) * u : ℕ)
        let z' : ℤ × ℤ := (z.1 + M * v.1, z.2 + M * v.2)
        have hq_mod : Int.ModEq (2 * (a * b) : ℤ) (quadForm A (vec2 z')) (quadForm A (vec2 z)) := by
          rw [quadForm_expand A hA.sym, quadForm_expand A hA.sym]
          simp only [vec2, Matrix.cons_val_zero, Matrix.cons_val_one, z']
          rw [Int.modEq_iff_dvd]
          have hM_dvd : (2 * (a * b) : ℤ) ∣ M := by
            refine ⟨(u : ℤ), ?_⟩
            dsimp only [M]; push_cast; ring
          obtain ⟨kM, hkM⟩ := hM_dvd
          rw [hkM]
          refine ⟨-(kM * (A 0 0 * (2 * z.1 * v.1 + 2 * (a * b) * kM * v.1 ^ 2) +
            2 * A 0 1 * (z.1 * v.2 + z.2 * v.1 + 2 * (a * b) * kM * v.1 * v.2) +
            A 1 1 * (2 * z.2 * v.2 + 2 * (a * b) * kM * v.2 ^ 2))), ?_⟩
          ring
        have hnat_mod : Nat.ModEq (2 * (a * b)) (quadForm A (vec2 z')).toNat (quadForm A (vec2 z)).toNat := by
          rw [← Int.natCast_modEq_iff]
          have h1 : ((quadForm A (vec2 z')).toNat : ℤ) = quadForm A (vec2 z') :=
            Int.toNat_of_nonneg (isReduced_nonneg hA _)
          have h2 : ((quadForm A (vec2 z)).toNat : ℤ) = quadForm A (vec2 z) :=
            Int.toNat_of_nonneg (isReduced_nonneg hA _)
          rw [h1, h2]
          simpa using hq_mod
        have hodd : Odd (quadForm A (vec2 z')).toNat ↔ Odd (quadForm A (vec2 z)).toNat := by
          have h2 : Nat.ModEq 2 (quadForm A (vec2 z')).toNat (quadForm A (vec2 z)).toNat :=
            hnat_mod.of_dvd (dvd_mul_right 2 (a * b))
          rw [Nat.odd_iff, Nat.odd_iff, h2]
        have hcop : (quadForm A (vec2 z')).toNat.Coprime (a * b) ↔
            (quadForm A (vec2 z)).toNat.Coprime (a * b) := by
          have hab' : Nat.ModEq (a * b) (quadForm A (vec2 z')).toNat (quadForm A (vec2 z)).toNat :=
            hnat_mod.of_dvd (dvd_mul_left (a * b) 2)
          rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one,
            Nat.gcd_comm _ (a * b), Nat.gcd_comm _ (a * b),
            Nat.gcd_rec (a * b), Nat.gcd_rec (a * b), hab']
        have hwave : formWave ((z'.1 : ℝ) * (r / (u : ℝ)) + (z'.2 : ℝ) * (s / (u : ℝ))) =
            formWave ((z.1 : ℝ) * (r / (u : ℝ)) + (z.2 : ℝ) * (s / (u : ℝ))) := by
          have hu' : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne'
          have harg : (z'.1 : ℝ) * (r / (u : ℝ)) + (z'.2 : ℝ) * (s / (u : ℝ)) =
              ((z.1 : ℝ) * (r / (u : ℝ)) + (z.2 : ℝ) * (s / (u : ℝ))) +
              (((2 * (a * b) : ℤ) * (v.1 * r + v.2 * s) : ℤ) : ℝ) := by
            dsimp only [z', M]
            push_cast
            field_simp
            ring
          rw [harg, formWave_add, formWave_int, mul_one]
        dsimp only [fDisc]
        change (if (oddOnly = true → Odd (quadForm A (vec2 z')).toNat ∧ (quadForm A (vec2 z')).toNat.Coprime (a * b)) then (1 : ℂ) else 0) *
            formWave ((z'.1 : ℝ) * (r / (u : ℝ)) + (z'.2 : ℝ) * (s / (u : ℝ))) = _
        rw [hwave]
        congr 1
        exact if_congr (by rw [hodd, hcop]) rfl rfl
      by_cases h2 : ∃ z : ℤ × ℤ, formEmbed ha hb A z = w₂
      · obtain ⟨z, rfl⟩ := h2
        have hw1 : w₁ = formEmbed ha hb A
            (z.1 + ((2 * (a * b) * u : ℕ) : ℤ) * v.1, z.2 + ((2 * (a * b) * u : ℕ) : ℤ) * v.2) := by
          rw [formEmbed_add ha hb A z (((2 * (a * b) * u : ℕ) : ℤ) * v.1, ((2 * (a * b) * u : ℕ) : ℤ) * v.2), ← hdiff]
          ring
        rw [hw1, hg_embed, hg_embed, hshift_eq z]
      · have h1 : ¬ ∃ z : ℤ × ℤ, formEmbed ha hb A z = w₁ := by
          rintro ⟨z, rfl⟩
          apply h2
          refine ⟨(z.1 - ((2 * (a * b) * u : ℕ) : ℤ) * v.1, z.2 - ((2 * (a * b) * u : ℕ) : ℤ) * v.2), ?_⟩
          have hsub' : formEmbed ha hb A
              (z.1 - ((2 * (a * b) * u : ℕ) : ℤ) * v.1, z.2 - ((2 * (a * b) * u : ℕ) : ℤ) * v.2) +
              formEmbed ha hb A (((2 * (a * b) * u : ℕ) : ℤ) * v.1, ((2 * (a * b) * u : ℕ) : ℤ) * v.2) =
              formEmbed ha hb A z := by
            rw [← formEmbed_add]; congr 1; ext <;> ring
          linear_combination hsub' + hdiff
        simp only [g, dite_eq_right h1, dite_eq_right h2]

  let x' : ℝ := x / (A 0 0 : ℝ)
  let y' : ℝ := ε * (y - (A 0 1 : ℝ) * x / (A 0 0 : ℝ)) / Real.sqrt (a * b : ℕ)
  let F : ℂ → ℂ := fun w => formWave (w.re * x' + w.im * y')
  have hF_eval (z : ℤ × ℤ) :
      F (emb (formEmbed ha hb A z) (imagQuadPlace (a * b))) =
        formWave ((z.1 : ℝ) * x + (z.2 : ℝ) * y) := by
    have hemb : emb (formEmbed ha hb A z) (imagQuadPlace (a * b)) =
        (((A 0 0 : ℝ) * (z.1 : ℝ) + (A 0 1 : ℝ) * (z.2 : ℝ) : ℝ) : ℂ) +
        Complex.I * ((ε * Real.sqrt (a * b : ℕ) * (z.2 : ℝ) : ℝ) : ℂ) := by
      simp only [formEmbed, emb_add, emb_mul, Pi.add_apply, Pi.mul_apply, hω]
      have hcast (n : ℤ) : emb (n : 𝓞 (ImagQuad (a * b))) (imagQuadPlace (a * b)) = (n : ℂ) := by simp [emb]
      simp only [hcast]
      push_cast; ring
    have hre : (emb (formEmbed ha hb A z) (imagQuadPlace (a * b))).re =
        (A 0 0 : ℝ) * (z.1 : ℝ) + (A 0 1 : ℝ) * (z.2 : ℝ) := by
      rw [hemb]; simp
    have him : (emb (formEmbed ha hb A z) (imagQuadPlace (a * b))).im =
        ε * Real.sqrt (a * b : ℕ) * (z.2 : ℝ) := by
      rw [hemb]; simp
    dsimp only [F]
    congr 1
    rw [hre, him]
    have hp0 : (A 0 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hA.pos.ne'
    have hsq0 : Real.sqrt (a * b : ℕ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos ha hb))).ne'
    dsimp only [x', y']
    have h1 : (ε * Real.sqrt (a * b : ℕ) * (z.2 : ℝ)) *
        (ε * (y - (A 0 1 : ℝ) * x / (A 0 0 : ℝ)) / Real.sqrt (a * b : ℕ)) =
        ε ^ 2 * (z.2 : ℝ) * (y - (A 0 1 : ℝ) * x / (A 0 0 : ℝ)) := by field_simp
    rw [h1, hε2, one_mul]
    field_simp
    ring

  let S_ann := (idealElemBall (a * b) J_A upper).filter (fun w => lower < nrm w / J_A.absNorm)
  have htsum_eq : (∑' z : ℤ × ℤ, mobiusBandForm a b A oddOnly lower upper z *
      Complex.exp (2 * Real.pi * Complex.I * ((z.1 : ℝ) * (r / (u : ℝ) + x) + (z.2 : ℝ) * (s / (u : ℝ) + y)))) =
      ∑ w ∈ S_ann, ((ArithmeticFunction.moebius (nrm w / J_A.absNorm) : ℂ) * g w) *
        F (emb w (imagQuadPlace (a * b))) := by
    let S_z : Finset (ℤ × ℤ) := S_ann.preimage (formEmbed ha hb A)
      ((formEmbed_injective ha hb hA).injOn)
    have hmem_Sz (z : ℤ × ℤ) : z ∈ S_z ↔
        lower < (quadForm A (vec2 z)).toNat ∧ (quadForm A (vec2 z)).toNat ≤ upper := by
      simp only [S_z, mem_preimage, S_ann, mem_filter, mem_idealElemBall (a * b), hJ_Anorm,
        nrm_formEmbed ha hb hA, Nat.mul_div_cancel_left _ hp_pos]
      constructor
      · rintro ⟨⟨_, _, hle⟩, hlt⟩
        exact ⟨hlt, Nat.le_of_mul_le_mul_left hle hp_pos⟩
      · rintro ⟨hlt, hle⟩
        have hpos : 0 < (quadForm A (vec2 z)).toNat := (Nat.zero_le _).trans_lt hlt
        have hw0 : formEmbed ha hb A z ≠ 0 := by
          intro h0
          have hn := nrm_formEmbed ha hb hA z
          have hn0 : nrm (0 : 𝓞 (ImagQuad (a * b))) = 0 := by simp [nrm]
          rw [h0, hn0] at hn
          have := Nat.mul_pos hp_pos hpos
          omega
        exact ⟨⟨hw0, formEmbed_mem_formIdeal ha hb A z, Nat.mul_le_mul_left _ hle⟩, hlt⟩
    rw [tsum_eq_sum (s := S_z) (fun z hz => by
      have hnot : ¬ (lower < (quadForm A (vec2 z)).toNat ∧ (quadForm A (vec2 z)).toNat ≤ upper) :=
        mt (hmem_Sz z).mpr hz
      simp only [mobiusBandForm]
      rw [ite_eq_right (fun h => hnot ⟨h.2.1, h.2.2⟩), zero_mul])]
    have hsub_img : S_z.image (formEmbed ha hb A) ⊆ S_ann := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
      exact mem_preimage.mp hz
    symm
    rw [← sum_subset hsub_img (fun w _ hnot => by
      have hg0 : g w = 0 := by
        dsimp only [g]
        rw [dite_eq_right]
        rintro ⟨z, rfl⟩
        exact hnot (mem_image.mpr ⟨z, mem_preimage.mpr (by assumption), rfl⟩)
      rw [hg0, mul_zero, zero_mul])]
    rw [sum_image (fun z₁ _ z₂ _ h => formEmbed_injective ha hb hA h)]
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨hlt, hle⟩ := (hmem_Sz z).mp hz
    rw [hJ_Anorm, nrm_formEmbed ha hb hA z, Nat.mul_div_cancel_left _ hp_pos,
      hg_embed z, hF_eval z]
    have hphase : (z.1 : ℝ) * (r / (u : ℝ) + x) + (z.2 : ℝ) * (s / (u : ℝ) + y) =
        ((z.1 : ℝ) * (r / (u : ℝ)) + (z.2 : ℝ) * (s / (u : ℝ))) + ((z.1 : ℝ) * x + (z.2 : ℝ) * y) := by
      ring
    have hcexp : Complex.exp (2 * Real.pi * Complex.I *
        ((z.1 : ℝ) * (r / (u : ℝ) + x) + (z.2 : ℝ) * (s / (u : ℝ) + y))) =
        formWave ((z.1 : ℝ) * (r / (u : ℝ) + x) + (z.2 : ℝ) * (s / (u : ℝ) + y)) := by
      unfold formWave; push_cast; rfl
    rw [hcexp, hphase, formWave_add]
    dsimp only [mobiusBandForm, fDisc]
    by_cases ho : oddOnly = true → Odd (quadForm A (vec2 z)).toNat ∧ (quadForm A (vec2 z)).toNat.Coprime (a * b)
    · rw [ite_eq_left ho, ite_eq_left ⟨ho, hlt, hle⟩, one_mul, mul_assoc, ← formWave_add, ← formWave_add]
    · rw [ite_eq_right ho, ite_eq_right (fun h => ho h.1)]; ring
  rw [htsum_eq]

  have hU_le : (U : ℝ) ≤ Real.log Y ^ (3 * k + 1 + E) := by
    have hUeq : (U : ℝ) = C_mod * (u : ℝ) := by
      unfold U C_mod; push_cast; ring
    rw [hUeq, pow_add]
    exact mul_le_mul hCmod_le huY (Nat.cast_nonneg u) (by positivity)
  let L_F : ℝ := 2 * Real.pi * (|x'| + |y'|)
  have hLF_le : L_F * Real.sqrt ((J_A.absNorm : ℝ) * Y) ≤ Real.log Y ^ (3 * k + 1 + E) := by
    have hp_r : (0 : ℝ) < A 0 0 := Int.cast_pos.mpr hA.pos
    have hsq_pos : 0 < Real.sqrt (a * b : ℕ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos ha hb))
    have hxy_le : |x'| + |y'| ≤
        (1 / (A 0 0 : ℝ) + (1 + |(A 0 1 : ℝ)| / (A 0 0 : ℝ)) / Real.sqrt (a * b : ℕ)) *
        (Real.log Y ^ E / Real.sqrt Y) := by
      have hx' : |x'| ≤ (1 / (A 0 0 : ℝ)) * (Real.log Y ^ E / Real.sqrt Y) := by
        dsimp only [x']
        rw [abs_div, abs_of_pos hp_r, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right hx hp_r.le
      have hy' : |y'| ≤ ((1 + |(A 0 1 : ℝ)| / (A 0 0 : ℝ)) / Real.sqrt (a * b : ℕ)) *
          (Real.log Y ^ E / Real.sqrt Y) := by
        dsimp only [y']
        rw [abs_div, abs_mul, hεabs, one_mul, abs_of_pos hsq_pos]
        have hnum : |y - (A 0 1 : ℝ) * x / (A 0 0 : ℝ)| ≤
            (1 + |(A 0 1 : ℝ)| / (A 0 0 : ℝ)) * (Real.log Y ^ E / Real.sqrt Y) := by
          refine (abs_sub _ _).trans ?_
          rw [abs_div, abs_mul, abs_of_pos hp_r, mul_div_right_comm]
          have h1 : |(A 0 1 : ℝ)| / (A 0 0 : ℝ) * |x| ≤
              |(A 0 1 : ℝ)| / (A 0 0 : ℝ) * (Real.log Y ^ E / Real.sqrt Y) :=
            mul_le_mul_of_nonneg_left hx (by positivity)
          linarith
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hnum hsq_pos.le
      linarith
    calc
      L_F * Real.sqrt ((J_A.absNorm : ℝ) * Y)
          = 2 * Real.pi * (|x'| + |y'|) * (Real.sqrt (J_A.absNorm : ℝ) * Real.sqrt Y) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _)]
      _ ≤ 2 * Real.pi * ((1 / (A 0 0 : ℝ) + (1 + |(A 0 1 : ℝ)| / (A 0 0 : ℝ)) / Real.sqrt (a * b : ℕ)) *
            (Real.log Y ^ E / Real.sqrt Y)) * (Real.sqrt (J_A.absNorm : ℝ) * Real.sqrt Y) := by
        gcongr
      _ = C_lip * Real.log Y ^ E := by
        unfold C_lip
        field_simp [hsqrtY.ne']
      _ ≤ Real.log Y ^ (3 * k + 1) * Real.log Y ^ E := mul_le_mul_of_nonneg_right hClip_le (by positivity)
      _ = Real.log Y ^ (3 * k + 1 + E) := by rw [pow_add _ (3 * k + 1) E]
  exact hann upper lower hupY U hU_pos hU_le g hg_per L_F (by unfold L_F; positivity) hLF_le F
    (linear_polarTest x' y')

theorem disks_of_angular (hs : AngularSaving) : Ellipse.DiskFamily (fun _ => True) := by
  apply Ellipse.disks_of_tail
  intro k p j
  obtain ⟨B, he⟩ := varying_band hs k p j
  refine ⟨B, ?_⟩
  filter_upwards [he] with Y hy
  intro b hb hbX hbB M hred hprim lower upper hupp u hu hux r s x y hx hy'
  have h := hy 1 b (by decide) hb (by rwa [one_mul]) (by rwa [one_mul]) M hred hprim true
    lower upper hupp u hu hux r s x y hx hy'
  refine le_trans (le_of_eq (congrArg norm ?_)) h
  unfold Ogp12DiagonalWeighted_aux.fourier Ogp12DiagonalWeighted_aux.wave
  refine tsum_congr fun z => ?_
  congr 2; push_cast; ring

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform
