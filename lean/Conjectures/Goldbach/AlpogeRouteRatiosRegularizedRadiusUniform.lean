import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ContinuedPair

open scoped Classical Topology

-- 复用题库核验版本 a606aaa7 的 GouContinuedPair.continued_pair。
-- 将延拓宽度取为 η + ρ，使常数对允许的全部半径一致。
private theorem invZetaAt (q : ℕ) (s : ℂ) :
    GouReciprocalKernel.invZetaQ q s =
      if s = 1 then 0 else (GouMainAnalytic.Z q s)⁻¹ := by
  by_cases h : s = 1 <;>
    simp [GouReciprocalKernel.invZetaQ, GouReciprocalKernel.invZeta,
      GouMainAnalytic.Z, h, div_eq_mul_inv, mul_comm]

theorem Conjectures.Goldbach.AlpogeRouteRatiosRegularizedRadiusUniform : (by
  classical
  exact let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let Zq := fun (q : ℕ) (a b c d : ℂ) => ζq q (a + b) * ζq q (c + d) / (ζq q (a + d) * ζq q (b + c)) * Aq q a b c d
    let prim := fun (q : ℕ) [NeZero q] => Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let Me := fun (q : ℕ) [NeZero q] (e : ℕ) => ((prim q).filter (fun χ => χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card
    let Xqe := fun (q e : ℕ) (s : ℂ) => ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - s) * Complex.Gamma ((1 - s + (e : ℂ)) / 2) / Complex.Gamma ((s + (e : ℂ)) / 2)
    let Hq := fun (q : ℕ) [NeZero q] (a b : ℂ) => (Me q 0 : ℂ) * Xqe q 0 a * Xqe q 0 b + (Me q 1 : ℂ) * Xqe q 1 a * Xqe q 1 b
    let raw := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ) * Zq q a b s t + Hq q a b * Zq q (1-b) (1-a) s t
    let box := fun (q : ℕ) (η : ℝ) (a b s t : ℂ) =>
      a.re = 1/2 ∧ b.re = 1/2 ∧ s.re = 1/2+η ∧ t.re = 1/2+η ∧
      max (max |a.im| |b.im|) (max |s.im| |t.im|) ≤ 100 * Real.log (2 * (q : ℝ))
    let M := fun (q : ℕ) [NeZero q] (a b s t V : ℂ) =>
      if a+b=1 then Filter.Tendsto (fun z : ℂ => raw q z b s t)
        (nhdsWithin a {a}ᶜ) (nhds V) else V = raw q a b s t
    let RC := fun (ω : ℝ) =>
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (q : ℕ) [NeZero q], 1 < q → ∀ a b s t : ℂ, box q η a b s t → ∃ V : ℂ,
          M q a b s t V ∧
          ‖(∑ χ ∈ prim q, DirichletCharacter.LFunction χ a * DirichletCharacter.LFunction (star χ) b /
              (DirichletCharacter.LFunction χ s * DirichletCharacter.LFunction (star χ) t)) - V‖ ≤
            C * (q : ℝ) ^ (1 - ω + ε) * (1 + max (max |a.im| |b.im|) (max |s.im| |t.im|)) ^ B
    let invq : ℕ → ℂ → ℂ := fun q z => if z=1 then 0 else (ζq q z)⁻¹
    let Bq := fun (q : ℕ) (a b s t : ℂ) =>
      ζq q (s+t) * invq q (a+t) * invq q (b+s) * Aq q a b s t
    let regularMain := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ) * ζq q (a+b) * Bq q a b s t +
        Hq q a b * ζq q (2-a-b) * Bq q (1-b) (1-a) s t
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let R := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ∑ χ ∈ prim q, χ.LFunction a * (star χ).LFunction b /
        (χ.LFunction s * (star χ).LFunction t)
    ∀ ω : ℝ, 0 < ω → ω ≤ 1/2 → RC ω → GRH →
      ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ 1/16 ∧ ∀ η : ℝ, 0 < η → η < η₁ →
        ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
          ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ s t : ℂ,
            s.re = 1/2+η → t.re = 1/2+η →
            |s.im| ≤ 5*Real.log (2*(q : ℝ)) → |t.im| ≤ 5*Real.log (2*(q : ℝ)) →
            ∀ ρ : ℝ, 0 < ρ → ρ ≤ η/4 → ∀ u v : ℂ,
              ‖u‖ ≤ ρ → ‖v‖ ≤ ρ →
              max ‖R q (s+u) (t+v) s t - regularMain q (s+u) (t+v) s t‖
                  ‖R q (1-t-v) (1-s-u) s t - regularMain q (1-t-v) (1-s-u) s t‖ ≤
                C*(q : ℝ)^(1-ω+8*(η+ρ)*(10+ω)+ε)) := by
  classical
  dsimp only
  intro ω hω hω' hRC hGRH
  have hinput : GouRatiosInput.RC ω := by
    simpa only [GouRatiosInput.RC, GouRatiosInput.box, GouRatiosInput.mainValue,
      GouRatiosInput.raw, GouRatiosInput.Zratio, GouMainAnalytic.Z, GouMainAnalytic.H,
      GouMainAnalytic.Me, GouMainAnalytic.P, GouMainAnalytic.X, GouReciprocalKernel.finiteEuler,
      GouEulerStrip.A, GouEulerStrip.factor, GouParityRecovery.ratio, GouParityRecovery.prim,
      MulChar.star_eq_inv] using hRC
  obtain ⟨η₀,hη₀,B,hB,hin⟩ := hinput
  refine ⟨min η₀ (1/16), lt_min hη₀ (by norm_num), min_le_right _ _, ?_⟩
  intro η hη hsmall ε hε
  have hη1 := lt_of_lt_of_le hsmall (min_le_right _ _)
  obtain ⟨C,hC,bound⟩ := GouContinuedPair.continued_pair hGRH hω' hB hin hη
    (lt_of_lt_of_le hsmall (min_le_left _ _)) (by linarith) hε
  refine ⟨C,hC,?_⟩
  intro q _ hq s t hs ht hS hT ρ hρ hρη u v hu hv
  have hδ : 0 < η+ρ := by positivity
  have hδ' : η+ρ ≤ 1/8 := by linarith
  have hlog : 1 ≤ Real.log (2*(q:ℝ)) := by
    have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
    have hh := Real.log_le_log (Real.exp_pos 1)
      (show Real.exp 1 ≤ 2*(q:ℝ) by linarith [Real.exp_one_lt_three])
    simpa only [Real.log_exp] using hh
  have shifted (x w : ℂ) (hx : x.re=1/2+η) (hw : ‖w‖≤ρ)
      (hh : |x.im|≤5*Real.log (2*(q:ℝ))) :
      |(x+w).re-1/2| ≤ η+ρ ∧ 1/2+η-ρ ≤ (x+w).re ∧
      |(x+w).im| ≤ 10*Real.log (2*(q:ℝ)) := by
    have hr := abs_le.mp ((Complex.abs_re_le_norm w).trans hw)
    have hi := (Complex.abs_im_le_norm w).trans hw
    simp only [Complex.add_re, Complex.add_im, hx]
    refine ⟨abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩,
      by linarith [hr.1], by linarith [abs_add_le x.im w.im]⟩
  obtain ⟨hA,hAl,hAi⟩ := shifted s u hs hu hS
  obtain ⟨hB',hBl,hBi⟩ := shifted t v ht hv hT
  have hz : η+ρ ≤ |(s+u).re+(t+v).re-1| := by
    apply le_trans _ (le_abs_self _)
    linarith
  have hS' : |s.im|≤10*Real.log (2*(q:ℝ)) := by linarith
  have hT' : |t.im|≤10*Real.log (2*(q:ℝ)) := by linarith
  have direct := bound q hq (η+ρ) hδ hδ' (s+u) (t+v) s t hA hB' hz hs ht hAi hBi hS' hT'
  have refl (x : ℂ) : |(1-x).re-1/2| = |x.re-1/2| := by
    rw [Complex.sub_re, Complex.one_re, show 1-x.re-1/2 = -(x.re-1/2) by ring, abs_neg]
  have reflIm (x : ℂ) : |(1-x).im| = |x.im| := by simp
  have hz' : η+ρ ≤ |(1-(t+v)).re+(1-(s+u)).re-1| := by
    simpa only [Complex.sub_re, Complex.one_re,
      show 1-(t+v).re+(1-(s+u).re)-1 = -((s+u).re+(t+v).re-1) by ring, abs_neg] using hz
  have reflected := bound q hq (η+ρ) hδ hδ' (1-(t+v)) (1-(s+u)) s t
    (by simpa only [refl] using hB') (by simpa only [refl] using hA) hz' hs ht
    (by simpa only [reflIm] using hBi) (by simpa only [reflIm] using hAi) hS' hT'
  simpa only [← sub_sub, GouMainAnalytic.rawRegularized, GouMainAnalytic.B,
    invZetaAt, GouMainAnalytic.Z, GouMainAnalytic.H, GouMainAnalytic.Me,
    GouMainAnalytic.P, GouMainAnalytic.X, GouReciprocalKernel.finiteEuler,
    GouEulerStrip.A, GouEulerStrip.factor, GouParityRecovery.ratio, GouParityRecovery.prim,
    MulChar.star_eq_inv] using max_le direct reflected
