import Mathlib
import Conjectures.Goldbach.KcShiftCor127BilinearPrefixSupremum.Defs
import Conjectures.Goldbach.KcShiftCor127BilinearPrefixSupremum.Major
import Conjectures.Goldbach.KcShiftCor127BilinearPrefixSupremum.MinorExcise
import Conjectures.Goldbach.KcShiftCor127BilinearPrefixSupremum.MinorSabs
import Conjectures.Goldbach.KcShiftCor127BilinearPrefixSupremum.MinorBad
import Conjectures.Goldbach.KcShiftCor127BilinearPrefixSupremum.MinorTransfer
import Conjectures.Goldbach.KcShiftCor127BilinearPrefixSupremum.MinorContr
import Conjectures.Goldbach.KcShiftCor127BilinearPrefixSupremum.MinorProp34
import Conjectures.Goldbach.KcShiftCor127BilinearPrefixSupremum.SquarePerron

/-!
# Corollary 12.7 — Bilinear supremum estimate for regular shifts `|N| ≤ x^(3/5)`

Deduces `Conjectures.Goldbach.KcShiftCor127BilinearPrefixSupremum` from the
regular-shift Perron transfer `KcShiftCor127.cor127Sigma_of_thm23` and the
elementary `BddAbove` bound on `supMean`.
-/

open KcShiftTII KcShiftReg KcShiftCor127

private lemma supMean_nonneg_and_le {x : ℝ} (hx : 3 ≤ x) {c : ℕ → ℂ} (hc : ∀ w, ‖c w‖ ≤ 1) :
    let S := (fun Q : ℝ => Real.sqrt ((1 / Q) * ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2)) ''
      Set.Ici (x ^ (1 / 2 : ℝ))
    0 ≤ sSup S ∧ ∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q →
      Real.sqrt ((1 / Q) * ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2) ≤ sSup S := by
  intro S
  have hxpos : 0 < x := by linarith
  have hx12 : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hxpos _
  have hbdd : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro y ⟨Q, hQ, rfl⟩
    have hQpos : 0 < Q := lt_of_lt_of_le hx12 hQ
    have hsum : ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ (Nat.floor Q : ℝ) := by
      calc ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2
          ≤ ∑ _q ∈ Finset.Icc 1 (Nat.floor Q), (1 : ℝ) := by
            refine Finset.sum_le_sum fun q _ => ?_
            have h1 : ‖c q‖ ≤ 1 := hc q
            nlinarith [norm_nonneg (c q)]
        _ = ((Finset.Icc 1 (Nat.floor Q)).card : ℝ) := by simp
        _ = (Nat.floor Q : ℝ) := by simp
    have hfl : (Nat.floor Q : ℝ) ≤ Q := Nat.floor_le hQpos.le
    have hratio : (1 / Q) * ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one hQpos]
      exact hsum.trans hfl
    calc Real.sqrt ((1 / Q) * ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2)
        ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hratio
      _ = 1 := Real.sqrt_one
  have hne : S.Nonempty := ⟨_, ⟨x ^ (1 / 2 : ℝ), Set.mem_Ici.mpr le_rfl, rfl⟩⟩
  have hge : ∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q →
      Real.sqrt ((1 / Q) * ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2) ≤ sSup S :=
    fun Q hQ => le_csSup hbdd ⟨Q, hQ, rfl⟩
  have h0 : 0 ≤ sSup S :=
    le_trans (Real.sqrt_nonneg _) (hge (x ^ (1 / 2 : ℝ)) le_rfl)
  exact ⟨h0, hge⟩

private lemma cor127_sum_eq {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {ζ : ℝ}
    {M₂ u v : ℕ} {β c : ℕ → ℂ} {ua va : ℕ → ℝ}
    {P : Fin k → Finset ℕ} {Aset : Finset ℕ} {V : ℝ}
    (hP : ∀ i, P i = markSet71R N k lam i)
    (hA : Aset = Aset71R N k lam)
    (hV : V = Vmass71R N k lam)
    {instM1 : ∀ m : ℕ, Decidable (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ))}
    {instM2 : ∀ m : ℕ, Decidable (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ))}
    {instC1 : ∀ m : ℕ, Decidable (Nat.Coprime m N.natAbs)}
    {instC2 : ∀ m : ℕ, Decidable (Nat.Coprime m N.natAbs)}
    {instN1 : DecidablePred (fun n : ℕ => Nat.Coprime n N.natAbs)}
    {instN2 : DecidablePred (fun n : ℕ => Nat.Coprime n N.natAbs)}
    {instA1 : ∀ m n : ℕ, DecidablePred (fun a' : ℕ =>
      0 < ((m * n : ℕ) : ℤ) - N ∧ a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧
      ua a' ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ va a')}
    {instA2 : ∀ m n : ℕ, DecidablePred (fun a' : ℕ =>
      0 < ((m * n : ℕ) : ℤ) - N ∧ a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧
      ua a' ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ va a')} :
    (∑ m ∈ Finset.Ioc u v,
      (@ite ℂ _ (instM1 m) ((ArithmeticFunction.moebius m : ℤ) : ℂ) 0) *
      (@ite ℂ _ (instC1 m) (1 : ℂ) 0) *
      ∑ n ∈ @Finset.filter ℕ (fun n => Nat.Coprime n N.natAbs) instN1 (Finset.Ioc M₂ (2 * M₂)),
        β n * (1 / (V : ℂ)) *
          ∑ a' ∈ @Finset.filter ℕ (fun a' =>
            0 < ((m * n : ℕ) : ℤ) - N ∧ a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧
            ua a' ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ va a') (instA1 m n) Aset,
            c ((((m * n : ℕ) : ℤ) - N).toNat / a')) =
    (∑ m ∈ Finset.Ioc u v,
      (@ite ℂ _ (instM2 m) ((ArithmeticFunction.moebius m : ℤ) : ℂ) 0) *
      (@ite ℂ _ (instC2 m) (1 : ℂ) 0) *
      ∑ n ∈ @Finset.filter ℕ (fun n => Nat.Coprime n N.natAbs) instN2 (Finset.Ioc M₂ (2 * M₂)),
        β n * (1 / (Vmass71R N k lam : ℂ)) *
          ∑ a' ∈ @Finset.filter ℕ (fun a' =>
            0 < ((m * n : ℕ) : ℤ) - N ∧ a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧
            ua a' ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ va a') (instA2 m n) (Aset71R N k lam),
            c ((((m * n : ℕ) : ℤ) - N).toNat / a')) := by
  have _ := hP
  subst hA
  subst hV
  refine Finset.sum_congr rfl fun m _ => ?_
  have hm1 : @ite ℂ _ (instM1 m) ((ArithmeticFunction.moebius m : ℤ) : ℂ) 0 =
      @ite ℂ _ (instM2 m) ((ArithmeticFunction.moebius m : ℤ) : ℂ) 0 := by
    by_cases h : m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ) <;> simp [h]
  have hm2 : @ite ℂ _ (instC1 m) (1 : ℂ) 0 = @ite ℂ _ (instC2 m) (1 : ℂ) 0 := by
    by_cases h : Nat.Coprime m N.natAbs <;> simp [h]
  rw [hm1, hm2]
  congr 1
  refine Finset.sum_congr (by ext n; simp only [Finset.mem_filter]) fun n _ => ?_
  congr 1
  exact Finset.sum_congr (by ext a'; simp only [Finset.mem_filter]) fun _ _ => rfl

theorem Conjectures.Goldbach.KcShiftCor127BilinearPrefixSupremum : (by
  classical
  exact
    let bad := fun (x ζ A₀ : ℝ) (H : ℕ) => ∃ (d : ℕ) (_ : NeZero d) (χ : DirichletCharacter ℂ d), χ.IsPrimitive ∧ 1 < d ∧ (∃ s₀ : ℂ, DirichletCharacter.LFunction χ s₀ = 0 ∧ 1 - 2 * (Real.log x) ^ (-ζ) * (Real.log (Real.log x)) ^ 2 < s₀.re ∧ |s₀.im| ≤ x ^ 4) ∧ ∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ (Real.log x) ^ A₀ ∧ d ∣ H * κ; 
    ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 5 / 6 ≤ ζ → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
      ∀ (δ C E : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < C → 0 < E →
        ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ δ →
        ∀ ζβ : ℝ, (ζβ = 0 ∨ ζβ = ζ) →
          let F := E + 4 * C - ζ - ζβ;
          F > 0 →
          ∀ k : ℕ, 1 ≤ k →
            ι * (k : ℝ) > 2 * F + ϱ →
            let t := F + min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - F));
            let A₀ := t + 1;
            let c₀ := 2 * (k : ℝ) + 3 * A₀ + 1;
            let Es := E + 9 * A₀ + 1;
            let D₁ := (Es + 2 * A₀ + 4 * C + 3) / 2;
            let cs := ε₁ ^ 3 / 4800;
            let B₀ := max (max (12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3)) (10 * (c₀ + t + 2))) ((6 * D₁ + 3 * (k : ℝ) + 4) / cs);
            ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
              let L := Real.log x;
              let z := Real.exp (L ^ ζ);
              ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) → ¬ bad x ζ A₀ N.natAbs →
                ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ → (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
                  let P := fun i : Fin k => (Finset.Icc 1 (Nat.ceil (Real.exp (2 * lam k)))).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) ∧ ¬ (ℓ ∣ N.natAbs));
                  let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧ ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
                  let Aset := (Finset.Icc 1 (Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i)))).filter inA;
                  let Scl := (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3;
                let V := ∏ i : Fin k, ∑ ℓ ∈ P i, (1 : ℝ) / (ℓ : ℝ);
                let uval := fun (m n : ℕ) => ((m * n : ℕ) : ℤ) - N;
                ∀ M₁ M₂ : ℕ, x ^ δ ≤ (M₁ : ℝ) → max (x ^ δ) ((N.natAbs : ℝ) * x ^ ε₁) ≤ (M₂ : ℝ) → x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) → (M₁ : ℝ) * (M₂ : ℝ) ≤ x →
                  ∀ u v : ℕ, M₁ ≤ u → v ≤ 2 * M₁ →
                    ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ L ^ C) →
                      (∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧ (ζβ = 0 ∨ n = 1 ∨ z < (n.minFac : ℝ))) → β n = 0) →
                        ∀ ua va : ℕ → ℝ, (∀ a ∈ Aset, 0 < ua a ∧ ua a ≤ va a ∧ va a ≤ 5 * x) →
                          ∀ c : ℕ → ℂ, (∀ w, ‖c w‖ ≤ 1) →
                            let supMean := sSup ((fun Q : ℝ => Real.sqrt ((1 / Q) * ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2)) '' Set.Ici (x ^ (1 / 2 : ℝ)));
                              ‖∑ m ∈ Finset.Ioc u v, (if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) * (if Nat.Coprime m N.natAbs then (1 : ℂ) else 0) *
                                ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
                                  β n * (1 / (V : ℂ)) * ∑ a' ∈ Aset.filter (fun a' => 0 < uval m n ∧ a' ∣ (uval m n).toNat ∧ ua a' ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ va a'), c ((uval m n).toNat / a')‖ ≤
                                C₀ * ((∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3) * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * (supMean + 1 / L) * Real.log L) := by
  classical
  intro bad θ₂ ζ ι ϱ hθ0 hθ2 hθζ hζ1 hζ56 hι hθι hϱ1 δ C E hδ0 hδ1 hC hE
    ε₁ hε10 hε1δ ζβ hζβ F hF k hk hιk t A₀ c₀ Es D₁ cs B₀
  have hP127 : ParamHyp127 θ₂ ζ ι ϱ δ C E ε₁ ζβ k :=
    ⟨hθ0, hθ2, hθζ, hζ1, hζ56, hι, hθι, hϱ1, hδ0, hδ1, hC, hE, hε10, hε1δ, hζβ, hF, hk, hιk⟩
  have hCor : Cor127SigmaStmt :=
    cor127Sigma_of_thm23
      (thm23_127_assemble square127 prop33_127
        (prop34_127_of_blocks excise127 lem93Shift127 sdSum127
          minBad127 minTransfer127 minContr127))
  obtain ⟨C₀, hC₀, x₀, hx₀, hmain⟩ := hCor θ₂ ζ ι ϱ δ C E ε₁ ζβ k hP127
  refine ⟨C₀, hC₀, x₀, hx₀, fun x hx => ?_⟩
  intro L z N hN hN35 hnb lam hlam1 hlamk hlam7 P inA Aset Scl V uval
    M₁ M₂ hM₁ hM₂ hX34 hXx u v hu hv β hβ hβs ua va huav c hc supMean
  have hx3 : 3 ≤ x := hx₀.trans hx
  have hfam : Family x k lam (B0127 C E ζ ζβ ι ϱ ε₁ k) θ₂ := ⟨hlam1, hlamk, hlam7⟩
  have hP_eq : ∀ i, P i = markSet71R N k lam i := fun i => by
    ext ℓ; simp only [P, markSet71R, Finset.mem_filter]
  have hinA_iff : ∀ a, inA a ↔ InA71R N k lam a := fun a => by
    dsimp only [inA, InA71R]
    refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => ?_
    rw [hP_eq i]
  have hA_eq : Aset = Aset71R N k lam := by
    ext a
    simp only [Aset, Aset71R, Finset.mem_filter, hinA_iff a]
  have hV_eq : V = Vmass71R N k lam := by
    dsimp only [V, Vmass71R]
    exact Finset.prod_congr rfl fun i _ => by rw [hP_eq i]
  have huav' : ∀ a' ∈ Aset71R N k lam, 0 < ua a' ∧ ua a' ≤ va a' ∧ va a' ≤ 5 * x := by
    intro a' ha'
    exact huav a' (hA_eq ▸ ha')
  have ⟨hsup0, hsuple⟩ := supMean_nonneg_and_le hx3 hc
  have hsup_sq : ∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q →
      ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ supMean ^ 2 * Q := by
    intro Q hQ
    have hxpos : 0 < x := by linarith
    have hQpos : 0 < Q := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hQ
    have hle := hsuple Q hQ
    have hnn : 0 ≤ (1 / Q) * ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rw [Real.sq_sqrt hnn, one_div_mul_eq_div, div_le_iff₀ hQpos] at hsq
    exact hsq
  have hres := hmain x hx N hN hN35 hnb lam hfam M₁ M₂ hM₁ hM₂ hX34 hXx
    u v hu hv ua va huav' β hβ hβs c hc supMean hsup0 hsup_sq
  rw [cor127_sum_eq hP_eq hA_eq hV_eq]
  exact hres
