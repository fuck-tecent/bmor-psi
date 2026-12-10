import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Bad.Trans
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Weighted.BadRows
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Weighted.BadW

/-! The bad rows of Lemma 5.4 for an admissible family (owner KTw): `bad_rows1` (BadRows.lean)
translated to the marks of `KcThm26.Family` and to the definitions of Weighted/Defs.lean.  The
translation is the one of `KcSec10.P101.minBad_at` (Sec10/Prop101/Split.lean, owner KTa2b), itself
taken from `KcThm26.minBad_of_fiber` (KcTargetThm26BilinearV2/Minor/Bad.lean, origin/main).
With `pairTw_sub_pairAw_le` (BadW.lean) this gives Lemma 5.4 with the transition factor. -/

namespace KcSec10.W

open Finset KcThm26 KcThm26.BadB KcThm26.MinRed

open Classical in
/-- The tests (G1) and (G2) of Section 5 for a label `c` and a ratio `r`; (G1) with the exponents
`l ≤ Y^e₁`, `‖l (c/b) r‖ > Y^e₂` (paper: `e₁ = 1/5`, `e₂ = -7/10`; Section 17: `49/100`, `-51/100`).
This is the `goodState` of `KcThm26.MinBadStmt`. -/
def GoodState (N k : ℕ) (lam : ℕ → ℝ) (e₁ e₂ : ℝ) (Y D c : ℕ) (r : ℝ) : Prop :=
  (∀ b ∈ c.divisors.filter (fun b => b ∈ AY N k lam Y ∧ D ≤ c / b ∧ c / b < 2 * D),
    ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ e₁⌋₊,
      (Y : ℝ) ^ e₂ < |(l : ℝ) * ((c / b : ℕ) : ℝ) * r - (round ((l : ℝ) * ((c / b : ℕ) : ℝ) * r) : ℝ)|) ∧
  (∀ I : Finset (Fin k), ∀ hI : I.Nonempty,
    ∑ Tf ∈ ((Finset.Icc 1 N).filter (fun n => ∃ f : Fin k → ℕ,
        (∀ i ∈ Finset.univ \ I, f i ∈ markSet N k lam i) ∧ n = ∏ i ∈ Finset.univ \ I, f i)).filter
        (fun Tf : ℕ => ∃ d₁ ∈ (c.divisors.filter (fun b => b ∈ AY N k lam Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
            (fun b => c / b),
          ∃ d₂ ∈ (c.divisors.filter (fun b => b ∈ AY N k lam Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
            (fun b => c / b),
          ∃ Z₁ ∈ (Finset.Icc 1 N).filter (fun n => ∃ f : Fin k → ℕ,
            (∀ i ∈ I.erase (I.max' hI), f i ∈ markSet N k lam i) ∧ n = ∏ i ∈ I.erase (I.max' hI), f i),
          ∃ Z₂ ∈ (Finset.Icc 1 N).filter (fun n => ∃ f : Fin k → ℕ,
            (∀ i ∈ I.erase (I.max' hI), f i ∈ markSet N k lam i) ∧ n = ∏ i ∈ I.erase (I.max' hI), f i),
            d₁ * Z₁ ≠ d₂ * Z₂ ∧
            |(((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r -
              (round ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) : ℝ)| <
              100 * Real.exp (-lam (((I.max' hI) : ℕ) + 1))),
      (1 : ℝ) / ((Tf : ℝ) * ∏ i ∈ Finset.univ \ I, ∑ p ∈ markSet N k lam i, (1 : ℝ) / (p : ℝ)) ≤
        Real.exp (-lam (((I.max' hI) : ℕ) + 1) / 4))

/-- The bad-row bound of Lemma 5.4 (paper exponents of (G1)). -/
def BadRowsAt (θ₂ ζ ι A₀ : ℝ) (k : ℕ) (C E : ℝ) (η ψ : ℝ → ℝ) (B₀ : ℝ) : Prop :=
  by
    classical
    exact
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ lam : ℕ → ℝ, Family N k lam B₀ θ₂ →
        ∀ M₁ M₂ x₁ x₂ y₁ y₂ Y D : ℕ,
          (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) →
          M₁ ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ 2 * M₁ → M₂ ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ 2 * M₂ →
          1 ≤ Y → (N : ℝ) ≤ (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) → (AY N k lam Y).Nonempty →
          1 ≤ D → D ≤ (4 * Y) ^ (2 * ⌊Real.log (N : ℝ) ^ ι⌋₊) →
          2 * (Real.log (N : ℝ) ^ C * Real.log (N : ℝ) ^ C) ^ 2 *
              (kappaJ N k lam ⌊Real.log (N : ℝ) ^ ι⌋₊ * ∑ g ∈ Finset.range N,
                ∑ u ∈ SFiber N k lam ⌊Real.log (N : ℝ) ^ ι⌋₊ M₁ M₂ Y D g,
                  (if ((u.1.1 / u.2) ∈ (Finset.Ioc x₁ x₂).filter (fun m =>
                        (m = 1 ∨ Real.exp (Real.log (N : ℝ) ^ ζ) < (m.minFac : ℝ)) ∧
                          Nat.Coprime m N) ∧ u.1.2 ∈ Finset.Ioc y₁ y₂) ∧
                      ¬ GoodState N k lam ((1 : ℝ) / 5) (-(7 : ℝ) / 10) Y D u.2 (rFib N g u.1)
                    then (1 : ℝ) else 0) *
                  ∑ u' ∈ SFiber N k lam ⌊Real.log (N : ℝ) ^ ι⌋₊ M₁ M₂ Y D g,
                    ‖KTw N k lam η ψ A₀ ⌊Real.log (N : ℝ) ^ ι⌋₊ Y D TW.one u u'‖) ≤
            1 * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) / Real.log (N : ℝ) ^ E

set_option maxHeartbeats 2000000 in
theorem badRows_at (hFib : FiberEquiStmt) (θ₂ ζ ι ϱ : ℝ) (hθ₂ : 0 < θ₂) (hθ₂h : θ₂ < 1 / 2)
    (hι : 0 < ι) (hsum : θ₂ + ι < ϱ) (hϱ : ϱ < 1 - θ₂)
    (A₀ : ℝ) (hA₀ : 0 < A₀) (k : ℕ) (hk : 1 ≤ k) (C E : ℝ) (hC : 0 < C) (hE : 0 < E)
    (η ψ : ℝ → ℝ) (hη : IsBump η) (hψ : IsCutoff ψ) (B₀ : ℝ) (hB₀2 : 2 ≤ B₀)
    (hB₀ : 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 1) ≤ B₀) :
    BadRowsAt θ₂ ζ ι A₀ k C E η ψ B₀ := by
  classical
  unfold BadRowsAt
  intro δ hδ0 hδ1
  have hϱ1 : ϱ < 1 := by linarith
  obtain ⟨H₀, hH₀, hcore⟩ := bad_rows1 (ι := ι) (ζ := ζ) (δ := δ) (η := η) (ψ := ψ) hFib hθ₂ hι
    hsum hϱ1 hA₀ hk hC hE hη.2.2 hψ.2.2.1 hψ.2.2.2.1 hψ.2.2.2.2 hB₀ hδ0 hδ1
  refine ⟨H₀, hH₀, ?_⟩
  intro N hN lam hF
  have hN3 : 3 ≤ N := by omega
  have hB0 : 0 < B₀ := by linarith
  obtain ⟨h20, hθL, hc⟩ := hcore N hN
  obtain ⟨hMH, hK⟩ := MH_of_family hF hB₀2 hθ₂h hN3 hk h20 hθL
  have key := hc (LamExt k lam) (Finset.range k) (lam 1) _ hMH hF.1 hK
  have hP : ∀ (j : ℕ) (hj : j < k) (p : ℕ),
      (p.Prime ∧ ¬ p ∣ N ∧ Real.exp (LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * LamExt k lam j)) ↔ p ∈ markSet N k lam ⟨j, hj⟩ := by
    intro j hj p
    apply inInt_iff_mark hj _ (by omega)
    have h1 := hMH.le_K (Finset.mem_range.2 hj)
    rw [LamExt_lt hj] at h1
    exact h1.trans hMH.KL
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet N k lam i) (markSet N k lam j) :=
    fun i j hij => markSet_disjoint hF hB0 hN3 hij
  have hA' := fun a => (inA_iff_old hdisj hP a).symm
  have hV := (Vmass_eq hP).symm
  have hPC := fun m c => (prodCard_iff (N := N) (k := k) (lam := lam)
    (fun j => (Finset.Icc 1 N).filter (fun p : ℕ =>
      p.Prime ∧ ¬ p ∣ N ∧ Real.exp (LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * LamExt k lam j)))
    (fun j hj => by
      ext p
      rw [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨-, hp⟩; exact (hP j hj p).1 hp
      · intro hp; exact ⟨(mem_markSet.1 hp).1, (hP j hj p).2 hp⟩) m c).symm
  have hG := fun A Y D c r => (good_iff hP A Y D c r).symm
  dsimp only at hG
  intro M₁ M₂ x₁ x₂ y₁ y₂ Y D hM₁ hM₂ hx₁ hx₁₂ hx₂ hy₁ hy₁₂ hy₂ hY1 hNY hAY hD1 hDhi
  have hAY' : ((Finset.Icc Y (4 * Y)).filter (fun a => ∃ f : ℕ → ℕ, (∀ j ∈ Finset.range k,
        (f j).Prime ∧ ¬ f j ∣ N ∧ Real.exp (LamExt k lam j) < (f j : ℝ) ∧
          (f j : ℝ) ≤ Real.exp (2 * LamExt k lam j)) ∧ a = ∏ j ∈ Finset.range k, f j)).Nonempty := by
    obtain ⟨a, ha⟩ := hAY
    refine ⟨a, ?_⟩
    unfold AY at ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, (hA' a).2 ha.2⟩
  have key2 := key M₁ M₂ x₁ x₂ y₁ y₂ Y D hM₁ hM₂ hx₁ hx₁₂ hx₂ hy₁ hy₁₂ hy₂ hY1 hNY hAY' hD1 hDhi
  dsimp only at key2
  have hAYeq : (Finset.Icc Y (4 * Y)).filter (fun x => InA N k lam x) = AY N k lam Y := by
    unfold AY; exact Finset.filter_congr (fun _ _ => Iff.rfl)
  simp only [hA', hV, hPC, hAYeq] at key2
  simp only [hG (AY N k lam Y) Y D] at key2
  simp only [KTw_one]
  unfold SFiber kappaJ rFib GoodState IsProdCard InFiber Hmin majorArcs
  convert key2 using 10
  all_goals congr!

end KcSec10.W
