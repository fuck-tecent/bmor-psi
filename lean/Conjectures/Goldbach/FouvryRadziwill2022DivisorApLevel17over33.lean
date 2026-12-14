import Mathlib
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions
import Conjectures.Goldbach.FouvryRadziwill2022DivisorApLevel17over33.Defs
import Conjectures.Goldbach.FouvryRadziwill2022DivisorApLevel17over33.SelbergRoughSieve
import Conjectures.Goldbach.FouvryRadziwill2022DivisorApLevel17over33.DivisorFromComp

private lemma sum_filter_eq_of_eq {α : Type*} (s : Finset α) (p : α → Prop)
    (inst₁ inst₂ : DecidablePred p) (f g : α → ℝ) (hfg : ∀ x, f x = g x) :
    Finset.sum (@Finset.filter α p inst₁ s) f = Finset.sum (@Finset.filter α p inst₂ s) g := by
  have hs : @Finset.filter α p inst₁ s = @Finset.filter α p inst₂ s := by
    ext x
    simp only [Finset.mem_filter]
  rw [hs]
  exact Finset.sum_congr rfl fun x _ => hfg x

private lemma card_filter_univ_eq_cast {α : Type*} (ft₁ ft₂ : Fintype α) (p : α → Prop)
    (inst₁ inst₂ : DecidablePred p) :
    ((@Finset.filter α p inst₁ (@Finset.univ α ft₁)).card : ℝ) =
    ((@Finset.filter α p inst₂ (@Finset.univ α ft₂)).card : ℝ) := by
  have h : @Finset.filter α p inst₁ (@Finset.univ α ft₁) =
      @Finset.filter α p inst₂ (@Finset.univ α ft₂) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h]

theorem Conjectures.Goldbach.FouvryRadziwill2022DivisorApLevel17over33 : (letI := Classical.propDecidable;
∀ (k : ℕ) (ε : ℝ), 1 ≤ k → 0 < ε → ε < (1 : ℝ) / 10 →
  ∃ C_div : ℝ, 0 < C_div ∧
    ∀ (x Q : ℝ) (a : ℤ),
      12 ≤ x → 1 ≤ Q → Q ≤ (x ^ (((17 : ℝ) / 33) - ε)) →
      1 ≤ Int.natAbs a → (Int.natAbs a : ℝ) ≤ x / 12 →
      (let τ_k : ℕ → ℝ := fun n =>
         (((Finset.univ : Finset (Fin k → Fin n)).filter
             (fun f : Fin k → Fin n =>
               (∏ i : Fin k, ((f i).val + 1)) = n)).card : ℝ);
       ∑ q ∈ (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter
           (fun q : ℕ => 1 ≤ q ∧ Nat.Coprime q (Int.natAbs a)),
         |(∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
             (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), τ_k n) -
          (1 / (Nat.totient q : ℝ)) *
            (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
              (fun n : ℕ => Nat.Coprime n q), τ_k n)| ≤
        C_div * x / ((Real.log x) ^ (1 - ε)))) := by
  intro k ε hk hε hε10
  have hComp : FouvryRadziwillDiv.CompModuliProp :=
    Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions
  have hTriv : FouvryRadziwillDiv.TrivialSBoundProp :=
    FouvryRadziwillDiv.trivialS_tauK_bound
  obtain ⟨C_div, hC_div, hbound⟩ :=
    FouvryRadziwillDiv.divisor_ap_17over33_of_parts hComp hTriv k ε hk hε hε10
  refine ⟨C_div, hC_div, fun x Q a hx12 h1Q hQ ha1 hax => ?_⟩
  refine le_trans (le_of_eq ?_) (hbound x Q a hx12 h1Q hQ ha1 hax)
  unfold FouvryRadziwillDiv.compSet
  refine sum_filter_eq_of_eq _ _ _ _ _ _ fun q => ?_
  refine congrArg abs (congrArg₂ Sub.sub
    (sum_filter_eq_of_eq _ _ _ _ _ _ fun n => card_filter_univ_eq_cast _ _ _ _ _)
    (congrArg (HMul.hMul _) (sum_filter_eq_of_eq _ _ _ _ _ _ fun n =>
      card_filter_univ_eq_cast _ _ _ _ _)))
