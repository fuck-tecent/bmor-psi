import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Assemble
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Vaughan
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.PerA
namespace KcShift95.Bilinear
open scoped BigOperators
open Finset Filter Classical KcShiftP71
noncomputable section

theorem count_of_typeII (N : ℤ) (hN : N ≠ 0) (hNe : Even N)
    (θ ζ B Q : ℝ) (k : ℕ) (hθ : 0 < θ) (hθ2 : θ < 1/2) (hθζ : θ < ζ) (hζ1 : ζ < 1)
    (hB : 2 ≤ B) (hQ : 0 < Q) (hk : 1 ≤ k) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ H : ℕ in atTop,
    ∀ lam : ℕ → ℝ, Fam71 (H:ℝ) k lam B θ →
    ∀ W : ℝ → ℝ, ∀ u v : ℕ → ℝ, WJ71 (H:ℝ) k lam W u v →
      let L := Real.log (H:ℝ)
      let V₀ := (H:ℝ)^((1:ℝ)/10)
      let z := Real.exp (L^ζ)
      ∀ R : ℝ, |T3 H z V₀ V₀ (F71 (H:ℝ) N k lam W u v)| ≤ R →
        |lhs71 (H:ℝ) N k lam W u v - main71 (H:ℝ) N k lam W u v| ≤
          K*(R+(H:ℝ)*L^(-Q)) := by
  obtain ⟨C,hC,H₁,_,hI⟩ := KcShiftP71.TypeI.typeI_proof θ ζ k hθ hθ2 hθζ hζ1 hk B hB Q hQ N hN hNe
  obtain ⟨H₂,_,hL⟩ := KcShiftP71.lhs θ ζ k hθ hθζ hζ1 hk B hB N hN hNe
  obtain ⟨H₃,_,hpow⟩ := KcShiftP71.eventually_pow_le Q hQ
  obtain ⟨Cm,hCm,hM⟩ := ErdosStraus.PrimeEstimates.Mertens.mertensSecond
  let D := (Real.log 2+2*Cm/Real.log 2)^k
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD0 : 0 ≤ D := by unfold D; positivity
  refine ⟨1+D*C+D,by positivity,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop H₁),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop H₂),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop H₃),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.exp (Real.exp 2))),
    eventually_ge_atTop (2:ℕ)] with H hH₁ hH₂ hH₃ hHlog hH2
  intro lam hfam W u v hWJ
  dsimp only
  intro R hR
  let x := (H:ℝ)
  let L := Real.log x
  let vc := x^((1:ℝ)/10)
  let z := Real.exp (L^ζ)
  let F := F71 x N k lam W u v
  let V := Vmass71 k lam
  have hx : 1 < x := by change (1:ℝ) < H; exact_mod_cast (by omega : 1 < H)
  have hc : (⌊x⌋₊:ℕ) = H := Nat.floor_natCast H
  have hLL : 2 ≤ Real.log L := by
    have e := Real.log_le_log (Real.exp_pos _) hHlog
    rw [Real.log_exp] at e
    exact (Real.le_log_iff_exp_le (Real.log_pos hx)).mpr e
  have hΛ1 : 0 < lam 1 := lt_of_lt_of_le (by nlinarith [hfam.1, hB, hLL] : 0 < B*Real.log L) hfam.1
  have hadm : KcShiftP71.TypeI.Adm k lam := ⟨hΛ1,hfam.2.2⟩
  have hv : V ≤ D := Vmass_le Cm hCm hM k lam (fun i => by
    have hi := i.isLt
    have hb := hfam.1
    have hB4 : 4 ≤ B*Real.log L := by nlinarith
    by_cases hi0 : i.val=0
    · rw [hi0]
      linarith [Real.log_two_lt_d9]
    · have hm := KcShiftP71.TypeI.lam_mono hadm 1 ((i:ℕ)+1) le_rfl (by omega) (by omega)
      linarith [Real.log_two_lt_d9])
  have hv0 : 0 ≤ V := by unfold V Vmass71; positivity
  have hR0 : 0 ≤ R := (abs_nonneg _).trans hR
  have hP0 : 0 ≤ x*L^(-Q) := by unfold L; positivity
  by_cases hVz : V=0
  · obtain ⟨h1,h2⟩ := lhs_main_zero_of_V x N k lam W u v hVz
    rw [h1,h2,sub_self,abs_zero]
    positivity
  have hA : |T1 H z vc F-T2 H z vc vc F-(1/V)*main71 x N k lam W u v| ≤ C*x*L^(-Q) := by
    simpa only [hc] using hI x hH₁ lam hfam W u v hWJ
  let S := ∑ n ∈ Icc 1 H,ArithmeticFunction.vonMangoldt n * Rz z n * F n
  have hB' : |V*S-lhs71 x N k lam W u v| ≤ x*L^(-Q) := by
    have h := (hL x hH₂ lam hfam W u v hWJ).trans (hpow x hH₃)
    simpa only [hc] using h
  have hvc : 1 ≤ vc := Real.one_le_rpow hx.le (by norm_num)
  have hS : S = T1 H z vc F-T2 H z vc vc F+T3 H z vc vc F :=
    vaughanRough H z vc vc hvc hvc F (fun n h => by
      have hh := F71_support x hx N k lam W u v hWJ.2.2 n h
      rw [hc] at hh
      exact hh)
  let a := V*S-lhs71 x N k lam W u v
  let b := T1 H z vc F-T2 H z vc vc F-(1/V)*main71 x N k lam W u v
  let c := T3 H z vc vc F
  have hEqu : lhs71 x N k lam W u v - main71 x N k lam W u v = -a+V*b+V*c := by
    have hVV : V*(1/V)=1 := by field_simp
    unfold a b c
    rw [hS]
    linear_combination (main71 x N k lam W u v)*hVV
  change |lhs71 x N k lam W u v - main71 x N k lam W u v| ≤ _
  rw [hEqu]
  have hTri : |-a+V*b+V*c| ≤ |a|+V*|b|+V*|c| := by
    have h1 := abs_add_le (-a+V*b) (V*c)
    have h2 := abs_add_le (-a) (V*b)
    rw [abs_mul,abs_of_nonneg hv0] at h1
    rw [abs_neg,abs_mul,abs_of_nonneg hv0] at h2
    linarith
  refine hTri.trans ?_
  have h2 := mul_le_mul hv hA (abs_nonneg _) hD0
  have h3 := mul_le_mul hv hR (abs_nonneg _) hD0
  change |a|+V*|b|+V*|c| ≤ (1+D*C+D)*(R+x*L^(-Q))
  calc
    _ ≤ x*L^(-Q)+D*(C*x*L^(-Q))+D*R := add_le_add (add_le_add hB' h2) h3
    _ ≤ _ := by
      have e1 := mul_nonneg (mul_nonneg hD0 hC.le) hR0
      have e2 := mul_nonneg hD0 hP0
      linarith
end
end KcShift95.Bilinear
