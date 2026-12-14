import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPLow066
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPRough056
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPRough069

section PsSplitScope

/- Adapted from Goldbach-Proofs contributors, yiffyi, Apache-2.0,
   2c186563df257c6465cdc194c067fee8eccb94c5, Prime045. Variable column capacities. -/
namespace Pascal.Prime
open Finset Filter Goldbach.Dyadic2k.HighModulus
open scoped Classical
noncomputable section

def AtColumns (R S T : ℝ) (lam : ℕ → ℝ) : Prop :=
    ∃ α β γ : ℕ → ℝ,
      (∀ n : ℕ, |α n| ≤ 1 ∧ (n = 0 ∨ R < (n:ℝ) → α n = 0)) ∧
      (∀ n : ℕ, |β n| ≤ 1 ∧ (n = 0 ∨ S < (n:ℝ) → β n = 0)) ∧
      (∀ n : ℕ, |γ n| ≤ 1 ∧ (n = 0 ∨ T < (n:ℝ) → γ n = 0)) ∧
      (∀ d : ℕ, 1 ≤ d → lam d =
        ∑ r ∈ d.divisors, ∑ s ∈ (d/r).divisors, α r * β s * γ (d/r/s))


def OneSplit (η : ℝ) (H N : ℕ) (D : ℝ) (lam : ℕ → ℝ) : Prop :=
  ∃ (U V W τ : ℝ), 1 ≤ U ∧ 1 ≤ V ∧ 1 ≤ W ∧ U*V*W = D ∧
    0 ≤ τ ∧ τ ≤ 1/4-η/2 ∧
    U ≤ (H:ℝ)^(Real.log N / Real.log H-η/3) ∧
    V ≤ (H:ℝ)^(3/8-Real.log N / Real.log H+τ/2) ∧
    W ≤ (H:ℝ)^(1/4-τ-η/2) ∧ AtColumns U V W lam

def SplitCost (η : ℝ) (H N : ℕ) (Q : ℝ) (lam : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ (a : ℕ) (T : ℕ → ℝ) (M : ℝ), 0 ≤ M →
    (∀ D f, D ≤ Q → OneSplit η H N D f → |∑ q ∈ sourceModuli a D, f q * T q| ≤ M) →
    |∑ q ∈ sourceModuli a Q, lam q * T q| ≤ c * M

structure Flexible (η : ℝ) (J H : ℕ) (Q : ℝ) (lam : ℕ → ℝ) : Prop where
  abs_le : ∀ d : ℕ, 1 ≤ d → |lam d| ≤ 1
  cost : ∀ N : ℕ, (H:ℝ)^(59/1000:ℝ) ≤ N → (N:ℝ) ≤ (H:ℝ)^(3/8:ℝ) →
    SplitCost η H N Q lam (Real.log H ^ J)

def SingleTypeII : Prop :=
  ∀ (a : ℕ) (η : ℝ) (A P : ℕ), 1 ≤ a → 0 < η → η ≤ 1/10000 →
  ∃ K U G J : ℕ, ∀ᶠ H : ℕ in atTop,
    ∀ (M N : ℕ) (F B : ℕ → ℝ) (Q : ℝ) (lam : ℕ → ℝ),
      1 ≤ M → 1 ≤ N → (H:ℝ)^(59/1000:ℝ) ≤ N → (N:ℝ) ≤ (H:ℝ)^(3/8:ℝ) →
      M*N ≤ H → (H:ℝ) / Real.log H ^ P ≤ (M:ℝ)*N →
      (∀ m ∈ Ioc M (2*M), |B m| ≤ (Real.log H*(m.divisors.card:ℝ))^6) →
      (∀ n ∈ Ioc N (2*N), |F n| ≤ (Real.log H*(n.divisors.card:ℝ))^6 ∧
        (F n ≠ 0 → Pascal.RoughAt (Real.log H ^ K) n)) →
      SW H N U G J F → Q ≤ (H:ℝ)^(5/8-η) → OneSplit η H N Q lam →
      |∑ q ∈ sourceModuli a Q, lam q * rectangle a q M N B F| ≤
        (H:ℝ) / Real.log H ^ A

def FlexTypeII (L : ℕ) : Prop :=
  ∀ (a : ℕ) (η : ℝ) (A P : ℕ), 1 ≤ a → 0 < η → η ≤ 1/10000 →
  ∃ K U G J : ℕ, ∀ᶠ H : ℕ in atTop,
    ∀ (M N : ℕ) (F B : ℕ → ℝ) (Q : ℝ) (lam : ℕ → ℝ),
      1 ≤ M → 1 ≤ N → (H:ℝ)^(59/1000:ℝ) ≤ N → (N:ℝ) ≤ (H:ℝ)^(3/8:ℝ) →
      M*N ≤ H → (H:ℝ) / Real.log H ^ P ≤ (M:ℝ)*N →
      (∀ m ∈ Ioc M (2*M), |B m| ≤ (Real.log H*(m.divisors.card:ℝ))^6) →
      (∀ n ∈ Ioc N (2*N), |F n| ≤ (Real.log H*(n.divisors.card:ℝ))^6 ∧
        (F n ≠ 0 → Pascal.RoughAt (Real.log H ^ K) n)) →
      SW H N U G J F → Q ≤ (H:ℝ)^(5/8-η) → Flexible η L H Q lam →
      |∑ q ∈ sourceModuli a Q, lam q * rectangle a q M N B F| ≤
        (H:ℝ) / Real.log H ^ A

end
end Pascal.Prime

end PsSplitScope

section PsComplexScope

/-!
The divisor expansion adapts tri_apply in Prime077.lean,
Pascadi2025TriplyWellFactorable5over8, Goldbach-Proofs contributors, yiffyi,
2c186563df257c6465cdc194c067fee8eccb94c5, Apache-2.0.
Here each complex column is expanded into two normalized real columns.
-/

noncomputable section
open Finset Pascal.Prime
open scoped Classical
namespace PS
namespace ComplexCols

abbrev Index := Bool × Bool × Bool

def part (C : ℝ) (f : ArithmeticFunction ℂ) (b : Bool) (n : ℕ) : ℝ :=
  (if b then (f n).im else (f n).re) / C

def phase (b : Bool) : ℂ := if b then Complex.I else 1

def coeff (C : ℝ) (i : Index) : ℂ :=
  (C:ℂ)^3 * (phase i.1 * phase i.2.1 * phase i.2.2)

def realRow (C : ℝ) (f g h : ArithmeticFunction ℂ) (i : Index) (d : ℕ) : ℝ :=
  ∑ r ∈ d.divisors, ∑ s ∈ (d/r).divisors,
    part C f i.1 r * part C g i.2.1 s * part C h i.2.2 (d/r/s)

variable {C U V W : ℝ} {f g h : ArithmeticFunction ℂ}

theorem part_bound (hC : 1 ≤ C)
    (hf : ∀ n, ‖f n‖ ≤ C ∧ (f n ≠ 0 → (n:ℝ) ≤ U)) (b : Bool) (n : ℕ) :
    |part C f b n| ≤ 1 ∧ (n = 0 ∨ U < (n:ℝ) → part C f b n = 0) := by
  have hc : 0 < C := by linarith
  constructor
  · rw [part,abs_div,abs_of_pos hc,div_le_iff₀ hc,one_mul]
    refine le_trans ?_ (hf n).1
    split
    · exact Complex.abs_im_le_norm _
    · exact Complex.abs_re_le_norm _
  · intro hn
    have he : f n = 0 := by
      rcases hn with rfl | hn
      · simp
      · exact by_contra fun h => hn.not_ge ((hf n).2 h)
    simp [part,he]

theorem row_columns (hC : 1 ≤ C)
    (hf : ∀ n, ‖f n‖ ≤ C ∧ (f n ≠ 0 → (n:ℝ) ≤ U))
    (hg : ∀ n, ‖g n‖ ≤ C ∧ (g n ≠ 0 → (n:ℝ) ≤ V))
    (hh : ∀ n, ‖h n‖ ≤ C ∧ (h n ≠ 0 → (n:ℝ) ≤ W)) (i : Index) :
    AtColumns U V W (realRow C f g h i) :=
  ⟨part C f i.1,part C g i.2.1,part C h i.2.2,part_bound hC hf i.1,
    part_bound hC hg i.2.1,part_bound hC hh i.2.2,fun _ _ => rfl⟩

theorem part_sum (hC : 1 ≤ C) (f : ArithmeticFunction ℂ) (n : ℕ) :
    f n = ∑ b : Bool, (C:ℂ) * phase b * (part C f b n : ℂ) := by
  have hc : (C:ℂ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by linarith)
  simp [phase,part]
  conv_lhs => rw [← Complex.re_add_im (f n)]
  field_simp
  ring

theorem coeff_norm (hC : 1 ≤ C) (i : Index) : ‖coeff C i‖ = C^3 := by
  have he (b : Bool) : ‖phase b‖ = 1 := by cases b <;> simp [phase]
  simp only [coeff,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (show 0 < C by linarith),he,mul_one]

theorem triple (hC : 1 ≤ C) (f g h : ArithmeticFunction ℂ) (r s t : ℕ) :
    f r * g s * h t =
    ∑ i : Index, coeff C i *
      ((part C f i.1 r * part C g i.2.1 s * part C h i.2.2 t : ℝ) : ℂ) := by
  rw [part_sum hC f,part_sum hC g,part_sum hC h]
  rw [sum_mul_sum]
  simp only [sum_mul]
  simp only [Fintype.sum_prod_type, mul_sum, Complex.ofReal_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp only [coeff]
  ring

theorem expansion (hC : 1 ≤ C) (f g h : ArithmeticFunction ℂ) (d : ℕ) :
    (f*g*h) d = ∑ i : Index, coeff C i * (realRow C f g h i d : ℂ) := by
  rw [mul_assoc,ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun r s => f r * (g*h) s)]
  simp only [realRow, Complex.ofReal_sum, mul_sum]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun r _ => ?_
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun s t => g s * h t),
    mul_sum,sum_comm (s := univ)]
  refine sum_congr rfl fun s _ => ?_
  rw [← mul_assoc]
  exact triple hC f g h _ _ _

theorem support {lam : ℕ → ℝ} (hc : AtColumns U V W lam) {d : ℕ}
    (hd : 1 ≤ d) (hdD : U*V*W < (d:ℝ)) : lam d = 0 := by
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := hc
  rw [he d hd]
  refine sum_eq_zero fun r hr => sum_eq_zero fun s hs => ?_
  by_cases hu : U < (r:ℝ)
  · rw [(ha r).2 (Or.inr hu),zero_mul,zero_mul]
  by_cases hv : V < (s:ℝ)
  · rw [(hb s).2 (Or.inr hv),mul_zero,zero_mul]
  by_cases hw : W < ((d/r/s:ℕ):ℝ)
  · rw [(hc _).2 (Or.inr hw),mul_zero]
  exfalso
  apply hdD.not_ge
  have hmul : (r:ℝ)*s*((d/r/s:ℕ):ℝ) = d := by
    norm_cast
    rw [mul_assoc,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hs),
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hr)]
  exact hmul.symm.trans_le (mul_le_mul
    (mul_le_mul (le_of_not_gt hu) (le_of_not_gt hv) (Nat.cast_nonneg _)
      ((Nat.cast_nonneg _).trans (le_of_not_gt hu))) (le_of_not_gt hw)
    (Nat.cast_nonneg _) (mul_nonneg ((Nat.cast_nonneg _).trans (le_of_not_gt hu))
      ((Nat.cast_nonneg _).trans (le_of_not_gt hv))))

theorem shrink {lam : ℕ → ℝ} {B : ℝ} (hc : AtColumns U V W lam)
    (ht : U*V*W ≤ B) (a : ℕ) (T : ℕ → ℝ) :
    (∑ q ∈ sourceModuli a B, lam q * T q) =
      ∑ q ∈ sourceModuli a (U*V*W), lam q * T q := by
  have hsub : sourceModuli a (U*V*W) ⊆ sourceModuli a B := by
    intro q hq
    obtain ⟨hq,hqa⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨Icc_subset_Icc_right (Nat.floor_mono ht) hq,hqa⟩
  refine (sum_subset hsub fun q hq hqD => ?_).symm
  obtain ⟨hq,hqa⟩ := mem_filter.mp hq
  have hq₁ := (mem_Icc.mp hq).1
  have hD : U*V*W < (q:ℝ) := by
    by_contra! h
    exact hqD (mem_filter.mpr ⟨mem_Icc.mpr ⟨hq₁,Nat.le_floor h⟩,hqa⟩)
  rw [support hc hq₁ hD,zero_mul]

theorem total (hC : 1 ≤ C) (f g h : ArithmeticFunction ℂ) (w : ℂ)
    (S : Finset ℕ) (T : ℕ → ℝ) :
    (∑ q ∈ S, (w * (f*g*h) q).re * T q) =
      (∑ i : Index, w * coeff C i *
        ((∑ q ∈ S, realRow C f g h i q * T q : ℝ) : ℂ)).re := by
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,mul_sum]
  rw [sum_comm (s := univ),Complex.re_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [expansion hC f g h q,mul_sum,Complex.re_sum,sum_mul,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,← mul_assoc]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]

theorem total_bound {M : ℝ} (hC : 1 ≤ C) (f g h : ArithmeticFunction ℂ) (w : ℂ)
    (S : Finset ℕ) (T : ℕ → ℝ)
    (ht : ∀ i : Index, |∑ q ∈ S, realRow C f g h i q * T q| ≤ M) :
    |∑ q ∈ S, (w * (f*g*h) q).re * T q| ≤ (8*C^3*‖w‖) * M := by
  rw [total hC f g h w S T]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  calc
    _ ≤ ∑ _i : Index, ‖w‖ * C^3 * M := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_mul,norm_mul,coeff_norm hC,Complex.norm_real,Real.norm_eq_abs]
      have hc : 0 < C := by linarith
      exact mul_le_mul_of_nonneg_left (ht i) (by positivity)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_univ]
      norm_num [Index,Fintype.card_prod]
      ring

end ComplexCols

open ComplexCols

theorem complex_cost {H N : ℕ} {B U V W τ C : ℝ}
    {f g h : ArithmeticFunction ℂ} (w : ℂ)
    (hC : 1 ≤ C) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W) (ht : U*V*W ≤ B)
    (ht0 : 0 ≤ τ) (ht1 : τ ≤ 1/4-(1/1000000)/2)
    (hU : U ≤ (H:ℝ)^(Real.log N / Real.log H-(1/1000000)/3))
    (hV : V ≤ (H:ℝ)^(3/8-Real.log N / Real.log H+τ/2))
    (hW : W ≤ (H:ℝ)^(1/4-τ-(1/1000000)/2))
    (hf : ∀ n, ‖f n‖ ≤ C ∧ (f n ≠ 0 → (n:ℝ) ≤ U))
    (hg : ∀ n, ‖g n‖ ≤ C ∧ (g n ≠ 0 → (n:ℝ) ≤ V))
    (hh : ∀ n, ‖h n‖ ≤ C ∧ (h n ≠ 0 → (n:ℝ) ≤ W)) :
    SplitCost (1/1000000) H N B (fun n => (w * (f*g*h) n).re) (8*C^3*‖w‖) := by
  intro a T M _ hM
  refine total_bound hC f g h w (sourceModuli a B) T fun i => ?_
  have hc := row_columns hC hf hg hh i
  rw [shrink hc ht a T]
  exact hM (U*V*W) (realRow C f g h i) ht
    ⟨U,V,W,τ,hu,hv,hw,rfl,ht0,ht1,hU,hV,hW,hc⟩

end PS
end

end PsComplexScope

section PsHighScope

/- Adapted from Goldbach-Proofs contributors, yiffyi, Apache-2.0,
   2c186563df257c6465cdc194c067fee8eccb94c5, Rough047. Variable column capacities. -/
open Finset Filter Real TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical

namespace Pascal.Rough

noncomputable section

 
def FlexHighDyadic (a : ℕ) (η ε δ : ℝ) (P : ℕ) : Prop :=
  ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ᶠ H : ℕ in atTop,
    ∀ M N i j k : ℕ,
      let Q : ℕ := 2^i
      let R : ℕ := 2^j
      let S : ℕ := 2^k
      let n := log (N:ℝ)/log (H:ℝ)
      0 < M → 0 < N → (H:ℝ)^(59/1000:ℝ) ≤ N → (N:ℝ) ≤ (H:ℝ)^(3/8:ℝ) →
      M*N ≤ H → (H:ℝ)/log H^P ≤ (M:ℝ)*N →
      (Q:ℝ) ≤ (H:ℝ)^(n-η/4) → (∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1/4-η/2 ∧
        (R:ℝ) ≤ (H:ℝ)^(3/8-n+τ/2) ∧ (S:ℝ) ≤ (H:ℝ)^(1/4-τ-η/2)) → (H:ℝ)^(1/2-ε) ≤ ((8*Q*R*S:ℕ):ℝ) →
      4*(R*S) ≤ H → ∀ mods : Finset ℕ, mods ⊆ Icc Q (2*Q) →
      (∀ q ∈ mods, q.Coprime a) →
      ∀ ρ σ F : ℕ → ℝ, ColumnFactor a R ρ → ColumnFactor a S σ →
      let β := splitWeight R S (fun r s => (ρ r:ℂ)*(σ s:ℂ))
      ColumnWeight H R S 1 K β → (∀ t ∈ bulkT R S, β t ≠ 0 → t.Coprime a) →
      ShortWeight H N K F →
      (∑ q ∈ mods, ‖weightedPairs N (bulkT R S) β F q (pairCount a M) -
        Zero.goodZero M N (bulkT R S) β F q‖) ≤ (M:ℝ)*N^2/(Q*(H:ℝ)^δ)

end

end Pascal.Rough

end PsHighScope

section PsSingleScope

/- Adapted from Goldbach-Proofs contributors, yiffyi, Apache-2.0,
   2c186563df257c6465cdc194c067fee8eccb94c5,
   Pascadi2025TriplyWellFactorable5over8.Rough056 and Rough069.
   Use one prescribed decomposition for each rectangle and allow a transfer
   between the two inner column exponents. -/

section SingleGroupReduction

open Finset Filter Real Goldbach.Dyadic2k.HighModulus
open scoped Classical

namespace Pascal.Rough

noncomputable section

private theorem eventually_single_rectangles (a A K : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∀ᶠ H : ℕ in atTop, ∀ Z : ℕ, 2 ≤ Z → (Z:ℝ) ≤ (log H)^(K+1) →
      ∀ M N : ℕ, M*N ≤ H → ∀ B F : ℕ → ℝ,
        (∀ m ∈ Ioc M (2*M), |B m| ≤ (log H*tau m)^6) →
        (∀ n ∈ Ioc N (2*N), |F n| ≤ (log H*tau n)^6) →
      ∀ Q R S T : ℝ, Q ≤ (H:ℝ)^(5/8:ℝ) → 1 ≤ R → 1 ≤ S → 1 ≤ T → R*S*T = Q →
      ∀ lam : ℕ → ℝ, Pascal.Prime.AtColumns R S T lam →
      (∀ β γ : ℕ → ℝ, (∀ n, |β n| ≤ 1) → (∀ n, |γ n| ≤ 1) →
        ∀ p ∈ groupIndices H Z δ (Pascal.Prime.sourceModuli a R)
          (Pascal.Prime.sourceModuli a S) (Pascal.Prime.sourceModuli a T),
          groupError H Z δ (Pascal.Prime.sourceModuli a R)
            (Pascal.Prime.sourceModuli a S) (Pascal.Prime.sourceModuli a T) β γ
            (fun d => Pascal.Prime.rectangle a d M N B F) p ≤ (H:ℝ)/(log H)^(A+5)) →
      |∑ q ∈ Pascal.Prime.sourceModuli a Q, lam q * Pascal.Prime.rectangle a q M N B F| ≤
        (H:ℝ)/(log H)^A := by
  have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_removed_rectangles a (A+1) (K+1) hδ, eventually_group_cost,
    eventually_ge_atTop 1,
    hl.eventually_ge_atTop 2] with H hBad hGroup hH hL
  change 2 ≤ log (H:ℝ) at hL
  intro Z hZ₂ hZ M N hMN B F hB hF Q R S T hQ hR hS hT he lam hlam hblock
  let Q₀ := Pascal.Prime.sourceModuli a R
  let R₀ := Pascal.Prime.sourceModuli a S
  let S₀ := Pascal.Prime.sourceModuli a T
  let V := Q₀ ×ˢ (R₀ ×ˢ S₀)
  let G := fun d => Pascal.Prime.rectangle a d M N B F
  have hp : (1:ℝ) ≤ H := Nat.cast_le.mpr hH
  have hlog : 0 < log (H:ℝ) := by linarith
  have hQ' : Q ≤ H := hQ.trans ((Real.rpow_le_rpow_of_exponent_le hp
    (by norm_num : (5:ℝ)/8 ≤ 1)).trans_eq (Real.rpow_one _))
  have hR' : R ≤ Q := by
    rw [← he]
    exact (le_mul_of_one_le_right (zero_le_one.trans hR) hS).trans
      (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hR) (zero_le_one.trans hS)) hT)
  have hS' : S ≤ Q := by
    rw [← he]
    exact (le_mul_of_one_le_left (zero_le_one.trans hS) hR).trans
      (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hR) (zero_le_one.trans hS)) hT)
  have hT' : T ≤ Q := by
    rw [← he]
    exact le_mul_of_one_le_left (zero_le_one.trans hT)
      (one_le_mul_of_one_le_of_one_le hR hS)
  have cap {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : n ∈ Pascal.Prime.sourceModuli a x) :
      (n:ℝ) ≤ x :=
    (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hn).1).2).trans (Nat.floor_le (zero_le_one.trans hx))
  have capH {x : ℝ} (hx : x ≤ Q) (hx₁ : 1 ≤ x) {n : ℕ} (hn : n ∈ Pascal.Prime.sourceModuli a x) :
      n ≤ H := by exact_mod_cast (cap hx₁ hn).trans (hx.trans hQ')
  have hvp (p : ℕ×ℕ×ℕ) (hp' : p ∈ V) :
      1 ≤ tripleModulus p ∧ (tripleModulus p:ℝ) ≤ (H:ℝ)^(5/8:ℝ) := by
    have h := column_product_mem he hp'
    exact ⟨(mem_Icc.mp (mem_filter.mp h).1).1,(cap (hR.trans hR') h).trans hQ⟩
  have hR₀ (r : ℕ) (hr : r ∈ R₀) : 0 < r := (mem_Icc.mp (mem_filter.mp hr).1).1
  have hS₀ (s : ℕ) (hs : s ∈ S₀) : 0 < s := (mem_Icc.mp (mem_filter.mp hs).1).1
  obtain ⟨α,β,γ,hα,hβ,hγ,heLam⟩ := hlam
  let f (p : ℕ×ℕ×ℕ) := α p.1*β p.2.1*γ p.2.2
  have hf (p : ℕ×ℕ×ℕ) (_hp : p ∈ V) : |f p| ≤ 1 := by
    unfold f
    simp only [abs_mul]
    exact (mul_le_mul (mul_le_mul (hα _).1 (hβ _).1 (abs_nonneg _) zero_le_one)
      (hγ _).1 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have heWhole := triply_factorable_regroup a he (fun n hn => (hα n).2 (Or.inr hn))
    (fun n hn => (hβ n).2 (Or.inr hn)) (fun n hn => (hγ n).2 (Or.inr hn)) heLam G
  change |∑ q ∈ Pascal.Prime.sourceModuli a Q, lam q*G q| ≤ _
  rw [heWhole,← sum_sdiff (filter_subset _ _ : retained H Z δ V ⊆ V)]
  have hbad := hBad Z hZ V hvp f hf M N hMN B F hB hF
  have hGood : |∑ p ∈ retained H Z δ V, f p*G (tripleModulus p)| ≤ (H:ℝ)/(2*log H^A) := by
    rw [retained_block_sum H Z δ Q₀ R₀ S₀ hR₀ hS₀ α β γ G]
    have hqU (uv : ℕ×ℕ) (huv : uv ∈ smoothPairs H δ)
        (q : ℕ) (hq : q ∈ outerColumn uv.1 uv.2 Q₀) : q ≤ H*H := by
      have hqa := outerColumn_bound (fun q hq => Nat.cast_le.mpr (capH hR' hR hq)) hq
      have hUV := (small_parts_product_le hH huv).trans ((Real.rpow_le_rpow_of_exponent_le hp hδ₁).trans_eq
        (Real.rpow_one _))
      have hqb : (q:ℝ) ≤ (H:ℝ)*H := hqa.trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hUV (Nat.cast_nonneg _))
      exact_mod_cast hqb
    have hSec {x : ℝ} (hx : x ≤ Q) (hx₁ : 1 ≤ x) {u r : ℕ} (hu : 0 < u)
        (hr : r ∈ roughColumn Z u (Pascal.Prime.sourceModuli a x)) : r ≤ H*H := by
      have hn := (roughColumn_mem (fun _ hn => (mem_Icc.mp (mem_filter.mp hn).1).1) hr).1
      exact ((Nat.le_mul_of_pos_left r hu).trans (capH hx hx₁ hn)).trans (Nat.le_mul_of_pos_left H hH)
    have hb := grouped_blocks_bound (H := H) (δ := δ) (D := H*H) hZ₂ hR₀ hS₀ hqU
      (fun uv huv r hr => hSec hS' hS (mem_Icc.mp (mem_product.mp huv).1).1 hr)
      (fun uv huv s hs => hSec hT' hT (mem_Icc.mp (mem_product.mp huv).2).1 hs)
      (α := α) (β := β) (γ := γ) (G := G) (fun n => (hα n).1)
      (show 0 ≤ (H:ℝ)/(log H)^(A+5) by positivity)
      (hblock β γ (fun n => (hβ n).1) (fun n => (hγ n).1))
    refine hb.trans ?_
    let L := ((Nat.log 2 (H*H)+1:ℕ):ℝ)
    change L^3 * ((H:ℝ)/(log H)^(A+5)) ≤ _
    have hhalf : L^3/(log H)^5 ≤ (1:ℝ)/2 := by
      apply (div_le_iff₀ (pow_pos hlog _)).2
      change 2*L^3 ≤ (log H)^5 at hGroup
      linarith
    calc
      _ = ((H:ℝ)/(log H)^A)*(L^3/(log H)^5) := by rw [pow_add]; ring
      _ ≤ ((H:ℝ)/(log H)^A)*(1/2) := mul_le_mul_of_nonneg_left hhalf (by positivity)
      _ = _ := by ring
  have hbad' : |∑ p ∈ V \ retained H Z δ V, f p*G (tripleModulus p)| ≤ (H:ℝ)/(2*log H^A) := by
    exact hbad.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (mul_pos (by norm_num) (pow_pos hlog _)) (by
        rw [pow_succ,mul_comm 2]
        exact mul_le_mul_of_nonneg_left hL (by positivity)))
  refine (abs_add_le _ _).trans ((add_le_add hbad' hGood).trans_eq ?_)
  ring

end
end Pascal.Rough

end SingleGroupReduction

section SingleGroupWindows

open Finset Filter Real TwinSwitch.Disp
open scoped Classical

namespace Pascal.Rough

private theorem eventually_flex_windows (P : ℕ) {η δ σ : ℝ}
    (hη : 0 < η) (hδ : δ ≤ η/40) (hσ : σ ≤ η/12) :
    ∀ᶠ H : ℕ in atTop, ∀ (a Z M N : ℕ) (D U V W τ : ℝ), 0 ≤ τ →
      0 < N → (N:ℝ) ≤ (H:ℝ)^(3/8:ℝ) → (H:ℝ)/log H^P ≤ (M:ℝ)*N →
      D ≤ (H:ℝ)^(5/8-η) → U*V*W = D →
      U ≤ (H:ℝ)^(log N/log H-η/3) → V ≤ (H:ℝ)^(3/8-log N/log H+τ/2) →
      W ≤ (H:ℝ)^(1/4-τ-η/2) →
      ∀ p ∈ groupIndices H Z σ (Pascal.Prime.sourceModuli a U)
        (Pascal.Prime.sourceModuli a V) (Pascal.Prime.sourceModuli a W),
      ((2^p.1:ℕ):ℝ) ≤ (H:ℝ)^(log N/log H-η/4) ∧
      ((2^p.2.1:ℕ):ℝ) ≤ (H:ℝ)^(3/8-log N/log H+τ/2) ∧
      ((2^p.2.2:ℕ):ℝ) ≤ (H:ℝ)^(1/4-τ-η/2) ∧
      4*((2^p.2.1)*(2^p.2.2):ℕ) ≤ H ∧
      ((2^p.1:ℕ):ℝ)*(H:ℝ)^(η/4) ≤ N ∧
      ((2^p.1:ℕ):ℝ)*((2^p.2.1:ℕ):ℝ)*((2^p.2.2:ℕ):ℝ)*(H:ℝ)^(10*δ) ≤ M := by
  have hsmall := (tendsto_rpow_atTop (by norm_num : 0 < (1/4:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop (1:ℕ),hsmall.eventually_ge_atTop (4:ℝ),
    log_le_power (P:ℝ) (η/2) (by positivity)] with H hH hAbs hLog
  change 4 ≤ (H:ℝ)^(1/4:ℝ) at hAbs
  rw [Real.rpow_natCast] at hLog
  intro a Z M N D U V W τ hτ hN hNhi hNM hD he hU hV hW p hp
  have hx : (1:ℝ) < H := Nat.one_lt_cast.mpr hH
  have hx0 := zero_lt_one.trans hx
  let n := log (N:ℝ)/log (H:ℝ)
  let Q : ℕ := 2^p.1
  let R : ℕ := 2^p.2.1
  let S : ℕ := 2^p.2.2
  obtain ⟨hQ,hR,hS,hProd⟩ := group_scales hH.le he hp
  change (Q:ℝ) ≤ U*(H:ℝ)^σ at hQ
  change (R:ℝ) ≤ V at hR
  change (S:ℝ) ≤ W at hS
  change ((Q*R*S:ℕ):ℝ) ≤ D at hProd
  push_cast at hProd
  have hn : (H:ℝ)^n = N := short_exponent hH hN
  have hn0 : 0 ≤ n := (Real.rpow_le_rpow_left_iff hx).mp
    (by simpa only [Real.rpow_zero,hn] using (Nat.one_le_cast.mpr hN : (1:ℝ) ≤ N))
  have hQ' : (Q:ℝ) ≤ (H:ℝ)^(n-η/4) := by
    refine hQ.trans ((mul_le_mul_of_nonneg_right hU (by positivity)).trans ?_)
    rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
  have hR' := hR.trans hV
  have hS' := hS.trans hW
  change (Q:ℝ) ≤ (H:ℝ)^(n-η/4) ∧ (R:ℝ) ≤ (H:ℝ)^(3/8-n+τ/2) ∧ (S:ℝ) ≤ (H:ℝ)^(1/4-τ-η/2) ∧
    4*(R*S) ≤ H ∧ (Q:ℝ)*(H:ℝ)^(η/4) ≤ N ∧
    (Q:ℝ)*R*S*(H:ℝ)^(10*δ) ≤ M
  refine ⟨hQ',hR',hS',?_,?_,?_⟩
  · have hrs : (R:ℝ)*S ≤ (H:ℝ)^(3/4:ℝ) := by
      refine (mul_le_mul hR' hS' (Nat.cast_nonneg _) (by positivity)).trans ?_
      rw [← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
    have hrsh : 4*((R:ℝ)*S) ≤ H := by
      refine (mul_le_mul hAbs hrs (by positivity) (by positivity)).trans_eq ?_
      rw [← Real.rpow_add hx0,show (1/4:ℝ)+3/4 = 1 by norm_num,Real.rpow_one]
    exact_mod_cast hrsh
  · refine (mul_le_mul_of_nonneg_right hQ' (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hx0,show n-η/4+η/4 = n by ring]
    exact hn
  · apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hN)
    calc
      ((Q:ℝ)*R*S*(H:ℝ)^(10*δ))*N
          ≤ ((H:ℝ)^(5/8-η)*(H:ℝ)^(10*δ))*(H:ℝ)^(3/8:ℝ) := by
            gcongr
            exact hProd.trans hD
      _ ≤ (H:ℝ)^(1-η/2) := by
        rw [← Real.rpow_add hx0,← Real.rpow_add hx0]
        exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
      _ ≤ (H:ℝ)/log H^P := by
        apply (le_div_iff₀ (pow_pos (Real.log_pos hx) _)).2
        refine (mul_le_mul_of_nonneg_left hLog (by positivity)).trans_eq ?_
        rw [← Real.rpow_add hx0,show 1-η/2+η/2 = 1 by ring,Real.rpow_one]
      _ ≤ (M:ℝ)*N := hNM

end Pascal.Rough

end SingleGroupWindows

open Finset Filter Real TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical

namespace Pascal.Rough

noncomputable section

theorem single_of_flex
    (high : ∀ (a : ℕ) (η : ℝ) (P : ℕ), 1 ≤ a → 0 < η → η ≤ 1/10000 →
      ∃ ε δ : ℝ, 0 < ε ∧ ε ≤ 1/10000 ∧ 0 < δ ∧ FlexHighDyadic a η ε δ P) :
    Pascal.Prime.SingleTypeII := by
  intro a η A P ha hη hη₁
  obtain ⟨ε,D,hε,hε₁,hD,K₁,hHigh⟩ := high a η P ha hη hη₁
  let δ := min D (η/40)
  have hδ : 0 < δ := lt_min hD (by positivity)
  have hδD : δ ≤ D := min_le_left _ _
  have hδη : δ ≤ η/40 := min_le_right _ _
  obtain ⟨K₂,J₂,hCs⟩ := Pascal.rectangle_of_spectral (A+5) 1 2 ha
    (show 0 < η/4 by positivity) hδ
  obtain ⟨J₁,hLow⟩ := Pascal.Low.eventually_rectangles a (A+5) P 4 hε hε₁
  let K := max K₁ K₂
  let J := max J₁ J₂
  have hσ : 0 < δ/2 := by positivity
  have hσ₁ : δ/2 ≤ 1 := by linarith
  have hσ₂ : δ/2 ≤ η/12 := by linarith
  refine ⟨K,J,2,J,?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hHigh K (le_max_left ..),hCs K (le_max_right ..),hLow,
    eventually_choose_smooth_cut K,eventually_single_rectangles a A K hσ hσ₁,
    eventually_flex_windows P hη hδη hσ₂,eventually_gt_atTop (1:ℕ),
    hlog.eventually_ge_atTop (1:ℝ)] with H hHigh hCs hLow hZ hRed hWin hH hL
  intro M N F B Q lam hM hN hNlo hNhi hMN hNM hB hF hSW hQ hlam
  have hx : (1:ℝ) < H := Nat.one_lt_cast.mpr hH
  change 1 ≤ log (H:ℝ) at hL
  obtain ⟨U,V,W,τ,hU,hV,hW,he,hτ,hτ',hU',hV',hW',hcolumns⟩ := hlam
  obtain ⟨Z,hZ₂,hZ₁,hZhi⟩ := hZ
  have hQ' := hQ.trans (Real.rpow_le_rpow_of_exponent_le hx.le (show 5/8-η ≤ 5/8 by linarith))
  have hFshort : Pascal.ShortWeight H N K F :=
    ⟨fun n hn => (hF n hn).1,fun n hn => (hF n hn).2⟩
  have hSW₁ : Pascal.Prime.SW H N J₁ 2 J₁ F :=
    SW_mono hL (le_max_left ..) (le_max_left ..) hSW
  have hSW₂ : Pascal.Prime.SW H N J₂ 2 J₂ F :=
    SW_mono hL (le_max_right ..) (le_max_right ..) hSW
  refine hRed Z hZ₂ hZhi M N hMN B F hB hFshort.size Q U V W hQ' hU hV hW he lam hcolumns ?_
  intro β γ hβ hγ p hp
  let q₀ : ℕ := 2^p.1
  let r₀ : ℕ := 2^p.2.1
  let s₀ : ℕ := 2^p.2.2
  by_cases hCut : (H:ℝ)^(1/2-ε) ≤ ((8*q₀*r₀*s₀:ℕ):ℝ)
  swap
  · exact (groupError_le_cutoff a H Z (δ/2) Q U V W ((H:ℝ)^(1/2-ε))
      he (by omega) β γ (fun d => Pascal.Prime.rectangle a d M N B F) hβ hγ p
      (le_of_not_ge hCut)).trans (hLow M N B F hM hN hNlo hNhi hMN hNM hB hFshort.size hSW₁)
  obtain ⟨hq₀,hr₀,hs₀,ht₀,hη₀,hδ₀⟩ :=
    hWin a Z M N Q U V W τ hτ hN hNhi hNM hQ he hU' hV' hW' p hp
  let S₁ := Pascal.Prime.sourceModuli a U
  let S₂ := Pascal.Prime.sourceModuli a V
  let S₃ := Pascal.Prime.sourceModuli a W
  let I := groupPairs H Z (δ/2) S₁ S₂ S₃ p
  let mods := rowMods S₁ p.1
  let coeff := fun uv => rowCoeff Z uv p.2.1 p.2.2 S₂ S₃ β γ
  let ρ := fun uv : ℕ×ℕ => rowFactor Z uv.1 p.2.1 S₂ β
  let σ := fun uv : ℕ×ℕ => rowFactor Z uv.2 p.2.2 S₃ γ
  have hIp (uv : ℕ×ℕ) (huv : uv ∈ I) : 0 < uv.1 ∧ 0 < uv.2 := by
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp huv).1
    exact ⟨(mem_Icc.mp hu).1,(mem_Icc.mp hv).1⟩
  have hI : (I.card:ℝ) ≤ (H:ℝ)^(δ/2) :=
    groupPairs_card hH.le
  have hMods (uv : ℕ×ℕ) (huv : uv ∈ I) : mods uv ⊆ Icc q₀ (2*q₀) :=
    rowMods_in_window (hIp uv huv).1 (hIp uv huv).2 (fun _ hn => source_pos hn)
  have hQcop (uv : ℕ×ℕ) (huv : uv ∈ I) (q : ℕ) (hq : q ∈ mods uv) : q.Coprime a := by
    obtain ⟨hu,hv⟩ := groupPairs_coprime huv
    exact rowMods_coprime hu hv hq
  have hmult (q : ℕ) (hq : q ∈ Icc q₀ (2*q₀)) :
      ((I.filter (fun uv => q ∈ mods uv)).card:ℝ) ≤ (q.divisors.card:ℝ)^2 := by
    rw [← Nat.cast_pow]
    exact Nat.cast_le.mpr (groupPairs_multiplicity p
      (Nat.ne_of_gt ((Nat.two_pow_pos _).trans_le (mem_Icc.mp hq).1)))
  have hCoef (uv : ℕ×ℕ) (_huv : uv ∈ I) : Pascal.ColumnWeight H r₀ s₀ 1 K (coeff uv) :=
    rowCoeff_weight hZ₁ (fun _ hn => source_pos hn) (fun _ hn => source_pos hn) hβ hγ
  have hTcop (uv : ℕ×ℕ) (_huv : uv ∈ I) (t : ℕ) (_ht : t ∈ bulkT r₀ s₀)
      (h : coeff uv t ≠ 0) : t.Coprime a :=
    rowCoeff_coprime h
  change (∑ uv ∈ I,∑ q ∈ mods uv, ‖∑ t ∈ bulkT r₀ s₀,
    coeff uv t * (Pascal.Prime.rectangle a (q*t) M N B F:ℂ)‖) ≤ _
  refine hCs M N q₀ r₀ s₀ hM hN hMN (Nat.two_pow_pos _) (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    ht₀ hη₀ hδ₀ I mods hI hMods hQcop hmult coeff B F hCoef hTcop hB hFshort hSW₂ ?_
  intro uv huv
  have e : coeff uv = splitWeight r₀ s₀ (fun r s => (ρ uv r:ℂ)*(σ uv s:ℂ)) :=
    rowCoeff_eq_splitFactors
  have hSpectral := hHigh M N p.1 p.2.1 p.2.2 hM hN hNlo hNhi hMN hNM hq₀
    ⟨τ,hτ,hτ',hr₀,hs₀⟩ hCut ht₀
    (mods uv) (hMods uv huv) (hQcop uv huv) (ρ uv) (σ uv) F
    (rowFactor_column hZ₂ hβ) (rowFactor_column hZ₂ hγ)
  change Pascal.ColumnWeight H r₀ s₀ 1 K (splitWeight r₀ s₀ _) → _ at hSpectral
  rw [← e] at hSpectral
  refine (hSpectral (hCoef uv huv) (hTcop uv huv) hFshort).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx.le hδD) (Nat.cast_nonneg _)

end

end Pascal.Rough

namespace Pascal.Prime
open Finset Filter
open scoped Classical

/-- The split cost is paid once on each rectangle, using the one-split
estimate with the logarithmic exponent increased by L. -/
theorem flex_of_single (hs : SingleTypeII) (L : ℕ) : FlexTypeII L := by
  intro a η A P ha hη hη₁
  obtain ⟨K,U,G,J,hrect⟩ := hs a η (A+L) P ha hη hη₁
  refine ⟨K,U,G,J,?_⟩
  filter_upwards [hrect, eventually_gt_atTop (1:ℕ)] with H hrect hH
  intro M N F B Q lam hM hN hNlo hNhi hMN hNM hB hF hSW hQ hlam
  have hl : 0 < Real.log (H:ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hH)
  refine (hlam.cost N hNlo hNhi a (fun q => rectangle a q M N B F)
    ((H:ℝ) / Real.log H ^ (A+L)) (by positivity) ?_).trans_eq ?_
  · intro D f hD hf
    exact hrect M N F B D f hM hN hNlo hNhi hMN hNM hB hF hSW (hD.trans hQ) hf
  · rw [pow_add]
    field_simp

end Pascal.Prime

end PsSingleScope
