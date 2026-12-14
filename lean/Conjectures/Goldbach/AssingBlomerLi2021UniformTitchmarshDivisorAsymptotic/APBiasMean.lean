import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APBiasSum

/-! Transpose the two sums over admissible moduli and dominate by the absolute full-period mean. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Filter
namespace Bias


open TDAP.Complete.Frame
variable {x M N Q c b n m q w : ℕ} {a : ℤ} {S r : ℝ}

def active (Q c b n : ℕ) (a : ℤ) : Finset ℕ :=
  (Icc Q (2*Q)).filter fun q => n.Coprime q ∧ q ≡ b [MOD c] ∧ q.Coprime a.natAbs

theorem unit_sets (Q c b n m : ℕ) (a : ℤ) :
    Frame.units Q c b n m a = active Q c b n a ×ˢ active Q c b m a := by
  ext u
  simp only [Frame.units,active,mem_filter,mem_product]
  tauto

private theorem swap_ineq {A : Finset ℕ} (hA : A ⊆ Icc 1 N)
    {F : ℕ → ℕ → ℝ} (hF : ∀ n q, 0 ≤ F n q) :
    (∑ n ∈ A, ∑ q ∈ active Q c b n a, F n q) ≤
    ∑ q ∈ (Icc Q (2*Q)).filter (fun q => q.Coprime a.natAbs),
    ∑ n ∈ (Icc 1 N).filter (fun n => n.Coprime q), F n q := by
  let R := (Icc Q (2*Q)).filter (fun q => q.Coprime a.natAbs)
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ∑ q ∈ R with n.Coprime q, F n q := by
      refine le_trans (sum_le_sum fun n _ => ?_)
        (sum_le_sum_of_subset_of_nonneg hA fun n _ _ => sum_nonneg fun q _ => hF n q)
      apply sum_le_sum_of_subset_of_nonneg _ (fun q _ _ => hF n q)
      intro q hq
      obtain ⟨hq,hn,-,ha⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hq,ha⟩,hn⟩
    _ = _ := by
      simp only [sum_filter,R]
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      by_cases h : q.Coprime a.natAbs <;> simp [h]

def average (z : ℕ) (a : ℤ) (n m q w : ℕ) : ℝ :=
  (∑ l ∈ range (q.lcm w), ker z a q (l*n) * ker z a w (l*m)) / ((q.lcm w):ℝ)

def mass (z Q c b n m : ℕ) (a : ℤ) : ℝ :=
  ∑ u ∈ Frame.units Q c b n m a, |average z a n m u.1 u.2|

theorem mass_nonneg : 0 ≤ mass x Q c b n m a :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem mass_sum : ∀ᶠ x : ℕ in atTop, ∀ {M N Q c b : ℕ} {a : ℤ},
    Pad x M N Q c b a → ∀ {A : Finset ℕ}, (∀ n ∈ A, Short N c a n) →
    (∑ n ∈ A, ∑ m ∈ A, mass (Z x) Q c b n m a) ≤ (N:ℝ)^2 / L x^9000 := by
  filter_upwards [MeanSum.mean_sum] with x hx
  intro M N Q c b a p A hA
  have ha : A ⊆ Icc 1 N := fun n hn => mem_Icc.mpr
    ⟨le_trans (by decide) (p.nlarge (hA n hn)),(hA n hn).hi⟩
  refine le_trans ?_ (hx a M N Q p.box p.near)
  simp only [mass,unit_sets,sum_product]
  let F := fun n q => ∑ m ∈ A, ∑ w ∈ active Q c b m a, |average (Z x) a n m q w|
  have hF : ∀ n q, 0 ≤ F n q := fun _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  refine le_trans (le_of_eq (sum_congr rfl fun n _ => sum_comm)) ?_
  refine le_trans (swap_ineq (Q:=Q) (c:=c) (b:=b) (a:=a) ha hF) ?_
  refine sum_le_sum fun q _ => ?_
  rw [sum_comm (s:=(Icc Q (2*Q)).filter (fun w => w.Coprime a.natAbs))]
  exact sum_le_sum fun n _ => swap_ineq (Q:=Q) (c:=c) (b:=b) (a:=a) ha
    (F:=fun m w => |average (Z x) a n m q w|) (fun _ _ => abs_nonneg _)

end Bias

end TDAP.Complete
end
