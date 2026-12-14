import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutLabels
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.Levels

/-! A stopped even initial segment is tested with one extra copy of its smallest label.
All tests depend on the multiset of dyadic labels alone. -/
noncomputable section
namespace Wang2.Sort

def fits (s : Multiset ℝ) (A B h K : ℝ) : Prop :=
  ∃ l a b c : Multiset ℝ, s = l + a + b + c ∧ l.sum ≤ A ∧
    a.sum + b.sum + c.sum ≤ B ∧ b.sum + 2 * c.sum ≤ K ∧
    h ≤ b.sum + 2 * c.sum + 2 * (B - (a.sum + b.sum + c.sum))

def guard (Θ : ℝ) (s : Multiset ℝ) : Prop :=
  ∀ t ∈ s, (∀ x ∈ s, t ≤ x) →
    2 * (Θ + 2/100000 - s.sum - 2*t) < t - ((249745/100000-4*Θ) - (2*Θ-1+2/10000)) →
    ∀ ν : ℝ, 24/1000 ≤ ν → ν ≤ 4175/10000 →
      fits (t ::ₘ s) (ν-3/100000) (Θ+2/100000-(ν-3/100000))
        (2*Θ-1+2/10000) (249745/100000-4*Θ)

end Wang2.Sort
end
