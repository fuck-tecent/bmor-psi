import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.PowerTable
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.EtaCheck
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Single

/-!
A row of the finite oscillation certificate.

The integer checks establish both eta evaluations, using a shorter second
sum at a coarser scale. The final two endpoint checks allow disjoint
intervals to be assembled without making any assumptions about the
spacing, ordering or simplicity of zeta zeros.
-/
namespace CesOsc
open Fixed

namespace PowerTable

variable {k : ℕ} (p : PowerTable k)

def rangeCheck (n b m : ℕ) : Bool :=
  decide (1 ≤ n ∧ n ≤ p.size ∧ m ≤ 1601 * S k ∧ 227 * m ≤ (100 * b) * S k)

theorem rangeCheck_spec {n b m : ℕ} (h : p.rangeCheck n b m = true) :
    1 ≤ n ∧ n ≤ p.size ∧ (m : ℝ) / S k ≤ 1601 ∧
    227 * ((m : ℝ) / S k) ≤ 100 * (b : ℝ) := by
  obtain ⟨hn, hn', hm, hb⟩ := of_decide_eq_true h
  refine ⟨hn, hn', (div_le_iff₀ (cast_S_pos k)).mpr ?_, ?_⟩
  · exact_mod_cast hm
  · rw [← mul_div_assoc, div_le_iff₀ (cast_S_pos k)]
    exact_mod_cast hb

def small (n b m : ℕ) : Bool :=
  p.rangeCheck n b m && EtaCheck.upper n k b (p.powers m)

def large (n b m : ℕ) : Bool :=
  p.rangeCheck n b m && EtaCheck.lower n k b (p.powers m)

theorem small_sound (hp : p.Valid) {n b m : ℕ} (h : p.small n b m = true) :
    ‖ZetaApprox.eta (rho ((m : ℝ) / S k))‖ ≤ (2 : ℝ)^320 / S k := by
  obtain ⟨hr, he⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hn, hs, hm, hb⟩ := p.rangeCheck_spec hr
  exact EtaCheck.upper_sound hp.1 hn (hs.trans hp.2.1) (by positivity) hm hb
    (p.bound hp hn hs hm) he

theorem large_sound (hp : p.Valid) {n b m : ℕ} (h : p.large n b m = true) :
    1 / (2 : ℝ)^65 ≤ ‖ZetaApprox.eta (rho ((m : ℝ) / S k))‖ := by
  obtain ⟨hr, he⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hn, hs, hm, hb⟩ := p.rangeCheck_spec hr
  exact EtaCheck.lower_sound hp.1 hn (hs.trans hp.2.1) (by positivity) hm hb
    (p.bound hp hn hs hm) he

end PowerTable

namespace Sample

variable {k : ℕ} (p : PowerTable k) (q : PowerTable 512)

def test (T m l R L n j b lo hi : ℕ) : Bool :=
  decide (lo = (m >>> (k - 20)) - 1 ∧ hi = (m >>> (k - 20)) + 2) &&
    singleCheck k T m l R L && p.small n b m && q.large j b (lowHeight k m)

theorem sound (hp : p.Valid) (hq : q.Valid) {T m l R L n j b lo hi : ℕ}
    (ht : test p q T m l R L n j b lo hi = true) (hRH : RiemannHypothesis) :
    Tally T lo hi L := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨rfl, rfl⟩, h₁⟩, h₂⟩, h₃⟩ := ht
  exact tally_of_single hRH h₁ (p.small_sound hp h₂) (q.large_sound hq h₃)

end Sample

end CesOsc
