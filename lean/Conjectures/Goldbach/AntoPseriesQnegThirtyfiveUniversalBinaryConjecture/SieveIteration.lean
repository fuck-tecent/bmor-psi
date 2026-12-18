import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SieveDimension
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SieveLedger

/-! SPDX-License-Identifier: Apache-2.0
Adapted from Disc47 (Scope, Iteration, Prices, Mesh). The recursion here
uses the unweighted sum of the absolute errors at each sieve level. -/
open Finset Filter Topology Real Mine41
open scoped Classical
noncomputable section
namespace Disc35
namespace Sieve
open Prices

def Covers (f : Idl → ℝ) (σ r b B : ℝ) : Prop :=
  ∀ ⦃M⦄, 0 < M → ∀ ⦃s⦄, s ⊆ primeBand B M → ∀ ⦃y t : ℝ⦄, 0 ≤ y → r*M ≤ t →
    ∀ (a : Weight R) (m : Idl → R → Prop), Control a m f ell s y t σ b

/- The sieve is closed by simultaneous induction on mesh size plus
cardinality. The two estimates for complementary signs may depend on
each other. Shrinking the band saves one unit of length. Taking a
branch instead removes at least one element of the finite set. -/

def Works (f : Idl → ℝ) (B : ℝ) (N : ℕ) (σ r b : ℝ) : Prop :=
  ∀ ⦃M : ℝ⦄, 0 < M → ∀ ⦃s⦄, s ⊆ primeBand B M → M + s.card ≤ N →
  ∀ ⦃y t : ℝ⦄, 0 ≤ y → r*M ≤ t → ∀ (a : Weight R) (m : Idl → R → Prop),
    Control a m f ell s y t σ b

variable {f : Idl → ℝ} {k N : ℕ} {B M σ r r' b b' c α : ℝ}

theorem start (f : Idl → ℝ) (B σ r b : ℝ) : Works f B 0 σ r b := by
  intro M hm s _ hs
  simp only [Nat.cast_zero] at hs
  linarith [Nat.cast_nonneg (α:=ℝ) s.card]

theorem Works.weaken (h : Dimension f k) (hb : 2 ≤ B)
    (hr : r' ≤ r) (he : b' ≤ b) (hh : Works f B N σ r' b') :
    Works f B N σ r b := by
  intro M hm s hs hn y t hy ht a m
  exact (hh hm hs hn hy ((mul_le_mul_of_nonneg_right hr hm.le).trans ht) a m).enlarge
    hy ((h.regular hb _).sub hs) he

theorem bottom (_h : Dimension f k) (_hB : 2 ≤ B) (N : ℕ) (r : ℝ) :
    Works f B N (-1) r 1 := by
  intro M _ s hs _ y t _ _ a m
  have hn := a.nonneg (safe m s)
  change 0 ≤ screened a m s at hn
  unfold Control
  linarith [cap_nonneg a m f ell s y t]

theorem cover_all (hh : ∀ N, Works f B N σ r b) : Covers f σ r b B := by
  intro M hm s hs
  exact hh ⌈M+s.card⌉₊ hm hs (Nat.le_ceil _)

def Rate (f : Idl → ℝ) (B α b c b' : ℝ) : Prop :=
  ∀ M > B, 2 ≤ α*M ∧ α*M+1 ≤ M ∧
    (V f (primeBand (α*M) M))⁻¹ * (b+c) ≤ b'+c

theorem rate_eventual (h : Dimension f k) (ha : 0 < α) (ha' : α < 1)
    (ht : (1/α)^k * (b+c) < b'+c) :
    ∀ᶠ B in atTop, Rate f B α b c b' := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (((h.ratio ha ha'.le).mul_const (b+c)).eventually_lt_const ht)
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (2/α),
      eventually_ge_atTop (1/(1-α))] with B h₁ h₂ h₃ M hm
  have hx := (div_le_iff₀ ha).mp (h₂.trans hm.le)
  have hy := (div_le_iff₀ (sub_pos.mpr ha')).mp (h₃.trans hm.le)
  exact ⟨by linarith,by linarith,(hT M (h₁.trans hm.le)).le⟩

theorem Rate.scale (h : Rate f B α b c b') {w : ℝ} (hw : 0 ≤ w) :
    Rate f B α (b*w) (c*w) (b'*w) := by
  intro M hm
  obtain ⟨h₁,h₂,h₃⟩ := h M hm
  refine ⟨h₁,h₂,?_⟩
  rw [← add_mul,← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₃ hw

end Sieve
open Sieve
variable {f : Idl → ℝ} {k N : ℕ} {B σ r r' b b' c α : ℝ}

theorem iterate_cover (h : Dimension f k) (hB : 2 ≤ B) (hσ : |σ| ≤ 1)
    (hr : 0 ≤ r) (ha : r'*α ≤ r) (hb : 0 ≤ b+c) (hb' : 0 ≤ b')
    (hρ : Rate f B α b c b') (hs₁ : Works f B N σ r' b)
    (hs₂ : Works f B N (-σ) (r-1) c) : Works f B (N+1) σ r b' := by
  intro M hm s hs hn y t hy ht a m
  by_cases hh : M ≤ B
  · rw [band_empty hh,subset_empty] at hs
    rw [hs]
    exact empty a m f ell hy ((mul_nonneg hr hm.le).trans ht) hσ hb'
  obtain ⟨hm',hn',hρ'⟩ := hρ M (lt_of_not_ge hh)
  have hv := (h.regular hB M).sub hs
  have h₁ : α*M + ((s ∩ primeBand B (α*M)).card:ℝ) ≤ N := by
    have hc := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card
      (inter_subset_left : s ∩ primeBand B (α*M) ⊆ s))
    push_cast at hn
    linarith
  have h₂ : r'*(α*M) ≤ t := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ha hm.le).trans ht
  refine ledger_apply hv hy inter_subset_left (hs₁ (by linarith) inter_subset_right h₁ hy h₂ a m)
    ?_ (shrink_ratio h hB hm' hs le_rfl) hb hρ'
  intro i hi e he hn'
  have hcard : e.card < s.card := card_lt_card ⟨he,fun h' => hn' (h' hi)⟩
  have hx : (e.card:ℝ)+1 ≤ s.card := by exact_mod_cast hcard
  push_cast at hn
  exact hs₂ hm (he.trans hs) (by linarith) (mul_nonneg hy (hv i hi).1)
    (by linarith [(mem_primeBand.mp (hs hi)).2.2]) _ _

end Disc35
end
