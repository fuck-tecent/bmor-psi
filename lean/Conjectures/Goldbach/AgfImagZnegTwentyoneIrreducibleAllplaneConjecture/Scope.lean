import Mathlib
import Conjectures.Goldbach.AgfImagZnegTwentyoneIrreducibleAllplaneConjecture.Balance
import Conjectures.Goldbach.AgfImagZnegTwentyoneIrreducibleAllplaneConjecture.Bins

-- Adapted for the field of discriminant -84 from andrewli06, ed5f9ad1f, Scope.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred21

namespace Sieve

open Mine41 Real Residues

variable {f : Idl → ℝ} {k : ℕ} {B M L : ℝ} {s d : Finset Idl}

variable {P : ℕ → ℕ} {σ b c t y r : ℝ} {a : Weight R} {m : Idl → R → Prop}


def Covers (f : Idl → ℝ) (σ r b B : ℝ) : Prop :=
  ∀ ⦃M⦄, 0 < M → ∀ ⦃s⦄, s ⊆ band B M → ∀ ⦃y t : ℝ⦄, 0 ≤ y → r*M ≤ t →
    ∀ (a : Weight R) (m : Idl → R → Prop), Control a m f ell s y t σ b

def Bound (f : Idl → ℝ) (σ r b : ℝ) := ∀ᶠ B in atTop, Covers f σ r b B

theorem switch_set (hs : s ⊆ band B M) {M' : ℝ} :
    s \ (s ∩ band B M') ⊆ band M' M := by
  intro p hp
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  obtain ⟨h₁,h₂,h₃⟩ := mem_band.mp (hs hp)
  exact mem_band.mpr ⟨h₁,lt_of_not_ge (fun h =>
    hn (mem_inter.mpr ⟨hp,mem_band.mpr ⟨h₁,h₂,h⟩⟩)),h₃⟩

theorem shrink_ratio (h : Dimension f k) {M' ρ : ℝ} (hb : 2 ≤ B) (hm : 2 ≤ M')
    (hs : s ⊆ band B M) (hr : (V f (band M' M))⁻¹ ≤ ρ) :
    V f (s ∩ band B M') ≤ V f s * ρ := by
  have hv := ((h.regular hb M).sub hs).V_pos
  apply le_trans _ (mul_le_mul_of_nonneg_left hr hv.le)
  rw [← div_eq_mul_inv,le_div_iff₀ (h.regular hm M).V_pos]
  have hp : 0 < V f (s ∩ band B M') := ((h.regular hb M).sub (inter_subset_left.trans hs)).V_pos
  have he : V f (s \ (s ∩ band B M')) * V f (s ∩ band B M') = V f s :=
    prod_sdiff inter_subset_left
  exact (mul_le_mul_of_nonneg_left ((h.regular hm M).V_le (switch_set hs)) hp.le).trans_eq
    ((mul_comm ..).trans he)

theorem base_upper (h : Dimension f k) (v : Valid f P)
    (hr : 0 ≤ r) (hb : 0 ≤ b) (n : ℕ) (hn : n ≤ 4000)
    (hx : ((n:ℝ)+39)*2 ≤ 615*r) (hP : 1 ≤ probLow P n * (1+b)) : Bound f 1 r b := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp v
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (2:ℝ)]
    with B h₁ h₂ M hm s hs y t hy ht a m
  have ht₀ := (mul_nonneg hr hm.le).trans ht
  by_cases hM : M ≤ B
  · rw [band_empty hM,subset_empty] at hs
    rw [hs]
    exact empty a m f ell hy ht₀ (by norm_num) hb
  have hs₂ := hs.trans (band_subset h₂ le_rfl)
  refine upper ((h.regular h₂ M).sub hs) (fun p hp => weights_nn B M _ (hs hp)) hy
    (u:=t/2) (by positivity) (by linarith) (hP.trans ?_)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_trans _ (cdf_sub (h.regular le_rfl M) (weights_nn 2 M) hs₂ (t/2))
  exact hT M (by linarith) n hn (t/2) (by linarith [mul_le_mul_of_nonneg_right hx hm.le])

theorem trivial_lower (h : Dimension f k) (_hr : 0 ≤ r) (hb : 1 ≤ b) :
    Bound f (-1) r b := by
  filter_upwards [eventually_ge_atTop (2:ℝ)] with B hB M hm s hs y t hy ht a m
  have hn := a.nonneg (fun x => bit (safe m s x)) (fun _ => bit_nonneg _)
  change 0 ≤ screened a m s at hn
  have hv := ((h.regular hB M).sub hs).V_pos
  have hc := cap_nonneg a m f ell s y t
  unfold Control
  linarith [le_mul_of_one_le_right (mul_nonneg hy hv.le) hb]

theorem via_step (h : Dimension f k) {b' : ℝ} (hσ : |σ| ≤ 1) (hr : 1 ≤ r)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hu : 0 ≤ b')
    (h' : Bound f σ (r+1/50) b) (hchild : Bound f (-σ) (r-1) c)
    (hlt : ((r+1/50)/r)^k * (b+c) < b'+c) : Bound f σ r b' := by
  let α := r/(r+1/50)
  have hr₀ : 0 < r := by linarith
  have hr₁ : 0 < r+1/50 := by linarith
  have ha : 0 < α := by unfold α; positivity
  have ha' : α ≤ 1 := (div_le_one hr₁).mpr (by linarith)
  have he : 1/α = (r+1/50)/r := by unfold α;field_simp
  have ht := (h.ratio ha ha').mul_const (b+c)
  rw [he] at ht
  obtain ⟨T,hT⟩ := eventually_atTop.mp (ht.eventually_lt_const hlt)
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (2:ℝ),h',hchild,
      (tendsto_id.const_mul_atTop ha).eventually (eventually_ge_atTop (2:ℝ))]
    with B h₀ hB hC hD hA M hm s hs y t hy hy' a m
  by_cases hM : M ≤ B
  · rw [band_empty hM,subset_empty] at hs
    rw [hs]
    exact empty a m f ell hy ((mul_pos hr₀ hm).le.trans hy') hσ hu
  have hm' : 2 ≤ α*M := le_trans hA (mul_le_mul_of_nonneg_left (le_of_not_ge hM) ha.le)
  have hv := (h.regular hB M).sub hs
  have hh : (r+1/50)*(α*M) ≤ t := by unfold α;field_simp;exact hy'
  refine step hv hy inter_subset_left (hC (by positivity) inter_subset_right hy hh a m) ?_
    (shrink_ratio h hB hm' hs le_rfl) (add_nonneg hb hc) (hT M (by linarith)).le
  intro i hi e he _
  exact hD hm (he.trans hs) (mul_nonneg hy (hv i hi).1)
    (by linarith [(mem_band.mp (hs hi)).2.2]) _ _

end Sieve
end Irred21
