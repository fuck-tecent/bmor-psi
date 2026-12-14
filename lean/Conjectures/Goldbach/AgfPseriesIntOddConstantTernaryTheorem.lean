import Mathlib
import Conjectures.Goldbach.EstermannAlmostAllPolylog

open Finset Filter PowerSeries
namespace TernaryConstants

def holes (X : ℕ) :=
  (range (X+1)).filter fun m => 4 ≤ m ∧ Even m ∧
    ((range (m+1)).filter fun p => p.Prime ∧ (m-p).Prime).card = 0

lemma signedNat (n : ℕ) (ho : Odd n)
    (bound : ∃ M : ℕ, ∀ X : ℕ, M ≤ X →
      ((holes X).card : ℝ) ≤ (X : ℝ) * (Real.log X) ^ (-(2:ℝ))) :
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a+b = n+c := by
  obtain ⟨M,hM⟩ := bound
  obtain ⟨N,hN,hlog⟩ := ((eventually_ge_atTop (M+n+4)).and
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop 12))).exists
  change 12 ≤ Real.log N at hlog
  have hpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < Real.log N := by linarith
  have hl' : Real.log N ≤ Real.log (↑(2*N : ℕ)) :=
    Real.log_le_log hpos (by exact_mod_cast (show N ≤ 2*N by omega))
  have hl2 := hl.trans_le hl'
  have he := hM (2*N) (by omega)
  rw [Real.rpow_neg (by linarith), Real.rpow_two, ← div_eq_mul_inv] at he
  have he' : (↑(holes (2*N)).card : ℝ) * (Real.log N)^2 ≤ 2*(N:ℝ) := by
    have t := (le_div_iff₀ (by positivity : 0 < Real.log (↑(2*N : ℕ)) ^ 2)).mp he
    push_cast at t hl'
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hl' 2)
      (Nat.cast_nonneg _)) t
  have hp := Chebyshev.pi_ge_of_four_le (show 4 ≤ N by omega)
  have hp' := (div_le_iff₀ hl).mp hp
  have hc : 2 * (holes (2*N)).card < Nat.primeCounting N := by
    suffices h : 2 * ((holes (2*N)).card : ℝ) < Nat.primeCounting N by exact_mod_cast h
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (Real.log N)^2 by positivity)
    have h6 : 4 < Real.log 2 * Real.log N := by
      nlinarith [Real.log_two_gt_d9]
    nlinarith only [he', mul_le_mul_of_nonneg_right hp' hl.le, mul_lt_mul_of_pos_left h6 hpos]
  let P := (range (N+1)).filter Nat.Prime
  have hP : Nat.primeCounting N = P.card := by
    simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, P]
  rw [hP] at hc
  have htwo : 2 ≤ P.card := by
    have hs : ({2,3} : Finset ℕ) ⊆ P := by
      intro x hx
      simp at hx
      rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨mem_range.mpr (by omega),by decide⟩
    simpa using card_le_card hs
  have hex : ∃ c ∈ P.erase 2, n+c ∉ holes (2*N) := by
    by_contra! h
    have hle := card_le_card_of_injOn (fun c => n+c)
      (show Set.MapsTo (fun c => n+c) ↑(P.erase 2) ↑(holes (2*N)) from fun c h' => h c h')
      (fun _ _ _ _ heq => Nat.add_left_cancel heq)
    have := card_erase_of_mem (show 2 ∈ P from mem_filter.mpr
      ⟨mem_range.mpr (by omega), Nat.prime_two⟩)
    omega
  obtain ⟨c,hc',hne⟩ := hex
  obtain ⟨hc2,hcP⟩ := mem_erase.mp hc'
  obtain ⟨hcN,hcp⟩ := mem_filter.mp hcP
  have hcn := mem_range.mp hcN
  have hcl := hcp.two_le
  have hno := Nat.odd_iff.mp ho
  have hco := hcp.odd_of_ne_two hc2
  have hrep : 0 < ((range (n+c+1)).filter fun p => p.Prime ∧ (n+c-p).Prime).card := by
    by_contra! hz
    apply hne
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,ho.add_odd hco,by omega⟩
  obtain ⟨a,ha⟩ := card_pos.mp hrep
  obtain ⟨ha',hap,hbp⟩ := mem_filter.mp ha
  exact ⟨a,n+c-a,c,hap,hbp,hcp,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp ha'))⟩

lemma series_irred {f : PowerSeries ℤ} (h : Prime (constantCoeff f)) : Irreducible f := by
  refine ⟨fun hu => h.not_isUnit (isUnit_iff_constantCoeff.mp hu), ?_⟩
  intro a b hab
  rw [hab, map_mul] at h
  exact (h.irreducible.isUnit_or_isUnit rfl).imp
    isUnit_iff_constantCoeff.mpr isUnit_iff_constantCoeff.mpr

lemma finish (f : PowerSeries ℤ) (ho : Odd (coeff 0 f))
    (bound : ∃ M : ℕ, ∀ X : ℕ, M ≤ X →
      ((holes X).card : ℝ) ≤ (X : ℝ) * (Real.log X) ^ (-(2:ℝ))) :
    ∃ a b c : PowerSeries ℤ, Irreducible a ∧ Irreducible b ∧ Irreducible c ∧ a+b+c=f := by
  rw [coeff_zero_eq_constantCoeff] at ho
  let z := constantCoeff f
  have ho' : Odd z.natAbs := by
    change Odd z at ho
    rw [Nat.odd_iff]
    obtain ⟨k,hk⟩ := ho
    omega
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := signedNat z.natAbs ho' bound
  have ht : ∃ x y w : ℤ, Prime x ∧ Prime y ∧ Prime w ∧ x+y+w = z := by
    simp only [Int.prime_iff_natAbs_prime]
    by_cases hz : 0 ≤ z
    · exact ⟨a,b,-(c:ℤ),by simpa,by simpa,by simpa,by omega⟩
    · exact ⟨-(a:ℤ),-(b:ℤ),c,by simpa,by simpa,by simpa,by omega⟩
  obtain ⟨x,y,w,hx,hy,hw,hxyz⟩ := ht
  refine ⟨f - C w - C y, C y, C w, series_irred ?_, series_irred ?_, series_irred ?_,
    by abel⟩
  · rw [map_sub, map_sub, constantCoeff_C, constantCoeff_C, ← show x+y+w = constantCoeff f from hxyz,
      (add_sub_cancel_right), add_sub_cancel_right]
    exact hx
  · simpa using hy
  · simpa using hw
end TernaryConstants

theorem Conjectures.Goldbach.AgfPseriesIntOddConstantTernaryTheorem : (by
  classical
  exact ∀ f : PowerSeries ℤ,
    Odd (PowerSeries.coeff 0 f) →
    ∃ g₁ g₂ g₃ : PowerSeries ℤ,
      Irreducible g₁ ∧ Irreducible g₂ ∧ Irreducible g₃ ∧ g₁ + g₂ + g₃ = f) := by
  intro f ho
  exact TernaryConstants.finish f ho (Conjectures.Goldbach.EstermannAlmostAllPolylog.1 2 (by norm_num))
