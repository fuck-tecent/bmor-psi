import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.SieveNorm
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.SievePoly
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.BandFourier

/-! The sieve majorant on positive integers between one fifth and twice the scale.
It has an exact constant coefficient and a bound which is linear in the logarithm. -/

noncomputable section
namespace ShortAP
open Finset Filter
namespace Sieve
variable {X d j : ℕ} {x : ℤ}

private theorem count_le (hX : 26 ≤ X) (hl : (X:ℤ) ≤ 5*x) (hu : x ≤ 2*(X:ℤ)) :
    bandCount (ps X d j) x ≤ bandM j := by
  let s := (ps X d j).filter (fun p : ℕ => (p:ℤ) ∣ x)
  have hn : 0 < x.toNat := by omega
  have hdiv : s ⊆ x.toNat.primeFactors := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨ps_prime X d j p hp,
      Int.natCast_dvd_natCast.mp (by rwa [Int.toNat_of_nonneg (by omega)]),hn.ne'⟩
  have hs : ∏ p ∈ s, p ≤ 2 * X :=
    (Nat.le_of_dvd hn ((prod_dvd_prod_of_subset _ _ (fun p => p) hdiv).trans
      (Nat.prod_primeFactors_dvd _))).trans (by omega)
  have hp : rad X (j+1) ^ s.card ≤ 2*(X:ℝ) := by
    calc
      _ = ∏ _p ∈ s, rad X (j+1) := (prod_const _).symm
      _ ≤ ∏ p ∈ s, (p:ℝ) := prod_le_prod₀ (fun _ _ => rad_nn _ _)
        (fun _ hp => (ps_lower (mem_filter.mp hp).1).le)
      _ ≤ _ := by rw [← Nat.cast_prod]; exact_mod_cast hs
  have hm : rad X (j+1) ^ bandM j = (X:ℝ)^2 := by
    rw [bandM,show 62+j = (60+(j+1))+1 by omega,pow_succ,pow_mul,rad_pow]
  change s.card ≤ _
  by_contra! he
  have h := (pow_le_pow_right₀ (rad_ge (by omega : 1 ≤ X) (j+1)) he.le).trans hp
  rw [hm] at h
  have h26 : (26:ℝ) ≤ X := by exact_mod_cast hX
  nlinarith

private theorem count_prime (hX : 26 ≤ X) (hl : (X:ℤ) ≤ 5*x) (hp : x.toNat.Prime) :
    bandCount (ps X d j) x = 0 := by
  rw [bandCount,card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro p h
  obtain ⟨h,dv⟩ := mem_filter.mp h
  have hpe : p = x.toNat := (Nat.prime_dvd_prime_iff_eq (ps_prime X d j p h) hp).mp
    (Int.natCast_dvd_natCast.mp (by rwa [Int.toNat_of_nonneg (by omega)]))
  have hsq : (p:ℝ)^2 ≤ X := calc
    _ ≤ rad X j ^ 2 := pow_le_pow_left₀ (by positivity) (ps_upper h) _
    _ ≤ rad X j ^ (2^(60+j):ℕ) :=
      pow_le_pow_right₀ (rad_ge (by omega : 1 ≤ X) j) (le_self_pow₀ (by decide) (by omega))
    _ = _ := rad_pow X j
  have hh : p^2 ≤ X := by exact_mod_cast hsq
  have h6 : 6 ≤ p := by omega
  have hxl : X ≤ 5*p := by omega
  nlinarith

def majorant (X : ℕ) (x : ℤ) : ℝ :=
  ∏ j ∈ range X, bandU j (bandCount (ps X (D X) j) x) / bandMu j (ps X (D X) j)

theorem poly_majorant (hX : 1 ≤ X) (hd : 2 ≤ D X) :
    FixedCluster.Poly (D X) ⌊(X:ℝ)^(1/100000 : ℝ)⌋₊ {0} 2000000 0 (majorant X) :=
  bands_poly hX
    (fun j x => bandU j (bandCount (ps X (D X) j) x) / bandMu j (ps X (D X) j))
    bandDeg (bandDeg_sum X)
    (fun j => band_expansion _ _ (ps_prime X _ _) (ps_dens hX hd j))

theorem majorant_bounds (hX : 26 ≤ X) (hd : 2 ≤ D X) (hl : (X:ℤ) ≤ 5*x)
    (hu : x ≤ 2*(X:ℤ)) :
    0 ≤ f X x ∧ f X x ≤ majorant X x ∧ majorant X x ≤ 40 * (L X : ℝ) := by
  have h1 : 1 ≤ X := by omega
  have h2 : 2 ≤ X := by omega
  have hL : 1 ≤ L X := Nat.le_log_of_pow_le (by decide) (by simpa using h2)
  have hDX : D X ≤ X := (FixedCluster.cut_le_log hL).trans
    ((Nat.log_le_self 2 (L X)).trans (Nat.log_le_self 2 X))
  have hm := mass_pos h1 hd
  have hn : 0 < x.toNat := by omega
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ x.toNat by exact_mod_cast hn)
  have hw : 0 < cW X := cost_pos (D X)
  rw [majorant,prod_div_distrib]
  change 0 ≤ _ ∧ _ ≤ _ / mass X (D X) ∧ _ / mass X (D X) ≤ _
  refine ⟨?_,?_,le_trans (div_le_div_of_nonneg_right ?_ hm.le) (mass_inv_upper h2 hd hDX)⟩
  · unfold f PrimeMid.w c0
    split <;> positivity
  · unfold f PrimeMid.w
    split
    · rename_i hp
      simp only [count_prime hX hl hp,bandU_zero,prod_const_one]
      exact mass_inv_prime h2 hd hn (by omega)
    · rw [mul_zero,zero_div]
      exact div_nonneg (prod_nonneg fun _ _ => bandU_nonneg _ _) hm.le
  · exact prod_le_one₀ (fun _ _ => bandU_nonneg _ _)
      (fun _ _ => bandU_le_one (count_le hX hl hu))

end Sieve

theorem exists_sieve : ∀ᶠ X : ℕ in atTop, ∃ ν : ℤ → ℝ, Sieve X ν := by
  have ht : Tendsto L atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [eventually_ge_atTop (2^n)] with X hX
    exact Nat.le_log_of_pow_le (by decide) hX
  have hd : Tendsto D atTop atTop := FixedCluster.cut_tendsto.comp ht
  filter_upwards [eventually_ge_atTop 26,hd.eventually (eventually_ge_atTop 2)] with X hX hD
  exact ⟨Sieve.majorant X,Sieve.poly_majorant (by omega) hD,
    fun _ hl hu => Sieve.majorant_bounds hX hD hl hu⟩

end ShortAP
