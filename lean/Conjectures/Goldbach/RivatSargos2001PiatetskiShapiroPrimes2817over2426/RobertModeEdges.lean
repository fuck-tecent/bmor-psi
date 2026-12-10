import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertCrossRectangle

/-! The stationary modes lie in two dyadic bands up to a bounded number
of frequencies. Initial intervals of modes may be truncated anywhere. -/
namespace RivatSargos2001
open Finset
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_norm)
noncomputable section

theorem rs_mode_range {Δ N a g : ℝ} (hN : 0 < N) (ha : a ∈ Set.Icc Δ (2*Δ))
    (hg : |g| *N^3 ≤ 1) :
    2*Δ*N-4 ≤ rsSlope a g N ∧ rsSlope a g (2*N) ≤ 4*(2*Δ*N)+32 := by
  have habs : |g*N^3| ≤ 1 := by rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ N^3)]; exact hg
  have hsg := abs_le.mp habs
  have h₁ := mul_le_mul_of_nonneg_right ha.1 hN.le
  have h₂ := mul_le_mul_of_nonneg_right ha.2 hN.le
  unfold rsSlope
  constructor <;> linarith only [hsg.1,hsg.2,h₁,h₂]

def rsPrefixMax (S : Finset ℕ) (f : ℕ → ℂ) (K : ℕ) : ℝ :=
  (range (2^K)).sup' (nonempty_range_iff.mpr (by positivity)) (fun k => ‖rsPrefix S f k‖)

private theorem rs_cut_sum (S : Finset ℕ) (f : ℕ → ℂ) {u v : ℕ} (huv : u ≤ v) :
    (∑ n ∈ (Ico u v).filter (· ∈ S), f n) = rsPrefix S f v - rsPrefix S f u := by
  classical
  have h : S.filter (· < v) = S.filter (· < u) ∪ (Ico u v).filter (· ∈ S) := by
    ext n
    by_cases hn : n ∈ S
    · simp only [mem_union,mem_filter,mem_Ico,hn,true_and,and_true]
      omega
    · simp [hn]
  have hd : Disjoint (S.filter (· < u)) ((Ico u v).filter (· ∈ S)) :=
    disjoint_left.mpr (fun n hn hc => (not_le_of_gt (mem_filter.mp hn).2) (mem_Ico.mp (mem_filter.mp hc).1).1)
  rw [rsPrefix,h,sum_union hd,rsPrefix,add_sub_cancel_left]

private theorem rs_cut_norm (S : Finset ℕ) (f : ℕ → ℂ) {u v K : ℕ} (huv : u ≤ v) (hv : v < 2^K) :
    ‖∑ n ∈ (Ico u v).filter (· ∈ S), f n‖ ≤ 2*rsPrefixMax S f K := by
  rw [rs_cut_sum S f huv]
  have hpu : ‖rsPrefix S f u‖ ≤ rsPrefixMax S f K :=
    le_sup' (fun k => ‖rsPrefix S f k‖) (mem_range.mpr (huv.trans_lt hv))
  have hpv : ‖rsPrefix S f v‖ ≤ rsPrefixMax S f K := le_sup' (fun k => ‖rsPrefix S f k‖) (mem_range.mpr hv)
  linarith only [norm_sub_le (rsPrefix S f v) (rsPrefix S f u),hpu,hpv]

/-- All initial and terminal cutoffs in the original mode interval are
uniformly bounded by the two canonical dyadic frequency windows. -/
theorem rs_mode_edge_sum (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) {u v lo mid hi K : ℕ}
    (huv : u ≤ v) (hv : v < 2^K) (hlo : lo-4 ≤ u) (hhi : v ≤ hi+33) :
    ‖∑ n ∈ Ico u v, f n‖ ≤ 37 + 2*rsPrefixMax (Ioc lo mid) f K + 2*rsPrefixMax (Ioc mid hi) f K := by
  let S1 := Ioc lo mid
  let S2 := Ioc mid hi
  let T := Ico u v
  let E := T.filter (fun n => n ∉ S1 ∧ n ∉ S2)
  have he : E ⊆ Ico (lo-4) (lo+1) ∪ Ico (hi+1) (hi+33) := by
    intro n hn
    simp only [E,T,S1,S2,mem_filter,mem_Ico,mem_Ioc] at hn
    simp only [mem_union,mem_Ico]
    omega
  have hn : E.card ≤ 37 := by
    have hu := (card_le_card he).trans (card_union_le _ _)
    simp only [Nat.card_Ico] at hu
    omega
  have hedge : ‖∑ n ∈ E, f n‖ ≤ 37 := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _n ∈ E, (1:ℝ) := sum_le_sum fun n _ => hf n
      _ ≤ _ := by simpa using (show (E.card:ℝ) ≤ 37 by exact_mod_cast hn)
  have hdecomp : ∑ n ∈ T, f n =
      (∑ n ∈ T.filter (· ∈ S1), f n) + (∑ n ∈ T.filter (· ∈ S2), f n) + ∑ n ∈ E, f n := by
    simp only [E,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    by_cases h1 : n ∈ S1
    · have h2 : n ∉ S2 := by
        intro h2
        have h1' := (mem_Ioc.mp h1).2
        have h2' := (mem_Ioc.mp h2).1
        omega
      simp [h1,h2]
    · by_cases h2 : n ∈ S2 <;> simp [h1,h2]
  change ‖∑ n ∈ T, f n‖ ≤ _
  rw [hdecomp]
  have h1 := rs_cut_norm S1 f huv hv
  have h2 := rs_cut_norm S2 f huv hv
  linarith only [norm_add_le ((∑ n ∈ T.filter (· ∈ S1), f n)+(∑ n ∈ T.filter (· ∈ S2), f n))
      (∑ n ∈ E, f n),norm_add_le (∑ n ∈ T.filter (· ∈ S1), f n) (∑ n ∈ T.filter (· ∈ S2), f n),
    h1,h2,hedge]

def rsBand (M : ℝ) := Ioc ⌊M⌋₊ ⌊2*M⌋₊

def rsDualWave (a g : ℝ) (n : ℕ) : ℂ := eK (rsDualPolynomial a g n)

theorem rs_prefix_max_nonneg (S : Finset ℕ) (f : ℕ → ℂ) (K : ℕ) : 0 ≤ rsPrefixMax S f K :=
  (norm_nonneg (rsPrefix S f 0)).trans
    (le_sup' (fun k => ‖rsPrefix S f k‖) (mem_range.mpr (by positivity)))

theorem rs_prefix_max_sixth (S : Finset ℕ) {a : ℝ} (ha : a ≠ 0) (g : ℝ) (K : ℕ) :
    (rsPrefixMax S (rsDualWave a g) K)^6 = rsCrossMax S K (rsDualX a) (rsDualY a g) := by
  let f := rsDualWave a g
  let p := fun n : ℕ => eK (rsDualX a*(n:ℝ)^2+rsDualY a g*(n:ℝ)^4+
    4*(rsDualY a g)^2/rsDualX a*(n:ℝ)^6)
  have he (n : ℕ) : f n = (starRingEnd ℂ) (p n) := by
    rw [show f n=eK (rsDualPolynomial a g n) from rfl,rs_dual_coordinates ha,
      LeanLab.BakerHarmanPintz1997.PortedVanDerCorput.eK_neg]
  have hn (q : ℕ) : ‖rsPrefix S f q‖ = ‖rsPrefix S p q‖ := by
    unfold rsPrefix
    simp_rw [he,← map_sum,Complex.norm_conj]
  have hH : (range (2^K)).Nonempty := nonempty_range_iff.mpr (by positivity)
  obtain ⟨q,hq,hmax⟩ := exists_mem_eq_sup' hH (fun k => ‖rsPrefix S f k‖)
  change ((range (2^K)).sup' hH (fun k => ‖rsPrefix S f k‖))^6 =
    (range (2^K)).sup' hH (fun k => ‖rsPrefix S p k‖^6)
  rw [hmax]
  apply le_antisymm
  · rw [hn]
    exact le_sup' (fun k => ‖rsPrefix S p k‖^6) hq
  · apply sup'_le hH
    intro k hk
    rw [← hn]
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [← hmax]
    exact le_sup' (fun k => ‖rsPrefix S f k‖) hk

/-- All prefixes in the B transform, including their floor and ceiling
endpoints, reduce to the two dyadic bands with the absolute loss 37. -/
theorem rs_stationary_modes_to_bands {Δ N a g : ℝ} (hN : 0 < N) (hΔ : 0 < Δ)
    (hM : 5 ≤ 2*Δ*N) (ha : a ∈ Set.Icc Δ (2*Δ)) (hg : |g| *N^3 ≤ 1)
    (K : ℕ) (hK : 4*(2*Δ*N)+34 ≤ ((2^K:ℕ):ℝ)) :
    ∀ k ≤ (⌈rsSlope a g (2*N)⌉ - ⌊rsSlope a g N⌋ - 1).toNat,
      ‖∑ j ∈ range k, eK (rsDualPolynomial a g ((⌊rsSlope a g N⌋+1+(j:ℤ):ℤ):ℝ))‖ ≤
        37 + 2*rsPrefixMax (rsBand (2*Δ*N)) (rsDualWave a g) K +
          2*rsPrefixMax (rsBand (2*(2*Δ*N))) (rsDualWave a g) K := by
  let M := 2*Δ*N
  let lo := ⌊rsSlope a g N⌋
  let hi := ⌈rsSlope a g (2*N)⌉
  let u := (lo+1).toNat
  have hloc := rs_mode_range hN ha hg
  have hlo : 0 ≤ lo := Int.floor_nonneg.mpr (by linarith [hloc.1])
  have hu : (u:ℤ) = lo+1 := Int.toNat_of_nonneg (by omega)
  have hul : M-4 < (u:ℝ) := by
    have hu' : (u:ℝ)=(lo:ℝ)+1 := by exact_mod_cast hu
    have hfloor := Int.lt_floor_add_one (rsSlope a g N)
    dsimp [M]
    change rsSlope a g N < (lo:ℝ)+1 at hfloor
    linarith [hloc.1]
  intro k hk
  by_cases hk0 : k=0
  · subst k
    simp only [range_zero,sum_empty,norm_zero]
    linarith [rs_prefix_max_nonneg (rsBand M) (rsDualWave a g) K,
      rs_prefix_max_nonneg (rsBand (2*M)) (rsDualWave a g) K]
  let v := u+k
  have hvZ : (v:ℤ) ≤ hi := by
    change k ≤ (hi-lo-1).toNat at hk
    dsimp [v]
    omega
  have hvR : (v:ℝ) < 4*M+33 := by
    have hvR' : (v:ℝ) ≤ hi := by exact_mod_cast hvZ
    have hceil : (hi:ℝ) < rsSlope a g (2*N)+1 := Int.ceil_lt_add_one _
    dsimp [M]; linarith [hloc.2]
  have hlav : ⌊M⌋₊-4 ≤ u := by
    have hfl := Nat.floor_le (show 0 ≤ M by dsimp [M]; positivity)
    have hreal : (⌊M⌋₊:ℝ) ≤ (u:ℝ)+4 := by linarith
    have hnat : ⌊M⌋₊ ≤ u+4 := by exact_mod_cast hreal
    omega
  have hhiv : v ≤ ⌊4*M⌋₊+33 := by
    have hfl := Nat.lt_floor_add_one (4*M)
    have hreal : (v:ℝ) < (⌊4*M⌋₊:ℝ)+34 := by linarith
    have hnat : v < ⌊4*M⌋₊+34 := by exact_mod_cast hreal
    omega
  have hvK : v < 2^K := by
    exact_mod_cast (show (v:ℝ) < ((2^K:ℕ):ℝ) by change 4*M+34 ≤ _ at hK; linarith)
  have hsum : (∑ j ∈ range k, eK (rsDualPolynomial a g ((lo+1+(j:ℤ):ℤ):ℝ))) =
      ∑ n ∈ Ico u v, rsDualWave a g n := by
    rw [sum_Ico_eq_sum_range]
    dsimp [v]
    simp only [Nat.add_sub_cancel_left]
    apply sum_congr rfl
    intro j _
    dsimp [rsDualWave]
    rw [← hu]
    push_cast
    ring_nf
  rw [hsum]
  have hh := rs_mode_edge_sum (rsDualWave a g) (fun n => (eK_norm _).le) (show u ≤ v by dsimp [v]; omega)
    hvK hlav hhiv (mid := ⌊2*M⌋₊)
  change _ ≤ 37+2*rsPrefixMax (rsBand M) (rsDualWave a g) K+2*rsPrefixMax (rsBand (2*M)) (rsDualWave a g) K
  simpa only [rsBand,show 2*(2*M)=4*M by ring] using hh

end
end RivatSargos2001
