import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.ShellCost
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.ShellPick

open MeasureTheory Set Filter
noncomputable section
namespace Shift18
open Shell

theorem shells (I : Type) [Fintype I] (B δ : ℝ) (_hB : 1 ≤ B)
    (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ K : I → ℕ, ∀ L ω : I → ℝ,
      (∀ i, N ≤ K i ∧ (K i:ℝ) ≤ B*N ∧ Real.log (K i) ≤ L i ∧
        L i ≤ 3*Real.log (K i) ∧ 11/10 * Real.log (K i) ≤ ω i) →
      ∃ S : Finset ℝ, (N:ℝ) ≤ (S.card:ℝ)*q N^2 ∧
        (∀ s ∈ S, s ∈ Set.Icc (N:ℝ) (N+δ*N) ∧ pressure N s 0 ≤ q N^104 ∧
          ∀ i, (∫ v in Set.Icc (-(2/L i)) (2/L i), pressure (K i) s v) ≤ q N^10 ∧
            (∫ x in Set.Icc (s-1) (s+q N+1), ‖wave (rho (K i)) x (ω i)‖) ≤ 1/q N^160) ∧
        (∀ s∈S, ∀ t∈S, s ≠ t → 3*q N ≤ |s-t|) := by
  classical
  obtain ⟨C,hC,hc⟩ := base_cost
  obtain ⟨D,hD,hdc⟩ := step_cost
  filter_upwards [eventually_ge_atTop 100, q_large.eventually
    (eventually_ge_atTop (24 / δ)), q_large.eventually
    (eventually_ge_atTop (2*(C+Fintype.card I*D*B) / δ))] with N hN hq hcost
  intro K L ω hp
  have hn : 0 < (N:ℝ) := by positivity
  have hQ : 0 < q N := lt_of_lt_of_le (by positivity) hq
  have hq' : 24 ≤ δ*q N := by linarith [(div_le_iff₀ hd).mp hq]
  let f (s : ℝ) := pressure N s 0 / (q N)^104
  let g (i : I) (s : ℝ) :=
    low (K i) (L i) s / (q N)^10 + (q N)^160 * block (K i) (ω i) (q N) s
  let cost (s : ℝ) := f s + ∑ i, g i s
  have hfp (s : ℝ) : 0 ≤ f s := div_nonneg (pressure_nonneg N s 0) (by positivity)
  have hgp (i : I) (s : ℝ) : 0 ≤ low (K i) (L i) s / (q N)^10 :=
    div_nonneg (integral_nonneg fun _ => pressure_nonneg _ _ _) (by positivity)
  have hwp (i : I) (s : ℝ) : 0 ≤ (q N)^160 * block (K i) (ω i) (q N) s :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  have hpos (s : ℝ) (i : I) (_ : i ∈ (Finset.univ : Finset I)) : 0 ≤ g i s := add_nonneg (hgp i s) (hwp i s)
  have hcpos (s : ℝ) : 0 ≤ cost s := add_nonneg (hfp s) (Finset.sum_nonneg (hpos s))
  have hf : Continuous f := (pressure_cont N 0).div_const _
  have hg (i : I) : Continuous (g i) := by
    have hl : 0 < L i := by linarith [mass_log (hN.trans (hp i).1), (hp i).2.2.1]
    have hv := low_cont (K i) hl
    have hu := block_cont hQ (K i) (ω i)
    unfold g
    exact (hv.div_const (q N ^ 10)).add (hu.const_mul (q N ^ 160))
  have hccont : Continuous cost := hf.add (continuous_finsetSum _ fun i _ => hg i)
  let W := Set.Icc (N:ℝ) (N+δ*N)
  have hsum : (∫ s in W, cost s) ≤ δ*N/2 := by
    have hgi (i : I) (_ : i ∈ (Finset.univ : Finset I)) : IntegrableOn (g i) W :=
      (hg i).integrableOn_Icc
    unfold cost
    rw [integral_add hf.integrableOn_Icc (integrable_finsetSum _ hgi), integral_finsetSum _ hgi]
    have he (i : I) (_ : i ∈ (Finset.univ : Finset I)) :
        (∫ s in W, g i s) ≤ D*(B*N)/q N := by
      obtain ⟨hk1,hk2,hl,_,hw⟩ := hp i
      refine (hdc N (K i) δ (L i) (ω i) hN hd hd' hk1 hl hw).trans ?_
      gcongr
    refine (add_le_add (hc N δ hN hd') (Finset.sum_le_sum he)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc,
      ← add_div, div_le_iff₀ hQ]
    linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hcost) hn.le]
  obtain ⟨S,hs,hgood,hsep⟩ := Shell.choose hn hd hQ hq' hccont hcpos hsum
  refine ⟨S,hs,?_,hsep⟩
  intro s hs'
  obtain ⟨hwin,hsmall⟩ := hgood s hs'
  refine ⟨hwin,?_,?_⟩
  · have he : f s ≤ 1 := (le_add_of_nonneg_right (Finset.sum_nonneg (hpos s))).trans hsmall
    simpa [f] using (div_le_iff₀ (by positivity : 0 < q N^104)).mp he
  intro i
  have he : g i s ≤ 1 := (Finset.single_le_sum (hpos s) (Finset.mem_univ i)).trans
    ((le_add_of_nonneg_left (hfp s)).trans hsmall)
  constructor
  · have hh := (le_add_of_nonneg_right (hwp i s)).trans he
    simpa only [one_mul, low] using (div_le_iff₀ (by positivity : 0 < q N^10)).mp hh
  · have hh := (le_add_of_nonneg_left (hgp i s)).trans he
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hh

end Shift18
