import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenPoolShort
import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenBudgetGeometry
import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenPrimeMassDefs
import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenPrimeMeshBudget
import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenPrimeDiagonal

/-!
Adapted from Goldbach-Proofs, Chen1973SwitchedP3IntegralUpperBound.
* ChenSemiprimeMass.lean
* ChenOuterPrimeMass.lean
* ChenOuterIntegralMass.lean
Revision c6a5a42cd0b842eec733443a0beacaa839792dba, Apache-2.0.
Modified by Tazocin to use shared prime-counting and Mertens estimates
and a direct logarithmic mesh for the inner pair, valid below the
classical one-third exponent as well.
-/

noncomputable section

namespace ChenMass
open Finset Filter ChenP3 ChenP3Mass
open scoped Topology

private theorem strict_bin_eventually {a b K : ℝ} (ha1 : a < 1/3)
    (hb : b < 1) (hK : 1 < K) :
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0 < q → (X : ℝ)^a ≤ q → (q : ℝ) ≤ (X : ℝ)^b →
    (Real.log X / X) * ((strictPairs (X/q) ((X : ℝ)^(1/3 : ℝ))).card : ℝ) ≤
      (K * Real.log (2-3*a)/(1-b)) / q := by
  let τ : ℝ := 1/(3*(1-a))
  have ha : a < 1 := by linarith
  have hτden : 0 < 3*(1-a) := by linarith
  have hτ0 : 0 < τ := one_div_pos.mpr hτden
  have hτ1 : τ < 1/2 := by
    dsimp [τ]; rw [div_lt_iff₀ hτden]; linarith
  obtain ⟨T₀,hbound⟩ := eventually_atTop.1 (semiprime_mass_upper hτ0 hτ1 hK)
  filter_upwards [quotient_large_on_bin hb (max T₀ 3), eventually_ge_atTop (2 : ℕ)] with X hlarge hX q hq hqa hqb
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hX1 : (1 : ℝ) < X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hT0 : T₀ ≤ X/q := (le_max_left _ _).trans (hlarge q hq hqb)
  have hT3 : (3 : ℝ) ≤ (X/q : ℕ) := by exact_mod_cast (le_max_right _ _).trans (hlarge q hq hqb)
  have hcast : ((X/q : ℕ) : ℝ) ≤ (X : ℝ)/q := Nat.cast_div_le
  have hcut := bin_cutoff hX0 hqR ha hqa (Nat.cast_nonneg (X/q)) hcast
  have hn := hbound (X/q) hT0 (strictPairs (X/q) ((X:ℝ)^(1/3:ℝ))) (by
    intro v hv
    obtain ⟨_,hp,hq,hlo,hlt,hm⟩ := mem_filter.mp hv
    exact ⟨hp,hq,hcut.trans hlo,hlt,hm⟩)
  have hfac : Real.log ((1-τ)/τ) = Real.log (2-3*a) := bin_log_factor ha
  rw [hfac] at hn
  have hlogf : 0 ≤ Real.log (2-3*a) := Real.log_nonneg (by linarith)
  have hcoef : 0 ≤ K := zero_le_one.trans hK.le
  have htl := quotient_log_upper hX1 hqR hb hqb hT3 hcast
  have h := hn.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htl hcoef) hlogf)
  have hLog : 0 < Real.log X := Real.log_pos hX1
  have h' := mul_le_mul_of_nonneg_left h (div_nonneg hLog.le hX0.le)
  refine h'.trans_eq ?_
  field_simp [ne_of_gt (sub_pos.mpr hb)]

noncomputable def rawOuter (X : ℕ) (a b : ℝ) : ℝ :=
  ∑ q ∈ primeBlock X a b, ((strictPairs (X/q) ((X:ℝ)^(1/3:ℝ))).card:ℝ)

private theorem strict_mesh_eventually (M : ℕ) (t : ℕ → ℝ) (ht : Monotone t) (h₀ : 0 < t 0)
    (h₁ : ∀ j < M, t j < 1/3) (h₂ : t M < 1)
    {K ε : ℝ} (hK : 1 < K) (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop, (Real.log X/X) * rawOuter X (t 0) (t M) ≤
      K * (∑ j ∈ range M,
        Real.log (2-3*t j)/(1-t (j+1))*Real.log (t (j+1)/t j)) + ε := by
  let c (j:ℕ) := K * (Real.log (2-3*t j)/(1-t (j+1)))
  let H (X j : ℕ) := ∑ q ∈ primeBlock X (t j) (t (j+1)), 1/(q:ℝ)
  have pos (j : ℕ) := h₀.trans_le (ht (Nat.zero_le j))
  have hlim (j : ℕ) : Tendsto (fun X => c j * H X j) atTop
      (𝓝 (c j * Real.log (t (j+1)/t j))) := by
    exact ((primeBlock_tendsto (pos j) (ht (Nat.le_succ j))).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (c j)
  have hsum : Tendsto (fun X => ∑ j ∈ range M,c j * H X j) atTop
      (𝓝 (∑ j ∈ range M,c j * Real.log (t (j+1)/t j))) := by
    exact tendsto_finsetSum _ (fun j _ => hlim j)
  have hpt : ∀ᶠ X:ℕ in atTop, ∀ j ∈ range M, ∀ q ∈ primeBlock X (t j) (t (j+1)),
      (Real.log X/X) * ((strictPairs (X/q) ((X:ℝ)^(1/3:ℝ))).card : ℝ) ≤ c j * (1/q) := by
    apply (eventually_all_finset _).mpr
    intro j hj
    have hj' := mem_range.mp hj
    have hb := (ht (Nat.succ_le_of_lt hj')).trans_lt h₂
    filter_upwards [strict_bin_eventually (h₁ j hj') hb hK] with X hh q hq
    obtain ⟨pr,lo,hi⟩ := mem_primeBlock.mp hq
    refine (hh q pr.pos lo hi.le).trans_eq ?_
    dsimp only [c]; ring
  filter_upwards [hpt,eventually_ge_atTop 1,hsum.eventually_lt_const
    (lt_add_of_pos_right _ hε)] with X hp hX hs
  calc (Real.log X/X) * rawOuter X (t 0) (t M) =
      ∑ j ∈ range M, ∑ q ∈ primeBlock X (t j) (t (j+1)),
        (Real.log X/X)*((strictPairs (X/q) ((X:ℝ)^(1/3:ℝ))).card : ℝ) := by
          rw [rawOuter,primeBlock_partition M t ht (by exact_mod_cast hX),mul_sum]
          simp_rw [mul_sum]
    _ ≤ ∑ j ∈ range M,c j * H X j := by
      apply sum_le_sum
      intro j hj
      unfold H
      rw [mul_sum]
      exact sum_le_sum (hp j hj)
    _ ≤ (∑ j ∈ range M,c j*Real.log (t (j+1)/t j))+ε := hs.le
    _ = _ := by
      rw [mul_sum]; congr 1
      apply sum_congr rfl
      intro j _
      dsimp only [c];ring

theorem normalized_outer_eventually {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, (Real.log X/X) * rawOuter X (1/10) (1/3) ≤ I3 + η := by
  have hsmall : 0 < η/3 := by positivity
  obtain ⟨M,hM,hmass⟩ := ((eventually_ge_atTop (1:ℕ)).and (meshMass_eventually hsmall)).exists
  have hm : (0:ℝ)<M := by exact_mod_cast (by omega : 0<M)
  have step : 0 < meshStep M := div_pos (by norm_num) hm
  have nodes : StrictMono (meshNode M) := by
    intro i j hij
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast hij) step) _
  have first : meshNode M 0 = 1/10 := by simp [meshNode]
  have last : meshNode M M = 1/3 := by unfold meshNode meshStep; field_simp;ring
  have hp : (0:ℝ) < meshNode M 0 := by rw [first];norm_num
  have hlow (j : ℕ) (hj : j<M) : meshNode M j < 1/3 := last ▸ nodes hj
  have hhigh : meshNode M M < 1 := by rw [last];norm_num
  have hid : Tendsto (fun K:ℝ => K) (𝓝[>] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun K:ℝ => K * meshMass M) (𝓝[>] 1) (𝓝 (meshMass M)) := by
    simpa using hid.mul_const (meshMass M)
  have hev := hlim.eventually_lt_const (by linarith : meshMass M < I3+2*(η/3))
  have hpos : ∀ᶠ K:ℝ in 𝓝[>] 1, 1<K := self_mem_nhdsWithin
  obtain ⟨K,hK,hcoef⟩ := (hpos.and hev).exists
  have he := strict_mesh_eventually M (meshNode M) nodes.monotone hp hlow hhigh hK hsmall
  rw [first,last] at he
  filter_upwards [he] with X hX
  change (Real.log X/X) * rawOuter X (1/10) (1/3) ≤ K*meshMass M+η/3 at hX
  linarith

end ChenMass
end
