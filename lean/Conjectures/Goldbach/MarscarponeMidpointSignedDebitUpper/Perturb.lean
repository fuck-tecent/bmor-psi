import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.Tail
import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.Single

namespace SignedDebit.Sieve
open Finset Filter MidpointWindow MidpointRows MidpointSeed Euler
open scoped Classical Topology
noncomputable section

lemma perturb {L ε : ℝ} {F : ℝ → ℝ} (he : 0 < ε) (hF : ContinuousOn F (Set.Icc L 4)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/100 ∧ ∀ s R y e : ℝ,
      L+1/100 ≤ s → s ≤ 4 → |R-amp| ≤ δ → |y-1| ≤ δ → |e| ≤ δ →
      |(F (s-δ)+e)*R*y - F s*amp| ≤ ε := by
  let G := fun p : ℝ × ℝ × ℝ × ℝ => (F p.1 + p.2.1)*p.2.2.1*p.2.2.2
  let S := Set.Icc (L,(-1:ℝ),amp-1,(0:ℝ)) ((4:ℝ),1,amp+1,2)
  have hg : ContinuousOn G S := by
    have hf : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => F p.1) S :=
      hF.comp continuous_fst.continuousOn fun _ h => ⟨h.1.1,h.2.1⟩
    unfold G
    exact ((hf.add (by fun_prop)).mul (by fun_prop)).mul (by fun_prop)
  obtain ⟨d,hd,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) ε he
  let δ := min (1/100) (d/2)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ < d := (min_le_right ..).trans_lt (by linarith)
  have hδ1 : δ ≤ 1/100 := min_le_left ..
  refine ⟨δ,hδ,hδ1,?_⟩
  intro s R y e hs hs' hr hy he'
  rw [abs_le] at hr hy he'
  have h1 : (s-δ,e,R,y) ∈ S := by
    simp only [S,Set.mem_Icc,Prod.le_def]
    exact ⟨⟨by linarith,by linarith [he'.1],by linarith [hr.1],by linarith [hy.1]⟩,
      ⟨by linarith,by linarith [he'.2],by linarith [hr.2],by linarith [hy.2]⟩⟩
  have h2 : (s,(0:ℝ),amp,(1:ℝ)) ∈ S := by
    simp only [S,Set.mem_Icc,Prod.le_def]
    refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> linarith
  have hh : dist (s-δ,e,R,y) (s,(0:ℝ),amp,(1:ℝ)) < d := by
    simp only [Prod.dist_eq,max_lt_iff,Real.dist_eq,abs_lt]
    refine ⟨⟨?_,?_⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩⟩ <;>
      linarith only [hδ',hδ,hr.1,hr.2,hy.1,hy.2,he'.1,he'.2]
  simpa only [G,Real.dist_eq,add_zero,mul_one] using (h _ h1 _ h2 hh).le

def inflation (m : ℕ) := (m:ℝ) / (m.totient:ℝ)

lemma inflation_prime {p : ℕ} (hp : p.Prime) :
    inflation p = 1 + 1 / ((p:ℝ)-1) := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  rw [inflation,Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one]
  field_simp
  ring

lemma inflation_bound {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ r t : ℕ, r.Prime → t.Prime →
      (N:ℝ)^cutoff ≤ r → (N:ℝ)^cutoff ≤ t → |inflation (marked r t)-1| ≤ ε := by
  have hp := (tendsto_rpow_atTop (show 0 < cutoff by norm_num [cutoff])).comp
    tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun N : ℕ => (N:ℝ)^cutoff-1) atTop atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [hp.eventually_ge_atTop (a+1)] with N h
    change a+1 ≤ (N:ℝ)^cutoff at h
    linarith
  have hv := ((ht.const_div_atTop (1:ℝ)).const_add 1).pow 2
  rw [add_zero,one_pow] at hv
  filter_upwards [hv.eventually_lt_const (show 1 < 1+ε by linarith), hp.eventually_gt_atTop 1]
    with N h hN
  intro r t hr ht hr' ht'
  let y := 1 + 1 / ((N:ℝ)^cutoff-1)
  have h1 : 1 < (N:ℝ)^cutoff := hN
  have hy : 1 ≤ y := le_add_of_nonneg_right (by positivity)
  have aux (p : ℕ) (hp : p.Prime) (hh : (N:ℝ)^cutoff ≤ p) :
      1 ≤ inflation p ∧ inflation p ≤ y := by
    rw [inflation_prime hp]
    exact ⟨le_add_of_nonneg_right (div_nonneg one_pos.le (by linarith)),
      by exact add_le_add le_rfl (one_div_le_one_div_of_le (by linarith) (by linarith))⟩
  obtain ⟨h2,h3⟩ := aux r hr hr'
  obtain ⟨h4,h5⟩ := aux t ht ht'
  change y^2 < 1+ε at h
  rw [abs_le,marked]
  split
  · constructor <;> nlinarith
  · rename_i hne
    rw [show inflation (r*t) = inflation r * inflation t by
      unfold inflation
      rw [Nat.totient_mul ((Nat.coprime_primes hr ht).mpr hne),Nat.cast_mul,Nat.cast_mul,
        div_mul_div_comm]]
    have hh := mul_le_mul h3 h5 (by linarith) (by linarith)
    constructor <;> nlinarith [one_le_mul_of_one_le_of_one_le h2 h4]

lemma model_factor {N q m : ℕ} [Fact q.Prime] {B a : ℝ} (hn : 2 ≤ N)
    (hq : eligible B N q) (ha : 0 < a) (hs : (q:ℝ) < (N:ℝ)^a) (hm : 0 < m)
    (hc : m.Coprime (N*q)) (w : ℝ) :
    modelCount N q m * (w * V N q ((N:ℝ)^a)) =
      (w * ratio N ((N:ℝ)^a) * inflation m / a) * (bq N q * U N / m) := by
  have h := normalized hn hq ha hs
  have hm' : (m:ℝ) ≠ 0 := by positivity
  rw [modelCount,ite_eq_left hc,V,← div_div]
  unfold inflation
  calc
    _ = (((allowed N q).card:ℝ)*primeMass N/((q-1:ℕ):ℝ) *
          (∏ p ∈ carrier N q ((N:ℝ)^a), localFactor p)) * w / m.totient := by ring
    _ = _ := by rw [h]; field_simp

end
end SignedDebit.Sieve
