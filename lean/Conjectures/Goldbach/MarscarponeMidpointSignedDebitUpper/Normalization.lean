import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.Scale

namespace SignedDebit.Euler
open Finset Filter MidpointWindow MidpointRows MidpointSeed
open scoped Classical Topology
noncomputable section

def ratio (N : ℕ) (X : ℝ) :=
  (primeMass N * Real.log N / windowLength N) *
  ((∏ p ∈ odd X, (1-1/(p:ℝ))) * Real.log X) *
  (∏ p ∈ odd X, pairFactor p) / (2*twinProduct) *
  ∏ p ∈ lost N X, localFactor p

lemma twin_pos : 0 < 2*twinProduct := by
  have h := U_pos (show 2 ≤ (2:ℕ) by decide)
  have h' : 0 < singularSeries 2 := by
    by_contra! hh
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hh
      (by positivity : 0 ≤ (H 2:ℝ)/8)) (sq_nonneg _))) h
  have he : (2:ℕ).primeFactors.filter (2 < ·) = ∅ := by
    ext p
    simp only [mem_filter,notMem_empty,iff_false,not_and]
    intro hp
    exact not_lt.mpr (Nat.le_of_mem_primeFactors hp)
  simpa only [singularSeries,he,prod_empty,mul_one] using h'

lemma ratio_limit {ι : Type} {l : Filter ι} {N : ι → ℕ} {X : ι → ℝ}
    (hn : Tendsto N l atTop)
    (hs : ∀ᶠ i in l, (N i:ℝ)^(1/20:ℝ) ≤ X i) :
    Tendsto (fun i => ratio (N i) (X i)) l (𝓝 amp) := by
  have hx := tendsto_atTop_mono' l hs
    ((tendsto_rpow_atTop (show (0:ℝ) < 1/20 by norm_num)).comp (tendsto_natCast_atTop_atTop.comp hn))
  have ht := ((((mass_limit.comp hn).mul (odd_limit.comp hx)).mul
    (twin_limit.comp hx)).div_const (2*twinProduct)).mul (lost_limit hn hx hs)
  rw [one_mul,mul_one,show 2*amp*twinProduct/(2*twinProduct) = amp by
    rw [div_eq_iff twin_pos.ne']; ring] at ht
  exact ht

lemma ratio_close {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ X : ℝ, (N:ℝ)^(1/20:ℝ) ≤ X →
      |ratio N X - amp| < ε := by
  by_contra! h
  have hr := frequently_atTop.mp h
  choose N hN X hx hbad using hr
  have hn : Tendsto N atTop atTop := tendsto_atTop_mono hN tendsto_id
  obtain ⟨i,hi⟩ := ((Metric.tendsto_nhds.mp (ratio_limit hn (Eventually.of_forall hx))) ε he).exists
  rw [Real.dist_eq] at hi
  exact (not_lt.mpr (hbad i)) hi

lemma small_q (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, eligible B N q → (q:ℝ) < (N:ℝ)^(1/20:ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop B
    (show (0:ℝ)<1/20 by norm_num)).comp_tendsto tendsto_natCast_atTop_atTop
  filter_upwards [h.def (show (0:ℝ)<1/2 by norm_num),eventually_ge_atTop (2:ℕ)] with N hh hn
  intro q hq
  change ‖(Real.log N)^B‖ ≤ 1/2*‖(N:ℝ)^(1/20:ℝ)‖ at hh
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at hh
  linarith only [hh,hq.2.1,show 0 < (N:ℝ)^(1/20:ℝ) by positivity]

lemma normalized {N q : ℕ} [Fact q.Prime] {B x : ℝ} (hN : 2 ≤ N) (hq : eligible B N q)
    (hx : 0 < x) (hs : (q:ℝ) < (N:ℝ)^x) :
    ((allowed N q).card:ℝ)*primeMass N/((q-1:ℕ):ℝ) *
      (∏ p ∈ carrier N q ((N:ℝ)^x), localFactor p) =
      (bq N q*U N)*(ratio N ((N:ℝ)^x)/x) := by
  have hn : (1:ℝ)<N := by exact_mod_cast hN
  have hl := Real.log_pos hn
  have hh := lt_of_lt_of_le (by positivity : 0 < (N:ℝ)^theta/8)
    (window_bounds (show 1 ≤ N by omega)).2.2.2
  have h7 := hq.1
  have hq' : (2:ℝ)<q := by exact_mod_cast (by omega : 2 < q)
  have hq₁ : (q:ℝ)-1 ≠ 0 := by linarith
  have hq₂ : (q:ℝ)-2 ≠ 0 := by linarith
  have hc' : ((allowed N q).card:ℝ)*primeMass N/((q-1:ℕ):ℝ) =
      bq N q * primeMass N * localFactor q := by
    rw [Nat.cast_sub (show 1 ≤ q by omega),Nat.cast_one]
    unfold bq localFactor
    field_simp
    ring
  have he := decompose (N:=N) (q:=q) (by omega) (mem_odd.mpr
    ⟨Fact.out, by omega, hs⟩) hq.2.2.2
  rw [hc',mul_assoc _ (localFactor q),mul_comm (localFactor q),he]
  have hp : twinProduct ≠ 0 := by linarith [twin_pos]
  unfold ratio U singularSeries MidpointSeed.correction
  rw [Real.log_rpow (by positivity)]
  change _ = bq N q * (2*twinProduct * _ * windowLength N / Real.log N^2) * _
  field_simp

end
end SignedDebit.Euler
