import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.OuterLaw

namespace SignedDebit
open Filter Finset MidpointWindow MidpointRows MidpointDebit
open scoped Topology Classical
noncomputable section

def kernel (v : ℝ) := 2 * Real.log ((1-v-u)/u)/(1-v)

theorem kernel_cont : ContinuousOn kernel (Set.Icc u z) := by
  have hu : 0 < u := by norm_num [u]
  have hv (v : ℝ) (h : v ∈ Set.Icc u z) : 0 < 1-v-u := by
    have := h.2
    unfold z at this
    unfold u
    linarith
  have harg : Continuous (fun v : ℝ => (1-v-u)/u) := by fun_prop
  have hlog := harg.continuousOn.log (s := Set.Icc u z) (fun v h => (div_pos (hv v h) hu).ne')
  have hden : Continuous (fun v : ℝ => 1-v) := by fun_prop
  exact (continuousOn_const.mul hlog).div hden.continuousOn
    (fun v h => ne_of_gt (show 0 < 1-v by linarith [hv v h]))

theorem kernel_integral : (∫ v in u..z, kernel v/v) = 2*head := by
  unfold head
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v _
  unfold kernel
  dsimp only
  rw [div_div, mul_comm (1-v) v, mul_div_assoc]

def markScale (N r : ℕ) := (N:ℝ)^(c-exponent N r)

def SingleBounds (B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
    ∀ (q : ℕ) [Fact q.Prime], eligible B N q → ∀ r ∈ outer N q, modified N r →
      ∀ t ∈ markRange N r, t.Coprime (N*q) →
        (kernel (position (markScale N r) t) - ε) * (1/(t:ℝ)) *
          (scale N q r / (c-exponent N r)) ≤ ((oneFiber N q r t).card:ℝ)

structure Mark (B : ℝ) extends Case B where
  r : ℕ
  hm : modified N r

variable {B : ℝ}

def stream (B : ℝ) := comap (fun j : Mark B => j.N) atTop
def distance (j : Mark B) := markScale j.N j.r

theorem mark_lower {N r : ℕ} (hN : 2 ≤ N) (hm : modified N r) :
    (N:ℝ)^(c/2) ≤ markScale N r :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega))
    (by linarith [hm.2])

theorem mark_tendsto : Tendsto (@distance B) (stream B) atTop := by
  have hN : Tendsto (fun j : Mark B => j.N) (stream B) atTop := tendsto_comap
  exact tendsto_atTop_mono' (stream B) (by
    filter_upwards [hN.eventually_ge_atTop 2] with j hj
    exact mark_lower hj j.hm)
    ((tendsto_rpow_atTop (show 0 < c/2 by norm_num [c])).comp (tendsto_natCast_atTop_atTop.comp hN))

theorem mark_size : ∀ᶠ j : Mark B in stream B, 0 < j.N*j.q ∧
    ((j.N*j.q:ℕ):ℝ) ≤ distance j ^ (12:ℝ) := by
  have hN : Tendsto (fun j : Mark B => j.N) (stream B) atTop := tendsto_comap
  filter_upwards [hN.eventually_ge_atTop 2,hN.eventually (mod_size B)] with j hn hh
  obtain ⟨h₁,h₂⟩ := hh j.q j.hq
  have hn' : (1:ℝ) ≤ j.N := by exact_mod_cast (show 1 ≤ j.N by omega)
  refine ⟨h₁,h₂.trans ?_⟩
  unfold distance markScale
  rw [← Real.rpow_mul (Nat.cast_nonneg _)]
  apply Real.rpow_le_rpow_of_exponent_le hn'
  have := j.hm.2
  unfold c at *
  linarith

def markBands (B : ℝ) : Bands (Mark B) (stream B) u z :=
  primeBands (by norm_num [u]) (fun _ => False) mark_tendsto mark_size

theorem marks_subset {N r : ℕ} (hn : 2 ≤ N) (hm : modified N r) (q : ℕ) :
    clean (markScale N r) (N*q) (fun _ => False) u z ⊆ markRange N r := by
  have hn₀ : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn₁ : (1:ℝ) ≤ N := by linarith [show (1:ℝ) < N by exact_mod_cast hn]
  have hh : 0 < markScale N r := by unfold markScale; positivity
  intro t ht
  obtain ⟨hp,hl,hu⟩ := cell_iff.mp (mem_filter.mp ht).1
  have ha : markScale N r ^ u ≤ (t:ℝ) :=
    le_of_not_gt fun h => (not_le.mpr hl) (cutoff_lt (by positivity) h _)
  have hw : (t:ℝ) < markScale N r ^ z :=
    ((cutoff_iff (by positivity) False t).mp hu).resolve_right (fun h => h.2)
  unfold markScale at ha hw
  rw [← Real.rpow_mul hn₀.le] at ha hw
  have hz : (c-exponent N r)*z ≤ 1 := by
    have hl' := hm.1
    unfold x₀ at hl'
    unfold c z
    linarith
  have htn := hw.trans_le ((Real.rpow_le_rpow_of_exponent_le hn₁ hz).trans_eq (Real.rpow_one _))
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast htn.le)),hp,ha,hw⟩

theorem mark_mean {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ j : Mark B in stream B,
      2*head - δ*(c/2) ≤
        ∑ p ∈ (markBands B).cells j u z, (kernel (position (distance j) p)-ε)*(1/(p:ℝ)) := by
  have hu : 0 < u := by norm_num [u]
  have hz : u < z := by norm_num [u,z]
  have hc : 0 < c := by norm_num [c]
  let L := Real.log (z/u)
  have hl : 0 < L := Real.log_pos ((one_lt_div hu).mpr hz)
  let ε := δ*c/(4*L)
  have he : 0 < ε := by unfold ε; positivity
  have h₁ := (markBands B).limit hu hz kernel_cont
  rw [kernel_integral] at h₁
  have h₂ := (markBands B).law u z le_rfl hz le_rfl
  have ht := h₁.sub (h₂.const_mul ε)
  have heq : ε*L = δ*c/4 := by unfold ε; field_simp
  have hg : 2*head - δ*(c/2) < 2*head - ε*Real.log (z/u) := by
    change _ < 2*head - ε*L
    rw [heq]
    linarith [mul_pos hd hc]
  refine ⟨ε,he,?_⟩
  filter_upwards [ht.eventually_const_lt hg] with j hj
  unfold Bands.eval at hj
  rw [Finset.mul_sum,← sum_sub_distrib] at hj
  apply hj.le.trans_eq
  apply sum_congr rfl
  intro p _
  rw [← sub_mul]
  rfl

theorem credit_of_single (hs : SingleBounds B) : CreditBounds B := by
  intro δ hd
  obtain ⟨ε,he,hmean⟩ := mark_mean (B := B) hd
  filter_upwards [hs ε he,eventually_comap.mp hmean,eventually_ge_atTop (2:ℕ)] with N hc hm hn
  intro even q inst hq r hr hmod
  let j : Mark B := ⟨⟨N,q,inst,hq⟩,r,hmod⟩
  have hmean' := hm j rfl
  have hb : c/2 ≤ c-exponent N r := by linarith [hmod.2]
  have hb₀ : 0 < c-exponent N r := lt_of_lt_of_le (by norm_num [c]) hb
  have hscale := div_nonneg (scale_nonneg hn hq.1 r) hb₀.le
  calc
    _ = (2*head-δ*(c-exponent N r))*(scale N q r/(c-exponent N r)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ((sub_le_sub_left
      (mul_le_mul_of_nonneg_left hb hd.le) (2*head)).trans hmean') hscale
    _ ≤ ∑ t ∈ (markBands B).cells j u z, ((oneFiber N q r t).card:ℝ) := by
      rw [Finset.sum_mul]
      apply sum_le_sum
      intro t ht
      exact hc even q hq r hr hmod t (marks_subset hn hmod q ht) (mem_filter.mp ht).2
    _ ≤ credit N q r := sum_le_sum_of_subset_of_nonneg (marks_subset hn hmod q)
      (fun _ _ _ => by positivity)

theorem debit_from_fibers (hB : 0 < B) (hb : BaseBounds B) (hs : SingleBounds B) :
    DebitUpper B := debit_from_rows hB hb (credit_of_single hs)

end
end SignedDebit
