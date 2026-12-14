import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.TwinWindows
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.ResidueGrid
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.PrimeResidues
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.GridCost

open Filter Topology

namespace BilateralAnchor

/-- Round down to a multiple of `k!`, keeping `k * k! ≤ H N` so that
the relative error is at most `1/k` for every positive stage. -/
theorem window_period : ∃ M : ℕ → ℕ,
    (∀ᶠ N : ℕ in atTop, M N ≤ 1100 * H N) ∧
    Tendsto (fun N => (M N : ℝ) / H N) atTop (𝓝 1000) ∧
    ∀ q : ℕ, 0 < q → ∀ᶠ N in atTop, q ∣ M N := by
  have ht : Tendsto H atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop
      (show (0 : ℝ) < 1 / 10 by norm_num)).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  let k (N : ℕ) := Nat.findGreatest (fun i => i * i.factorial ≤ H N) (H N)
  have hk (N : ℕ) : k N * (k N).factorial ≤ H N :=
    Nat.findGreatest_spec (P := fun i => i * i.factorial ≤ H N)
      (Nat.zero_le (H N)) (by simp)
  have hbig (q : ℕ) : ∀ᶠ N in atTop, q ≤ k N := by
    filter_upwards [ht.eventually_ge_atTop q, ht.eventually_ge_atTop (q * q.factorial)]
      with N hq hq'
    exact Nat.le_findGreatest (P := fun i => i * i.factorial ≤ H N) hq hq'
  let r (N : ℕ) := (1000 * H N) % (k N).factorial
  refine ⟨fun N => 1000 * H N - r N, ?_, ?_, ?_⟩
  · exact Eventually.of_forall fun N => (Nat.sub_le _ _).trans (by omega)
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
    filter_upwards [hbig (q+1), ht.eventually_ge_atTop 1] with N hN hH
    have hh : 0 < (H N : ℝ) := by exact_mod_cast hH
    have hr : r N ≤ 1000 * H N := Nat.mod_le _ _
    have hr' : r N * (q + 1) ≤ H N := by
      rw [mul_comm]
      exact (Nat.mul_le_mul hN (Nat.mod_lt _ (Nat.factorial_pos (k N))).le).trans (hk N)
    have he : (r N : ℝ) / H N ≤ 1 / (q + 1 : ℝ) := by
      rw [div_le_div_iff₀ hh (by positivity), one_mul]
      exact_mod_cast hr'
    change dist (↑(1000 * H N - r N) / (H N : ℝ)) 1000 < ε
    rw [dist_comm, Real.dist_eq, Nat.cast_sub hr, Nat.cast_mul, Nat.cast_ofNat,
      show (1000 : ℝ) - (1000 * H N - r N) / H N = r N / (H N : ℝ) by
        field_simp
        ring, abs_of_nonneg (by positivity)]
    exact he.trans_lt hq
  · intro q hq
    filter_upwards [hbig q] with N hN
    exact (Nat.dvd_factorial hq hN).trans (Nat.dvd_sub_mod _)

end BilateralAnchor

open Filter Finset
open scoped Topology

namespace BilateralAnchor

/-- The period is chosen before the exceptional sequence of starts.
In particular the sequence supports every fixed modulus eventually. -/
theorem periodic_twin_sequence (h : deficitSequence) (S : ℕ → ℕ → Finset ℕ)
    (hs : ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, Even N →
      S k N ⊆ startBand N ∧ δ * N ≤ ((S k N).card : ℝ)) :
    ∃ b t m : ℕ → ℕ, Tendsto b atTop atTop ∧ (∀ k, Even (b k) ∧ t k ∈ S k (b k)) ∧
      Tendsto (fun k => (m k : ℝ) / H (b k)) atTop (𝓝 1000) ∧
      (∀ q : ℕ, 0 < q → ∀ᶠ k in atTop, q ∣ m k) ∧
      Tendsto (fun k => twinTotal (b k) (m k) (t k) / (H (b k) : ℝ)^2) atTop (𝓝 0) := by
  obtain ⟨M,hM,hlim,hdiv⟩ := window_period
  obtain ⟨b,t,hb,ht,hsmall⟩ := twin_sequence h M hM S hs
  exact ⟨b,t,M ∘ b,hb,ht,hlim.comp hb,fun q hq => hb.eventually (hdiv q hq),hsmall⟩

end BilateralAnchor

open MeasureTheory

namespace BilateralAnchor

variable {G α : Type*}

def posSection (f : G → ℝ) : Set G := {x | 0 < f x}

variable [MeasurableSpace G] [MeasurableSpace α]

theorem measurableSet_posSection {f : G → ℝ} (hf : Measurable f) :
    MeasurableSet (posSection f) :=
  measurableSet_lt measurable_const hf

theorem measurableSet_posSection_joint {f : α → G → ℝ}
    (hf : Measurable (fun p : α × G => f p.1 p.2)) :
    MeasurableSet {p : α × G | p.2 ∈ posSection (f p.1)} :=
  measurableSet_posSection hf

variable [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]

/-- A vanishing nonnegative weighted average excludes simultaneous positive
values almost everywhere, with the same translations for the three sections. -/
theorem weighted_avoid (μ : Measure G) {f g h : G → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) (a b c : G)
    (hzero : (∫⁻ z : G × G,
      ENNReal.ofReal (f (z.1 - 6 • z.2 + a)) * ENNReal.ofReal (g (z.1 + b)) *
        ENNReal.ofReal (h (z.1 + 6 • z.2 + c)) ∂μ.prod μ) = 0) :
    relationAvoid μ (posSection f) (posSection g) (posSection h) := by
  refine ⟨a, b, c, ?_⟩
  rw [lintegral_eq_zero_iff (by fun_prop)] at hzero
  filter_upwards [hzero] with z hz
  rintro ⟨hx, hy, hw⟩
  exact mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.mpr hx).ne'
    (ENNReal.ofReal_pos.mpr hw).ne') (ENNReal.ofReal_pos.mpr hy).ne' hz

end BilateralAnchor

open MeasureTheory Filter
open scoped Topology
namespace BilateralAnchor

variable {α : Type} [TopologicalSpace α] [MeasurableSpace α]
  {G : Type*} [AddCommGroup G] [MeasurableSpace G]

/-- A weighted limiting window. The sampling requirements on residue
classes are separate from the correlation and the one-site mass bounds. -/
def weightedWindow (μ : Measure G) (D : ResidueData α) (η : Bool → Measure (α × α × α))
    (l : ℕ → ℕ → ℕ → ℝ) (f : Bool → ℝ → α → G → ℝ) : Prop :=
  (∀ a b c, a+b+c ∈ Finset.Icc 1 10 → 0 ≤ l a b c ∧ l a b c ≤ Cost.boxBound a b c) ∧
  (∀ b t, Measurable (fun p : α × G => f b t p.1 p.2)) ∧
  (∀ᵐ t ∂volume, t ∈ Set.Ioo (0 : ℝ) 140 → ∀ b, ∀ᵐ r ∂D.law b,
    Integrable (f b t r) μ ∧
    (∀ᵐ x ∂μ, 0 ≤ f b t r x ∧ f b t r x ≤ Cost.signedMass l) ∧
    1 - Cost.loss l ≤ ∫ x, f b t r x ∂μ) ∧
  ∀ᵐ w ∂(volume.prod volume : Measure (ℝ × ℝ)),
    w.1 ∈ Set.Ioo 0 140 → w.2 ∈ Set.Ioo 1.05 1.95 →
    w.1 - 6*w.2 ∈ Set.Ioo 0 140 → w.1 + 6*w.2 ∈ Set.Ioo 0 140 →
    ∀ b, ∀ᵐ r ∂η b, ∃ a d c : G, (∫⁻ z : G × G,
      ENNReal.ofReal (f b (w.1-6*w.2) r.1 (z.1 - 6 • z.2 + a)) *
      ENNReal.ofReal (f (!b) w.1 r.2.1 (z.1 + d)) *
      ENNReal.ofReal (f b (w.1+6*w.2) r.2.2 (z.1 + 6 • z.2 + c)) ∂μ.prod μ) = 0

theorem weightedWindow.support [MeasurableAdd₂ G] [MeasurableNeg G] {μ : Measure G}
    [IsProbabilityMeasure μ] {D : ResidueData α} {η : Bool → Measure (α × α × α)}
    {l : ℕ → ℕ → ℕ → ℝ} {f : Bool → ℝ → α → G → ℝ}
    (h : weightedWindow μ D η l f) (hs : residueSampling D η) :
    windowModel μ D (fun b t r => posSection (f b t r)) := by
  obtain ⟨hl,hm,hf,hz⟩ := h
  have hmeas (b : Bool) (t : ℝ) (r : α) : Measurable (f b t r) :=
    (hm b t).comp (measurable_const.prodMk measurable_id)
  constructor
  · filter_upwards [hf] with t ht ht' b
    refine ⟨measurableSet_posSection_joint (hm b t),?_⟩
    filter_upwards [ht ht' b] with r hr
    exact (by norm_num : (1:ℝ)/4 < 0.263).trans
      (Cost.grid_support l hl _ hr.1 hr.2.1 hr.2.2)
  · filter_upwards [hz] with w hw h₁ h₂ h₃ h₄
    apply hs.avoid
    intro b
    filter_upwards [hw h₁ h₂ h₃ h₄ b] with r hr
    obtain ⟨a,d,c,hr⟩ := hr
    exact weighted_avoid μ (hmeas _ _ _) (hmeas _ _ _) (hmeas _ _ _) a d c hr

theorem no_weighted_window [CompactSpace α] [T2Space α] [BorelSpace α]
    [SecondCountableTopology α] (ι : Type*) [Countable ι]
    [MeasurableSpace (ι → Solo)] [BorelSpace (ι → Solo)]
    (μ : Measure (ι → Solo)) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    {D : ResidueData α} {η : Bool → Measure (α × α × α)} (hs : residueSampling D η)
    (l : ℕ → ℕ → ℕ → ℝ) (f : Bool → ℝ → α → (ι → Solo) → ℝ) :
    ¬ weightedWindow μ D η l f :=
  fun h => no_solenoid_model ι μ D _ (h.support hs)

end BilateralAnchor
