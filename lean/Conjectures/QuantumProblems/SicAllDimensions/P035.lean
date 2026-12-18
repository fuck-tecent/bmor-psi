import Mathlib.GroupTheory.Index
import Conjectures.QuantumProblems.SicAllDimensions.P001
import Conjectures.QuantumProblems.SicAllDimensions.P028

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Filter Topology
open scoped MatrixGroups
namespace SIC
def FaddeevWordPeriodsSlitPlane (bs : List ℤ) (τ : ℂ) : Prop :=
  ∀ w ∈ bs.tail.tails, fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 ∧
    flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ ∈ Complex.slitPlane
theorem faddeevWordPeriodsSlitPlane_singleton (b : ℤ) (τ : ℂ) :
    FaddeevWordPeriodsSlitPlane [b] τ ↔ τ ∈ Complex.slitPlane := by
  simp [FaddeevWordPeriodsSlitPlane, List.tails, letterWord_nil]
theorem faddeevWordPeriodsSlitPlane_cons_cons (a b : ℤ) (bs : List ℤ) (τ : ℂ) :
    FaddeevWordPeriodsSlitPlane (a :: b :: bs) τ ↔
      (fltDenominator (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 ∧
        flt (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ ∈ Complex.slitPlane) ∧
        FaddeevWordPeriodsSlitPlane (b :: bs) τ := by
  simp only [FaddeevWordPeriodsSlitPlane, List.tail_cons, List.tails_cons,
    List.mem_cons]
  constructor
  · intro h
    exact ⟨h _ (Or.inl rfl), fun w hw => h w (Or.inr hw)⟩
  · rintro ⟨hhead, htail⟩ w (rfl | hw)
    · exact hhead
    · exact htail w hw
theorem faddeevWordPeriodsSlitPlane_of_im_pos (bs : List ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    FaddeevWordPeriodsSlitPlane bs τ := by
  intro w hw
  exact ⟨fltDenominator_ne_zero_of_im_ne_zero (letterWord w) hτ.ne',
    Complex.mem_slitPlane_iff.mpr (Or.inr (flt_im_pos (letterWord w) hτ).ne')⟩
theorem faddeevWordPeriodsSlitPlane_ofReal_iff (bs : List ℤ) (τ : ℝ) :
    FaddeevWordPeriodsSlitPlane bs τ ↔
      ∀ w ∈ bs.tail.tails, fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 ∧
        0 < flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
  constructor
  · intro h w hw
    obtain ⟨hden, hslit⟩ := h w hw
    refine ⟨?_, ?_⟩
    · rw [← ofReal_fltDenominator] at hden
      exact_mod_cast hden
    · rcases Complex.mem_slitPlane_iff.mp hslit with hpos | him
      · simpa only [← ofReal_flt, Complex.ofReal_re] using hpos
      · exfalso
        apply him
        simp only [← ofReal_flt, Complex.ofReal_im]
  · intro h w hw
    obtain ⟨hden, hpos⟩ := h w hw
    constructor
    · rw [← ofReal_fltDenominator]
      exact_mod_cast hden
    · apply Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
      simpa only [← ofReal_flt, Complex.ofReal_re] using hpos
theorem faddeevWordPeriodsSlitPlane_of_irrational (bs : List ℤ) {τ : ℝ}
    (hirr : Irrational τ)
    (hpos : ∀ w ∈ bs.tail.tails, 0 < flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ) :
    FaddeevWordPeriodsSlitPlane bs τ :=
  (faddeevWordPeriodsSlitPlane_ofReal_iff bs τ).mpr fun w hw =>
    ⟨fltDenominator_ne_zero_of_irrational hirr (letterWord w), hpos w hw⟩
theorem eventually_faddeevWordPeriodsSlitPlane (bs : List ℤ) {τ₀ : ℂ}
    (h : FaddeevWordPeriodsSlitPlane bs τ₀) :
    ∀ᶠ τ in 𝓝 τ₀, FaddeevWordPeriodsSlitPlane bs τ := by
  have hfinite : ∀ w ∈ bs.tail.tails,
      ∀ᶠ τ in 𝓝 τ₀, fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 ∧
        flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ ∈ Complex.slitPlane := by
    intro w hw
    obtain ⟨hden, hslit⟩ := h w hw
    have hd := (fltDenominator_tendsto (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) tendsto_id).eventually_ne
      hden
    have hp := (flt_tendsto (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) tendsto_id hden).eventually
      (Complex.isOpen_slitPlane.mem_nhds hslit)
    exact hd.and hp
  exact (Filter.eventually_all_finite (List.finite_toSet bs.tail.tails)).2 hfinite
def FaddeevWordGammaRegular : List ℤ → ℤ → ℤ → ℂ → ℂ → Prop
  | [], _, _, _, _ => True
  | [_], m, n, z, τ => barnesDoubleGammaInv (τ - (z + m * τ - n)) 1 τ ≠ 0
  | _ :: b :: bs, m, n, z, τ =>
      barnesDoubleGammaInv (flt (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ -
          (z / fltDenominator (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)) 1
          (flt (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≠ 0 ∧
        FaddeevWordGammaRegular (b :: bs) m 0 z τ
theorem faddeevWordGammaRegular_of_ne_zero (bs : List ℤ) (m n : ℤ) (z τ : ℂ)
    (hz : faddeevWord bs m n z τ ≠ 0) :
    FaddeevWordGammaRegular bs m n z τ := by
  induction bs generalizing n with
  | nil => trivial
  | cons a bs ih =>
      cases bs with
      | nil =>
          exact faddeevS_denominator_ne_zero_of_ne_zero
            (by simpa only [faddeevWord_singleton] using hz)
      | cons b bs =>
          rw [faddeevWord_cons_cons] at hz
          exact ⟨faddeevS_denominator_ne_zero_of_ne_zero (mul_ne_zero_iff.mp hz).1,
            ih 0 (mul_ne_zero_iff.mp hz).2⟩
theorem faddeevWordGammaRegular_of_notMem (bs : List ℤ) (m n : ℤ) {z τ : ℂ}
    (hτ : FaddeevWordPeriodsSlitPlane bs τ) (hz : ¬ IsPeriodLatticePoint τ z) :
    FaddeevWordGammaRegular bs m n z τ := by
  induction bs generalizing n with
  | nil => trivial
  | cons a bs ih =>
      cases bs with
      | nil =>
          have hperiod := (faddeevWordPeriodsSlitPlane_singleton a τ).mp hτ
          exact faddeevS_denominator_ne_zero_of_not_mem_lattice
            (z + m * τ - n) τ hperiod
            ((isPeriodLatticePoint_add_int_mul_sub_int_iff τ z m n).not.mpr hz)
      | cons b bs =>
          obtain ⟨⟨hden, hperiod⟩, htail⟩ :=
            (faddeevWordPeriodsSlitPlane_cons_cons a b bs τ).mp hτ
          exact ⟨faddeevS_denominator_ne_zero_of_not_mem_lattice _ _ hperiod
              (by simpa only [Int.cast_zero, zero_mul, add_zero] using
                (not_isPeriodLatticePoint_div_fltDenominator_add
                  (letterWord (b :: bs)) hden hz 0 n)),
            ih 0 htail⟩
private lemma continuousAt_faddeevWordFactorMaps (w : List ℤ) (n : ℤ) {z τ : ℂ}
    (hden : fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0) :
    ContinuousAt (fun p : ℂ × ℂ =>
      p.1 / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) p.2 - n) (z, τ) ∧
      ContinuousAt (fun p : ℂ × ℂ => flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) p.2)
        (z, τ) := by
  let M : (Matrix (Fin 2) (Fin 2) ℤ) := letterWord w
  have hdenMap : ContinuousAt (fun p : ℂ × ℂ => fltDenominator M p.2) (z, τ) :=
    fltDenominator_tendsto M continuousAt_snd
  have hperiodMap : ContinuousAt (fun p : ℂ × ℂ => flt M p.2) (z, τ) :=
    flt_tendsto M continuousAt_snd hden
  exact ⟨(continuousAt_fst.div hdenMap hden).sub continuousAt_const, hperiodMap⟩
private lemma continuousAt_faddeevWord_comp {X : Type*} [TopologicalSpace X]
    {x : X} {a b : X → ℂ} (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (hp : b x ∈ Complex.slitPlane) (hg : barnesDoubleGammaInv (b x - a x) 1 (b x) ≠ 0) :
    ContinuousAt (fun p => faddeevS (a p) (b p)) x :=
  (continuousAt_faddeevS (z := a x) hp hg).comp (x := x)
    (f := fun p => (a p, b p)) (ha.prodMk hb)
private lemma continuousAt_faddeevWord_gamma_comp {X : Type*} [TopologicalSpace X]
    {x : X} {a b : X → ℂ} (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (hp : b x ∈ Complex.slitPlane) :
    ContinuousAt (fun p => barnesDoubleGammaInv (b p - a p) 1 (b p)) x :=
  (continuousAt_barnesDoubleGammaInv (z := b x - a x) hp).comp (x := x)
    (f := fun p => (b p - a p, b p)) ((hb.sub ha).prodMk hb)
set_option maxHeartbeats 500000 in
private lemma continuousAt_faddeevWordFactor (w : List ℤ) (n : ℤ) {z τ : ℂ}
    (hden : fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0)
    (hperiod : flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ ∈ Complex.slitPlane)
    (hgamma : barnesDoubleGammaInv
      (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ -
        (z / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)) 1
      (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≠ 0) :
    ContinuousAt (fun p : ℂ × ℂ =>
      faddeevS (p.1 / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) p.2 - n)
        (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) p.2)) (z, τ) := by
  obtain ⟨ha, hb⟩ := continuousAt_faddeevWordFactorMaps w n (z := z) hden
  exact continuousAt_faddeevWord_comp ha hb hperiod hgamma
set_option maxHeartbeats 500000 in
private lemma eventually_faddeevWordFactorGammaRegular (w : List ℤ) (n : ℤ) {z τ₀ : ℂ}
    (hden : fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ₀ ≠ 0)
    (hperiod : flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ₀ ∈ Complex.slitPlane)
    (hgamma : barnesDoubleGammaInv
      (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ₀ -
        (z / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ₀ - n)) 1
      (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ₀) ≠ 0) :
    ∀ᶠ τ in 𝓝 τ₀, barnesDoubleGammaInv
      (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ -
        (z / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)) 1
      (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≠ 0 := by
  obtain ⟨ha, hb⟩ := continuousAt_faddeevWordFactorMaps w n (z := z) hden
  have hc : ContinuousAt (fun p : ℂ × ℂ => barnesDoubleGammaInv
      (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) p.2 -
        (p.1 / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) p.2 - n)) 1
      (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) p.2)) (z, τ₀) := by
    exact continuousAt_faddeevWord_gamma_comp ha hb hperiod
  have hpair : Tendsto (fun τ : ℂ => (z, τ)) (𝓝 τ₀) (𝓝 (z, τ₀)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (hc.tendsto.comp hpair).eventually_ne hgamma
theorem eventually_faddeevWordGammaRegular (bs : List ℤ) (m n : ℤ) {z τ₀ : ℂ}
    (hτ₀ : FaddeevWordPeriodsSlitPlane bs τ₀) (hz : FaddeevWordGammaRegular bs m n z τ₀) :
    ∀ᶠ τ in 𝓝 τ₀, FaddeevWordGammaRegular bs m n z τ := by
  induction bs generalizing n with
  | nil => exact Filter.Eventually.of_forall (fun _ => trivial)
  | cons a bs ih =>
      cases bs with
      | nil =>
          have hperiod := (faddeevWordPeriodsSlitPlane_singleton a τ₀).mp hτ₀
          have ha : ContinuousAt (fun τ : ℂ => z + m * τ - n) τ₀ := by fun_prop
          have hb : ContinuousAt (fun τ : ℂ => τ) τ₀ := continuousAt_id
          have hc : ContinuousAt (fun τ : ℂ =>
              barnesDoubleGammaInv (τ - (z + m * τ - n)) 1 τ) τ₀ := by
            simpa only [Function.comp_def] using
              (continuousAt_barnesDoubleGammaInv hperiod).comp
                (f := fun τ : ℂ => (τ - (z + m * τ - n), τ)) ((hb.sub ha).prodMk hb)
          exact hc.eventually_ne hz
      | cons b bs =>
          obtain ⟨⟨hden, hperiod⟩, htail⟩ :=
            (faddeevWordPeriodsSlitPlane_cons_cons a b bs τ₀).mp hτ₀
          obtain ⟨hgamma, hgammaTail⟩ := hz
          have hfirst := eventually_faddeevWordFactorGammaRegular
            (b :: bs) n hden hperiod hgamma
          have hrest := ih 0 htail hgammaTail
          filter_upwards [hfirst, hrest] with τ hfirstτ hrestτ
          exact ⟨hfirstτ, hrestτ⟩
set_option maxHeartbeats 500000 in
theorem continuousAt_faddeevWord (bs : List ℤ) (m n : ℤ) {z τ : ℂ}
    (hτ : FaddeevWordPeriodsSlitPlane bs τ) (hz : FaddeevWordGammaRegular bs m n z τ) :
    ContinuousAt (fun p : ℂ × ℂ => faddeevWord bs m n p.1 p.2) (z, τ) := by
  induction bs generalizing n with
  | nil => exact continuousAt_const
  | cons a bs ih =>
      cases bs with
      | nil =>
          have hperiod := (faddeevWordPeriodsSlitPlane_singleton a τ).mp hτ
          have ha : ContinuousAt (fun p : ℂ × ℂ => p.1 + m * p.2 - n) (z, τ) :=
            (continuousAt_fst.add (continuousAt_const.mul continuousAt_snd)).sub
              continuousAt_const
          have hb : ContinuousAt (fun p : ℂ × ℂ => p.2) (z, τ) := continuousAt_snd
          simp only [faddeevWord_singleton]
          exact continuousAt_faddeevWord_comp ha hb hperiod hz
      | cons b bs =>
          obtain ⟨⟨hden, hperiod⟩, htail⟩ :=
            (faddeevWordPeriodsSlitPlane_cons_cons a b bs τ).mp hτ
          obtain ⟨hgamma, hgammaTail⟩ := hz
          have hfirst := continuousAt_faddeevWordFactor (b :: bs) n hden hperiod hgamma
          have hrest := ih 0 htail hgammaTail
          convert hfirst.mul hrest using 1
          funext p
          exact faddeevWord_cons_cons a b bs m n p.1 p.2
private lemma analyticAt_faddeevWordFactor (w : List ℤ) (n : ℤ) {z τ : ℂ}
    (hperiod : flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ ∈ Complex.slitPlane)
    (hgamma : barnesDoubleGammaInv
      (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ -
        (z / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)) 1
      (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≠ 0) :
    AnalyticAt ℂ (fun v : ℂ =>
      faddeevS (v / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)
        (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) z := by
  simpa only [Function.comp_def] using
    (analyticAt_faddeevS _ _ hperiod hgamma).comp
      (f := fun v : ℂ => v / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)
      (by fun_prop)
theorem analyticAt_faddeevWord (bs : List ℤ) (m n : ℤ) {z τ : ℂ}
    (hτ : FaddeevWordPeriodsSlitPlane bs τ) (hz : FaddeevWordGammaRegular bs m n z τ) :
    AnalyticAt ℂ (fun v => faddeevWord bs m n v τ) z := by
  induction bs generalizing n with
  | nil => exact analyticAt_const
  | cons a bs ih =>
      cases bs with
      | nil =>
          have hperiod := (faddeevWordPeriodsSlitPlane_singleton a τ).mp hτ
          simpa only [faddeevWord_singleton, Function.comp_def] using
            (analyticAt_faddeevS _ _ hperiod hz).comp
              (f := fun v : ℂ => v + m * τ - n) (by fun_prop)
      | cons b bs =>
          obtain ⟨⟨_, hperiod⟩, htail⟩ :=
            (faddeevWordPeriodsSlitPlane_cons_cons a b bs τ).mp hτ
          obtain ⟨hgamma, hgammaTail⟩ := hz
          have hfirst := analyticAt_faddeevWordFactor (b :: bs) n hperiod hgamma
          have hrest := ih 0 htail hgammaTail
          convert hfirst.mul hrest using 1
          funext v
          exact faddeevWord_cons_cons a b bs m n v τ
theorem meromorphicAt_faddeevWord (bs : List ℤ) (m n : ℤ) {τ : ℂ}
    (hτ : FaddeevWordPeriodsSlitPlane bs τ) (z : ℂ) :
    MeromorphicAt (fun w => faddeevWord bs m n w τ) z := by
  induction bs generalizing n with
  | nil => exact MeromorphicAt.const 1 z
  | cons a bs ih =>
      cases bs with
      | nil =>
          have hperiod := (faddeevWordPeriodsSlitPlane_singleton a τ).mp hτ
          simpa only [faddeevWord_singleton, Function.comp_def] using
            (meromorphicAt_faddeevS (z + m * τ - n) τ hperiod).comp_analyticAt
              (g := fun w : ℂ => w + m * τ - n) (by fun_prop)
      | cons b bs =>
          obtain ⟨⟨_, hperiod⟩, htail⟩ :=
            (faddeevWordPeriodsSlitPlane_cons_cons a b bs τ).mp hτ
          have hfirst := meromorphicAt_faddeevS_div_add _ hperiod
            (fltDenominator (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (-n) z
          have hrest := ih 0 htail
          convert hfirst.mul hrest using 1
          funext w
          exact faddeevWord_cons_cons a b bs m n w τ
theorem analyticAt_faddeevWord_of_ne_zero (bs : List ℤ) (m n : ℤ) {z τ : ℂ}
    (hτ : 0 < τ.im) (hz : faddeevWord bs m n z τ ≠ 0) :
    AnalyticAt ℂ (fun v => faddeevWord bs m n v τ) z := by
  exact analyticAt_faddeevWord bs m n (faddeevWordPeriodsSlitPlane_of_im_pos bs hτ)
    (faddeevWordGammaRegular_of_ne_zero bs m n z τ hz)
theorem eventually_analyticAt_faddeevWord (bs : List ℤ) (m n : ℤ) {z τ₀ : ℂ}
    (hτ₀ : FaddeevWordPeriodsSlitPlane bs τ₀) (hz : FaddeevWordGammaRegular bs m n z τ₀) :
    ∀ᶠ τ in 𝓝 τ₀, AnalyticAt ℂ (fun v => faddeevWord bs m n v τ) z := by
  filter_upwards [eventually_faddeevWordPeriodsSlitPlane bs hτ₀,
    eventually_faddeevWordGammaRegular bs m n hτ₀ hz] with τ hperiod hgamma
  exact analyticAt_faddeevWord bs m n hperiod hgamma
theorem eventually_faddeevModularUHP_eq_faddeevWord (bs : List ℤ) (hbs : bs ≠ [])
    (m n : ℤ) {τ₀ : ℂ} (hτ₀ : FaddeevWordPeriodsSlitPlane bs τ₀) (y : ℝ)
    (hy : ∀ k : ℤ, y ≠ k) (hγ : FaddeevWordGammaRegular bs m n y τ₀) :
    ∀ᶠ τ in 𝓝[{τ : ℂ | 0 < τ.im}] τ₀,
      faddeevModularUHP (letterWord bs) m n y τ = faddeevWord bs m n y τ := by
  have hproduct : ∀ᶠ τ in 𝓝[{τ : ℂ | 0 < τ.im}] τ₀,
      AnalyticAt ℂ (fun v => faddeevWord bs m n v τ) y :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (eventually_analyticAt_faddeevWord bs m n hτ₀ hγ)
  filter_upwards [self_mem_nhdsWithin, hproduct] with τ hτ hprod
  have hyτ := not_isPeriodLatticePoint_ofReal τ hτ.ne' y hy
  have hmodular := analyticAt_faddeevModularUHP_of_not_mem_lattice
    (letterWord bs) m n y τ hτ hyτ
  exact tendsto_nhds_unique_of_eventuallyEq
    (hmodular.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hprod.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (faddeevModularUHP_eventuallyEq_faddeevWord bs hbs m n y τ hτ)
end SIC
end
end

section
noncomputable section
open Filter Topology
open scoped MatrixGroups
namespace SIC
theorem faddeevWord_ne_zero_of_notMem (bs : List ℤ) (m n : ℤ) {z τ : ℂ}
    (hτ : FaddeevWordPeriodsSlitPlane bs τ) (hz : ¬ IsPeriodLatticePoint τ z) :
    faddeevWord bs m n z τ ≠ 0 := by
  induction bs generalizing n with
  | nil => simp [faddeevWord]
  | cons a bs ih =>
      cases bs with
      | nil =>
          have hperiod := (faddeevWordPeriodsSlitPlane_singleton a τ).mp hτ
          rw [faddeevWord_singleton]
          exact faddeevS_ne_zero_of_not_mem_lattice _ _ hperiod
            ((isPeriodLatticePoint_add_int_mul_sub_int_iff τ z m n).not.mpr hz)
      | cons b bs =>
          obtain ⟨⟨hden, hperiod⟩, htail⟩ :=
            (faddeevWordPeriodsSlitPlane_cons_cons a b bs τ).mp hτ
          rw [faddeevWord_cons_cons]
          exact mul_ne_zero (faddeevS_ne_zero_of_not_mem_lattice _ _ hperiod
            (by simpa only [Int.cast_zero, zero_mul, add_zero] using
              (not_isPeriodLatticePoint_div_fltDenominator_add
                (letterWord (b :: bs)) hden hz 0 n))) (ih 0 htail)
theorem meromorphicOrderAt_faddeevWord_eq_zero (bs : List ℤ) (m n : ℤ) {z τ : ℂ}
    (hτ : FaddeevWordPeriodsSlitPlane bs τ) (hz : ¬ IsPeriodLatticePoint τ z) :
    meromorphicOrderAt (fun w => faddeevWord bs m n w τ) z = 0 := by
  have han := analyticAt_faddeevWord bs m n hτ
    (faddeevWordGammaRegular_of_notMem bs m n hτ hz)
  have hn := faddeevWord_ne_zero_of_notMem bs m n hτ hz
  rw [han.meromorphicOrderAt_eq, (han.analyticOrderAt_eq_zero).2 hn]
  rfl
theorem eventually_faddeevWord_ne_zero (bs : List ℤ) (m n : ℤ) {τ : ℂ}
    (hτ : FaddeevWordPeriodsSlitPlane bs τ) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, faddeevWord bs m n w τ ≠ 0 := by
  have hf := meromorphicAt_faddeevWord bs m n hτ z
  have hfreq : ∃ᶠ w in 𝓝[≠] z, ¬ IsPeriodLatticePoint τ w :=
    Set.Countable.frequently_notMem_nhdsNE (countable_setOf_isPeriodLatticePoint τ) z
  apply (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hf).mp
  intro htop
  have hzero : (fun w => faddeevWord bs m n w τ) =ᶠ[𝓝[≠] z] (fun _ => 0) :=
    meromorphicOrderAt_eq_top_iff.mp htop
  have hnot : ∃ᶠ w in 𝓝[≠] z, faddeevWord bs m n w τ ≠ 0 :=
    hfreq.mono fun w hw => faddeevWord_ne_zero_of_notMem bs m n hτ hw
  exact hnot (hzero.mono fun w hw hn => hn hw)
private lemma meromorphicOrderAt_faddeevWord_singleton (b m n k l : ℤ) (τ : ℝ)
    (hτ : 0 < τ) (hirr : Irrational τ) :
    meromorphicOrderAt (fun w => faddeevWord [b] m n w τ) ((k : ℂ) * τ + l) =
      (((if k + m ≤ 0 then (1 : ℤ) else 0) -
        (if letterWord [b] 1 1 * k - letterWord [b] 1 0 * l + n ≤ 0
          then 1 else 0) : ℤ) : WithTop ℤ) := by
  have hfun : (fun w : ℂ => faddeevWord [b] m n w τ) =
      (fun w : ℂ => faddeevS (w / 1 + (m * τ - n)) τ) := by
    funext w
    simp only [faddeevWord_singleton, div_one]
    ring_nf
  rw [hfun, meromorphicOrderAt_faddeevS_div_add (τ : ℂ) 1
    (m * (τ : ℂ) - n) _ one_ne_zero]
  have harg : ((k : ℂ) * τ + l) / 1 + (m * τ - n) =
      (((k + m : ℤ) : ℂ) * τ + (l - n : ℤ)) := by
    push_cast
    ring_nf
  rw [harg, meromorphicOrderAt_faddeevS_real_lattice τ hτ hirr (k + m) (l - n)]
  have hlast : (0 ≤ l - n) ↔
      (letterWord [b] 1 1 * k - letterWord [b] 1 0 * l + n ≤ 0) := by
    simp only [letterWord_cons_apply_one, letterWord_nil]
    simp
  simp only [hlast]
private lemma meromorphicOrderAt_faddeevWord_cons_cons (a b : ℤ) (bs : List ℤ)
    (m n : ℤ) {τ : ℂ} (hτ : FaddeevWordPeriodsSlitPlane (a :: b :: bs) τ)
    (z : ℂ) :
    meromorphicOrderAt (fun w => faddeevWord (a :: b :: bs) m n w τ) z =
      meromorphicOrderAt (fun w => faddeevS
        (w / fltDenominator (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)
        (flt (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) z +
      meromorphicOrderAt (fun w => faddeevWord (b :: bs) m 0 w τ) z := by
  obtain ⟨⟨_, hperiod⟩, htail⟩ :=
    (faddeevWordPeriodsSlitPlane_cons_cons a b bs τ).mp hτ
  have hfirst := meromorphicAt_faddeevS_div_add _ hperiod
    (fltDenominator (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (-n) z
  have hrest := meromorphicAt_faddeevWord (b :: bs) m 0 htail z
  have hfun : (fun w => faddeevWord (a :: b :: bs) m n w τ) =
      (fun w => faddeevS
        (w / fltDenominator (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)
        (flt (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) *
      (fun w => faddeevWord (b :: bs) m 0 w τ) := by
    funext w
    exact faddeevWord_cons_cons a b bs m n w τ
  rw [hfun]
  exact meromorphicOrderAt_mul hfirst hrest
private lemma faddeevWord_factor_coordinates (w : List ℤ) (n k l : ℤ) {τ : ℝ}
    (hirr : Irrational τ) :
    (((k : ℂ) * τ + l) /
        fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) - n) =
      (((k * letterWord w 1 1 - l * letterWord w 1 0 : ℤ) : ℂ) *
          (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) +
        ((l * letterWord w 0 0 - k * letterWord w 0 1 - n : ℤ) : ℂ)) := by
  have hdenR := fltDenominator_ne_zero_of_irrational hirr (letterWord w)
  have hden : fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) ≠ 0 := by
    rw [← ofReal_fltDenominator]
    exact_mod_cast hdenR
  have hcoord : ((k : ℂ) * τ + l) /
        fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) =
      (((k * letterWord w 1 1 - l * letterWord w 1 0 : ℤ) : ℂ) *
        (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) +
        ((l * letterWord w 0 0 - k * letterWord w 0 1 : ℤ) : ℂ)) := by
    rw [ofReal_flt]
    convert intCast_add_intCast_mul_div_fltDenominator
      (letterWord w) (τ : ℂ) hden l k using 1 <;> ring_nf
  rw [hcoord]
  push_cast
  ring_nf
private lemma meromorphicOrderAt_faddeevWord_head (w : List ℤ) (n k l : ℤ) {τ : ℝ}
    (hirr : Irrational τ) (hpos : 0 < flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ) :
    meromorphicOrderAt (fun v => faddeevS
        (v / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) - n)
        (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) ((k : ℂ) * τ + l) =
      ((((if k * letterWord w 1 1 - l * letterWord w 1 0 ≤ 0 then (1 : ℤ) else 0) -
        (if n - (l * letterWord w 0 0 - k * letterWord w 0 1) ≤ 0
          then 1 else 0)) : ℤ) : WithTop ℤ) := by
  let W : SL(2, ℤ) := letterWord w
  let σ : ℝ := flt (W : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  have hdenR := fltDenominator_ne_zero_of_irrational hirr W
  have hden : fltDenominator (W : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) ≠ 0 := by
    rw [← ofReal_fltDenominator]
    exact_mod_cast hdenR
  have horder : meromorphicOrderAt (fun v => faddeevS
        (v / fltDenominator (W : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) - n)
        (flt (W : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) ((k : ℂ) * τ + l) =
      meromorphicOrderAt (fun v => faddeevS v (σ : ℂ))
        (((k : ℂ) * τ + l) / fltDenominator (W : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) - n) := by
    simpa only [σ, ofReal_flt, sub_eq_add_neg] using
      meromorphicOrderAt_faddeevS_div_add (σ : ℂ)
        (fltDenominator (W : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ)) (-n)
        ((k : ℂ) * τ + l) hden
  rw [show W = letterWord w from rfl] at horder
  rw [horder, faddeevWord_factor_coordinates w n k l hirr]
  rw [meromorphicOrderAt_faddeevS_real_lattice σ hpos (Irrational.flt hirr W)
    (k * W 1 1 - l * W 1 0) (l * W 0 0 - k * W 0 1 - n)]
  have hlast : (0 ≤ l * W 0 0 - k * W 0 1 - n) ↔
      (n - (l * W 0 0 - k * W 0 1) ≤ 0) := by omega
  simp only [W, hlast]
private lemma faddeevWord_indicator_cancellation (a : ℤ) (w : List ℤ)
    (m n k l : ℤ) :
    ((if k * letterWord w 1 1 - l * letterWord w 1 0 ≤ 0 then (1 : ℤ) else 0) -
      (if n - (l * letterWord w 0 0 - k * letterWord w 0 1) ≤ 0 then 1 else 0)) +
    ((if k + m ≤ 0 then (1 : ℤ) else 0) -
      (if letterWord w 1 1 * k - letterWord w 1 0 * l ≤ 0 then 1 else 0)) =
    ((if k + m ≤ 0 then (1 : ℤ) else 0) -
      (if letterWord (a :: w) 1 1 * k - letterWord (a :: w) 1 0 * l + n ≤ 0
        then 1 else 0)) := by
  have hmid : letterWord w 1 1 * k - letterWord w 1 0 * l =
      k * letterWord w 1 1 - l * letterWord w 1 0 := by ring_nf
  have hend : letterWord (a :: w) 1 1 * k - letterWord (a :: w) 1 0 * l + n =
      n - (l * letterWord w 0 0 - k * letterWord w 0 1) := by
    rw [letterWord_cons_apply_one, letterWord_cons_apply_one]
    ring_nf
  rw [hmid, hend]
  ring_nf
theorem meromorphicOrderAt_faddeevWord_real_lattice (bs : List ℤ) (hbs : bs ≠ [])
    (m n k l : ℤ) {τ : ℝ} (hirr : Irrational τ)
    (hpos : ∀ w ∈ bs.tail.tails, 0 < flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ) :
    meromorphicOrderAt (fun w => faddeevWord bs m n w τ) ((k : ℂ) * τ + l) =
      (((if k + m ≤ 0 then (1 : ℤ) else 0) -
        (if letterWord bs 1 1 * k - letterWord bs 1 0 * l + n ≤ 0 then 1 else 0) : ℤ) :
          WithTop ℤ) := by
  induction bs generalizing n with
  | nil => exact (hbs rfl).elim
  | cons a bs ih =>
      cases bs with
      | nil =>
          have hτ : 0 < τ := by
            simpa [letterWord_nil, flt_one] using hpos [] (by simp)
          exact meromorphicOrderAt_faddeevWord_singleton a m n k l τ hτ hirr
      | cons b bs =>
          have hheadpos : 0 < flt (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ :=
            hpos (b :: bs) (by simp)
          have htailpos : ∀ w ∈ (b :: bs).tail.tails,
              0 < flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
            intro w hw
            have hw' : w ∈ (a :: b :: bs).tail.tails := by
              simp only [List.tail_cons, List.tails_cons, List.mem_cons]
              exact Or.inr hw
            exact hpos w hw'
          have hτword :=
            faddeevWordPeriodsSlitPlane_of_irrational (a :: b :: bs) hirr hpos
          have hrest := ih (by simp) 0 htailpos
          rw [meromorphicOrderAt_faddeevWord_cons_cons a b bs m n hτword,
            meromorphicOrderAt_faddeevWord_head (b :: bs) n k l hirr hheadpos, hrest]
          simpa only [add_zero, ← WithTop.coe_add] using
            congrArg (fun v : ℤ => (v : WithTop ℤ))
              (faddeevWord_indicator_cancellation a (b :: bs) m n k l)
theorem meromorphicOrderAt_faddeevWord_pos_iff (bs : List ℤ) (hbs : bs ≠ [])
    (m n k l : ℤ) {τ : ℝ} (hirr : Irrational τ)
    (hpos : ∀ w ∈ bs.tail.tails, 0 < flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ) :
    0 < meromorphicOrderAt (fun w => faddeevWord bs m n w τ) ((k : ℂ) * τ + l) ↔
      k + m ≤ 0 ∧ 0 < letterWord bs 1 1 * k - letterWord bs 1 0 * l + n := by
  rw [meromorphicOrderAt_faddeevWord_real_lattice bs hbs m n k l hirr hpos]
  norm_cast
  split_ifs <;> simp_all [Int.subNatNat, not_le]
theorem meromorphicOrderAt_faddeevWord_neg_iff (bs : List ℤ) (hbs : bs ≠ [])
    (m n k l : ℤ) {τ : ℝ} (hirr : Irrational τ)
    (hpos : ∀ w ∈ bs.tail.tails, 0 < flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ) :
    meromorphicOrderAt (fun w => faddeevWord bs m n w τ) ((k : ℂ) * τ + l) < 0 ↔
      0 < k + m ∧ letterWord bs 1 1 * k - letterWord bs 1 0 * l + n ≤ 0 := by
  rw [meromorphicOrderAt_faddeevWord_real_lattice bs hbs m n k l hirr hpos]
  norm_cast
  split_ifs <;> simp_all [Int.subNatNat, not_le]
theorem meromorphicOrderAt_faddeevWord_ge_neg_one (bs : List ℤ) (hbs : bs ≠ [])
    (m n : ℤ) {τ : ℝ} (hirr : Irrational τ)
    (hpos : ∀ w ∈ bs.tail.tails, 0 < flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (z : ℂ) :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun w => faddeevWord bs m n w τ) z := by
  by_cases hlat : IsPeriodLatticePoint (τ : ℂ) z
  · rcases hlat with ⟨l, k, rfl⟩
    rw [show (l : ℂ) + (k : ℂ) * τ = (k : ℂ) * τ + l by ring_nf,
      meromorphicOrderAt_faddeevWord_real_lattice bs hbs m n k l hirr hpos]
    split_ifs <;> decide
  · have hτword := faddeevWordPeriodsSlitPlane_of_irrational bs hirr hpos
    rw [meromorphicOrderAt_faddeevWord_eq_zero bs m n hτword hlat]
    decide
end SIC
end
end

section
noncomputable section
open Filter Topology
open scoped MatrixGroups
namespace SIC
def faddeevWordContinued (bs : List ℤ) (m n : ℤ) (z τ : ℂ) : ℂ :=
  toMeromorphicNFAt (fun w => faddeevWord bs m n w τ) z z
private lemma meromorphicOn_faddeevWord (bs : List ℤ) (m n : ℤ) {τ : ℂ}
    (hτ : FaddeevWordPeriodsSlitPlane bs τ) :
    MeromorphicOn (fun w => faddeevWord bs m n w τ) Set.univ :=
  fun z _ => meromorphicAt_faddeevWord bs m n hτ z
theorem faddeevWordContinued_eq_toMeromorphicNFOn (bs : List ℤ) (m n : ℤ) {τ : ℂ}
    (hτ : FaddeevWordPeriodsSlitPlane bs τ) :
    (fun z => faddeevWordContinued bs m n z τ) =
      toMeromorphicNFOn (fun w => faddeevWord bs m n w τ) Set.univ := by
  funext z
  rw [faddeevWordContinued,
    toMeromorphicNFOn_eq_toMeromorphicNFAt
      (meromorphicOn_faddeevWord bs m n hτ) (Set.mem_univ z)]
theorem meromorphicNFAt_faddeevWordContinued (bs : List ℤ) (m n : ℤ) {τ : ℂ}
    (hτ : FaddeevWordPeriodsSlitPlane bs τ) (z : ℂ) :
    MeromorphicNFAt (fun w => faddeevWordContinued bs m n w τ) z := by
  rw [faddeevWordContinued_eq_toMeromorphicNFOn bs m n hτ]
  exact meromorphicNFOn_toMeromorphicNFOn _ _ (Set.mem_univ z)
theorem faddeevWord_eventuallyEq_continued (bs : List ℤ) (m n : ℤ) {τ : ℂ}
    (hτ : FaddeevWordPeriodsSlitPlane bs τ) (z : ℂ) :
    (fun w => faddeevWord bs m n w τ) =ᶠ[𝓝[≠] z]
      fun w => faddeevWordContinued bs m n w τ := by
  rw [faddeevWordContinued_eq_toMeromorphicNFOn bs m n hτ]
  exact (meromorphicOn_faddeevWord bs m n hτ
    |>.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z)).symm
theorem meromorphicOrderAt_faddeevWordContinued (bs : List ℤ) (m n : ℤ) {τ : ℂ}
    (hτ : FaddeevWordPeriodsSlitPlane bs τ) (z : ℂ) :
    meromorphicOrderAt (fun w => faddeevWordContinued bs m n w τ) z =
      meromorphicOrderAt (fun w => faddeevWord bs m n w τ) z := by
  rw [faddeevWordContinued_eq_toMeromorphicNFOn bs m n hτ,
    meromorphicOrderAt_toMeromorphicNFOn
      (meromorphicOn_faddeevWord bs m n hτ) (Set.mem_univ z)]
theorem faddeevWordContinued_eq_of_notMem (bs : List ℤ) (m n : ℤ) {z τ : ℂ}
    (hτ : FaddeevWordPeriodsSlitPlane bs τ) (hz : ¬ IsPeriodLatticePoint τ z) :
    faddeevWordContinued bs m n z τ = faddeevWord bs m n z τ := by
  unfold faddeevWordContinued
  rw [toMeromorphicNFAt_eq_self.mpr
    (analyticAt_faddeevWord bs m n hτ
      (faddeevWordGammaRegular_of_notMem bs m n hτ hz)).meromorphicNFAt]
private lemma analyticAt_faddeevS_zero_of_re_pos {σ : ℂ} (hσ : 0 < σ.re) :
    AnalyticAt ℂ (fun z => faddeevS z σ) 0 := by
  have hslit : σ ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hσ)
  exact analyticAt_faddeevS 0 σ hslit
    (by simpa using barnesDoubleGammaInv_ne_zero_of_re_pos σ σ hslit hσ.le hσ)
private lemma analyticAt_faddeevWord_zero (bs : List ℤ) {τ : ℝ}
    (hpos : ∀ w ∈ bs.tail.tails, 0 < flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ) :
    AnalyticAt ℂ (fun z => faddeevWord bs 0 0 z τ) 0 := by
  induction bs with
  | nil => exact analyticAt_const
  | cons a bs ih =>
      cases bs with
      | nil =>
          have hτ : 0 < τ := by
            simpa [letterWord_nil, flt_one] using hpos [] (by simp)
          simpa [faddeevWord_singleton] using
            (analyticAt_faddeevS_zero_of_re_pos
              (σ := (τ : ℂ)) (by simpa using hτ))
      | cons b bs =>
          have hheadpos : 0 < flt (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ :=
            hpos (b :: bs) (by simp)
          have htailpos : ∀ w ∈ (b :: bs).tail.tails,
              0 < flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ :=
            forall_tail_tails_of_cons a (b :: bs) hpos
          have hfirst : AnalyticAt ℂ (fun z : ℂ => faddeevS
              (z / fltDenominator (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) - 0)
              (flt (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) 0 := by
            have hσ : 0 < (flt (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ)).re := by
              simpa only [← ofReal_flt, Complex.ofReal_re] using hheadpos
            have hfactor : AnalyticAt ℂ
                (fun z => faddeevS z
                  (flt (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ)))
                ((fun z : ℂ => z /
                  fltDenominator (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ)) 0) := by
              simpa using analyticAt_faddeevS_zero_of_re_pos hσ
            simpa only [Int.cast_zero, sub_zero, Function.comp_def] using
              hfactor.comp
                (f := fun z : ℂ => z /
                  fltDenominator (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))
                (analyticAt_id.div_const)
          have hrest := ih htailpos
          convert hfirst.mul hrest using 1
          funext z
          simpa only [Pi.mul_apply, Int.cast_zero] using
            faddeevWord_cons_cons a b bs 0 0 z τ
theorem faddeevWordContinued_zero (bs : List ℤ) {τ : ℝ}
    (hpos : ∀ w ∈ bs.tail.tails, 0 < flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ) :
    faddeevWordContinued bs 0 0 0 τ = faddeevWord bs 0 0 0 τ := by
  unfold faddeevWordContinued
  rw [toMeromorphicNFAt_eq_self.mpr (analyticAt_faddeevWord_zero bs hpos).meromorphicNFAt]
theorem meromorphicOrderAt_faddeevWord_characteristic (bs : List ℤ) (hne : bs ≠ [])
    {τ : ℝ} (hirr : Irrational τ)
    (hpos : ∀ w ∈ bs.tail.tails, 0 < flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (r : Fin 2 → ℚ) (j : ℤ) :
    meromorphicOrderAt
        (fun w => faddeevWord bs (-nQPInt r (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) + j) j w τ)
        (fracSymplecticFormRat r τ : ℂ) = 0 := by
  by_cases hr : IsIntegralIndex r
  · obtain ⟨r₀, hr₀⟩ := hr 0
    obtain ⟨r₁, hr₁⟩ := hr 1
    let k : ℤ := r₁
    let l : ℤ := -r₀
    have hz : (fracSymplecticFormRat r τ : ℂ) =
        (k : ℂ) * (τ : ℂ) + l := by
      rw [fracSymplecticFormRat_of_isIntegralIndex hr (τ : ℂ), hr₀, hr₁]
      simp only [k, l, Rat.num_intCast, Int.cast_neg]
      ring
    have hN : nQPInt r (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) =
        letterWord bs 1 0 * l + (1 - letterWord bs 1 1) * k := by
      rw [nQPInt_of_isIntegralIndex hr, hr₀, hr₁]
      simp only [k, l, Rat.num_intCast]
      ring
    have hthreshold : k + (-nQPInt r (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) + j) =
        letterWord bs 1 1 * k - letterWord bs 1 0 * l + j := by
      rw [hN]
      ring
    rw [hz, meromorphicOrderAt_faddeevWord_real_lattice bs hne _ _ k l hirr hpos,
      hthreshold]
    simp
  · have hoff : ¬ IsPeriodLatticePoint (τ : ℂ) (fracSymplecticFormRat r τ : ℂ) := by
      simpa only [ofReal_fracSymplecticFormRat] using
        (isPeriodLatticePoint_fracSymplecticFormRat_iff hirr r).not.mpr hr
    exact meromorphicOrderAt_faddeevWord_eq_zero bs _ _
      (faddeevWordPeriodsSlitPlane_of_irrational bs hirr hpos) hoff
theorem faddeevWordContinued_characteristic_ne_zero (bs : List ℤ) (hne : bs ≠ [])
    {τ : ℝ} (hirr : Irrational τ)
    (hpos : ∀ w ∈ bs.tail.tails, 0 < flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (r : Fin 2 → ℚ) (j : ℤ) :
    faddeevWordContinued bs (-nQPInt r (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) + j) j
      (fracSymplecticFormRat r τ : ℂ) τ ≠ 0 := by
  have hτ := faddeevWordPeriodsSlitPlane_of_irrational bs hirr hpos
  apply (meromorphicNFAt_faddeevWordContinued bs _ _ hτ _
    |>.meromorphicOrderAt_eq_zero_iff).mp
  rw [meromorphicOrderAt_faddeevWordContinued bs _ _ hτ,
    meromorphicOrderAt_faddeevWord_characteristic bs hne hirr hpos r j]
theorem analyticAt_faddeevWordContinued_characteristic (bs : List ℤ) (hne : bs ≠ [])
    {τ : ℝ} (hirr : Irrational τ)
    (hpos : ∀ w ∈ bs.tail.tails, 0 < flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (r : Fin 2 → ℚ) (j : ℤ) :
    AnalyticAt ℂ
      (fun w => faddeevWordContinued bs (-nQPInt r (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) + j) j w τ)
      (fracSymplecticFormRat r τ : ℂ) := by
  have hτ := faddeevWordPeriodsSlitPlane_of_irrational bs hirr hpos
  have hnf := meromorphicNFAt_faddeevWordContinued bs
    (-nQPInt r (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) + j) j hτ
    (fracSymplecticFormRat r τ : ℂ)
  have horder := hnf.meromorphicOrderAt_eq_zero_iff.mpr
    (faddeevWordContinued_characteristic_ne_zero bs hne hirr hpos r j)
  exact hnf.meromorphicOrderAt_nonneg_iff_analyticAt.mp (by rw [horder])
theorem tendsto_faddeevWord_continued_characteristic (bs : List ℤ) (hne : bs ≠ [])
    {τ : ℝ} (hirr : Irrational τ)
    (hpos : ∀ w ∈ bs.tail.tails, 0 < flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (r : Fin 2 → ℚ) (j : ℤ) :
    Tendsto (fun w => faddeevWord bs (-nQPInt r (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) + j) j w τ)
      (𝓝[≠] (fracSymplecticFormRat r τ : ℂ))
      (𝓝 (faddeevWordContinued bs (-nQPInt r (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) + j) j
        (fracSymplecticFormRat r τ : ℂ) τ)) := by
  exact (analyticAt_faddeevWordContinued_characteristic bs hne hirr hpos r j)
    |>.continuousAt.tendsto |>.mono_left nhdsWithin_le_nhds |>.congr'
      (faddeevWord_eventuallyEq_continued bs _ _
        (faddeevWordPeriodsSlitPlane_of_irrational bs hirr hpos) _).symm
end SIC
end
end

section
noncomputable section
open Filter Topology
open scoped MatrixGroups
namespace SIC
private lemma faddeevWord_factor_denominator_ne_zero (w : List ℤ) (m n : ℤ) {z τ : ℂ}
    (hden : fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0)
    (hperiod : flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ ∈ Complex.slitPlane)
    (hz : ¬ IsPeriodLatticePoint τ z) :
    barnesDoubleGammaInv
      (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ -
        (z / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ +
          m * flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)) 1
      (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≠ 0 := by
  exact faddeevS_denominator_ne_zero_of_not_mem_lattice _ _ hperiod
    (not_isPeriodLatticePoint_div_fltDenominator_add (letterWord w) hden hz m n)
private theorem faddeevWord_cons_cons_eq_index_two (a b : ℤ) (m n k : ℤ) {z τ : ℂ}
    (hτ : FaddeevWordPeriodsSlitPlane [a, b] τ) (hz : ¬ IsPeriodLatticePoint τ z) :
    faddeevWord [a, b] m n z τ =
      faddeevS (z / fltDenominator (letterWord [b] : (Matrix (Fin 2) (Fin 2) ℤ)) τ +
          k * flt (letterWord [b] : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)
          (flt (letterWord [b] : (Matrix (Fin 2) (Fin 2) ℤ)) τ) *
        faddeevWord [b] m k z τ := by
  obtain ⟨⟨hden, hperiod⟩, htail⟩ :=
    (faddeevWordPeriodsSlitPlane_cons_cons a b [] τ).mp hτ
  have hτperiod := (faddeevWordPeriodsSlitPlane_singleton b τ).mp htail
  have hτ0 := Complex.slitPlane_ne_zero hτperiod
  have hJ : fltDenominator (letterWord [b] : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ := by
    rw [letterWord_singleton, fltDenominator_T_zpow_mul_S]
  have hF : flt (letterWord [b] : (Matrix (Fin 2) (Fin 2) ℤ)) τ = b - 1 / τ := by
    rw [letterWord_singleton, flt_T_zpow_mul_S b hτ0]
  have hu := faddeevWord_factor_denominator_ne_zero [b] (max k 0) n hden
    hperiod hz
  have hv := faddeevS_denominator_ne_zero_of_not_mem_lattice
    (z + m * τ - (min k 0 : ℤ)) τ hτperiod
    ((isPeriodLatticePoint_add_int_mul_sub_int_iff τ z m (min k 0)).not.mpr hz)
  have htransfer := faddeevS_transfer_int
    (z / fltDenominator (letterWord [b] : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)
    (z + m * τ) (flt (letterWord [b] : (Matrix (Fin 2) (Fin 2) ℤ)) τ) τ
    (-(n + m)) b k hperiod hτperiod (by rw [hF]; ring_nf)
    (by rw [hJ]; field_simp; push_cast; ring_nf)
    (by convert hu using 1; ring_nf) hv
  rw [faddeevWord_cons_cons, faddeevWord_singleton, faddeevWord_singleton]
  convert htransfer.symm using 1 <;> push_cast <;> ring_nf
private theorem faddeevWord_cons_cons_eq_index_tail (a b c : ℤ) (cs : List ℤ)
    (m n k : ℤ) {z τ : ℂ}
    (hτ : FaddeevWordPeriodsSlitPlane (a :: b :: c :: cs) τ)
    (hz : ¬ IsPeriodLatticePoint τ z) :
    faddeevWord (a :: b :: c :: cs) m n z τ =
      faddeevS (z / fltDenominator (letterWord (b :: c :: cs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ +
          k * flt (letterWord (b :: c :: cs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)
          (flt (letterWord (b :: c :: cs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ) *
        faddeevWord (b :: c :: cs) m k z τ := by
  obtain ⟨⟨hden, hperiod⟩, htail⟩ :=
    (faddeevWordPeriodsSlitPlane_cons_cons a b (c :: cs) τ).mp hτ
  obtain ⟨⟨hden', hperiod'⟩, _⟩ :=
    (faddeevWordPeriodsSlitPlane_cons_cons b c cs τ).mp htail
  have hσ' := Complex.slitPlane_ne_zero hperiod'
  have hJ := fltDenominator_letterWord_cons b (c :: cs) hden'
  have hF := flt_letterWord_cons b (c :: cs) hden' hσ'
  have hu := faddeevWord_factor_denominator_ne_zero (b :: c :: cs)
    (max k 0) n hden hperiod hz
  have hv := faddeevWord_factor_denominator_ne_zero (c :: cs)
    0 (min k 0) hden' hperiod' hz
  have htransfer := faddeevS_transfer_int
    (z / fltDenominator (letterWord (b :: c :: cs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)
    (z / fltDenominator (letterWord (c :: cs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (flt (letterWord (b :: c :: cs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (flt (letterWord (c :: cs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (-n) b k hperiod hperiod'
    (by rw [hF]; ring_nf) (by rw [hJ]; field_simp; push_cast; ring_nf)
    (by convert hu using 1; ring_nf) (by convert hv using 1; push_cast; ring_nf)
  rw [faddeevWord_cons_cons, faddeevWord_cons_cons, faddeevWord_cons_cons]
  convert congrArg (fun x : ℂ => x * faddeevWord (c :: cs) m 0 z τ)
    htransfer.symm using 1 <;> push_cast <;> ring_nf
theorem faddeevWord_cons_cons_eq_index (a b : ℤ) (bs : List ℤ) (m n k : ℤ) {z τ : ℂ}
    (hτ : FaddeevWordPeriodsSlitPlane (a :: b :: bs) τ) (hz : ¬ IsPeriodLatticePoint τ z) :
    faddeevWord (a :: b :: bs) m n z τ =
      faddeevS (z / fltDenominator (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ +
          k * flt (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)
          (flt (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ) *
        faddeevWord (b :: bs) m k z τ := by
  cases bs with
  | nil => exact faddeevWord_cons_cons_eq_index_two a b m n k hτ hz
  | cons c cs => exact faddeevWord_cons_cons_eq_index_tail a b c cs m n k hτ hz
theorem faddeevWord_index_add_one_left (bs : List ℤ) (hbs : bs ≠ []) (m n : ℤ) {z τ : ℂ}
    (hτ : FaddeevWordPeriodsSlitPlane bs τ) (hz : ¬ IsPeriodLatticePoint τ z) :
    faddeevWord bs (m + 1) n z τ *
        (1 - Complex.exp (2 * Real.pi * Complex.I * (z + m * τ))) =
      faddeevWord bs m n z τ := by
  induction bs generalizing n with
  | nil => contradiction
  | cons a bs ih =>
      cases bs with
      | nil =>
          have hperiod := (faddeevWordPeriodsSlitPlane_singleton a τ).mp hτ
          have hden := faddeevS_denominator_ne_zero_of_not_mem_lattice
            (z + (m + 1 : ℤ) * τ - n) τ hperiod
            ((isPeriodLatticePoint_add_int_mul_sub_int_iff τ z (m + 1) n).not.mpr hz)
          have hshift := faddeevS_add_tau (z + m * τ - n) τ hperiod (by
            convert hden using 1; push_cast; ring_nf)
          have hphase := exp_two_pi_I_eq_of_sub_intCast (z + m * τ - n)
            (z + m * τ) (-n) (by push_cast; ring_nf)
          simpa only [faddeevWord_singleton, hphase,
            show z + (m + 1 : ℤ) * τ - n = (z + m * τ - n) + τ by push_cast; ring_nf]
            using hshift
      | cons b bs =>
          obtain ⟨_, htail⟩ :=
            (faddeevWordPeriodsSlitPlane_cons_cons a b bs τ).mp hτ
          have hrest := ih (by simp) 0 htail
          rw [faddeevWord_cons_cons, faddeevWord_cons_cons]
          rw [← hrest]
          ring_nf
private lemma faddeevWord_head_phase (a : ℤ) (w : List ℤ) (n : ℤ) {z τ : ℂ}
    (hden : fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0)
    (hσ : flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I *
      ((z / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n) /
        flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) =
    Complex.exp (2 * Real.pi * Complex.I *
      (z / fltDenominator (letterWord (a :: w) : (Matrix (Fin 2) (Fin 2) ℤ)) τ +
        n * flt (letterWord (a :: w) : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) := by
  apply exp_two_pi_I_eq_of_sub_intCast _ _ (-(n * a))
  rw [fltDenominator_letterWord_cons a w hden, flt_letterWord_cons a w hden hσ]
  field_simp
  push_cast
  ring_nf
private theorem faddeevWord_index_add_one_right_singleton (a m n : ℤ) {z τ : ℂ}
    (hτ : FaddeevWordPeriodsSlitPlane [a] τ) (hz : ¬ IsPeriodLatticePoint τ z) :
    faddeevWord [a] m (n + 1) z τ =
      (1 - Complex.exp (2 * Real.pi * Complex.I *
        (z / fltDenominator (letterWord [a] : (Matrix (Fin 2) (Fin 2) ℤ)) τ +
          n * flt (letterWord [a] : (Matrix (Fin 2) (Fin 2) ℤ)) τ))) *
        faddeevWord [a] m n z τ := by
  have hperiod := (faddeevWordPeriodsSlitPlane_singleton a τ).mp hτ
  have hτ0 := Complex.slitPlane_ne_zero hperiod
  have hden := faddeevS_denominator_ne_zero_of_not_mem_lattice
    (z + m * τ - n) τ hperiod
    ((isPeriodLatticePoint_add_int_mul_sub_int_iff τ z m n).not.mpr hz)
  have hshift := faddeevS_add_one (z + m * τ - (n + 1 : ℤ)) τ hperiod
    (by convert hden using 1; push_cast; ring_nf)
  have hJ : fltDenominator (letterWord [a] : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ := by
    rw [letterWord_singleton, fltDenominator_T_zpow_mul_S]
  have hF : flt (letterWord [a] : (Matrix (Fin 2) (Fin 2) ℤ)) τ = a - 1 / τ := by
    rw [letterWord_singleton, flt_T_zpow_mul_S a hτ0]
  have hphase := exp_two_pi_I_eq_of_sub_intCast
    ((z + m * τ - n) / τ)
    (z / fltDenominator (letterWord [a] : (Matrix (Fin 2) (Fin 2) ℤ)) τ +
      n * flt (letterWord [a] : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (m - n * a) (by rw [hJ, hF]; field_simp; push_cast; ring_nf)
  rw [faddeevWord_singleton, faddeevWord_singleton]
  calc
    faddeevS (z + m * τ - (n + 1 : ℤ)) τ =
        faddeevS (z + m * τ - n) τ *
          (1 - Complex.exp (2 * Real.pi * Complex.I * ((z + m * τ - n) / τ))) := by
            convert hshift.symm using 1; push_cast; ring_nf
    _ = _ := by rw [hphase]; ring_nf
private theorem faddeevWord_index_add_one_right_cons (a b : ℤ) (bs : List ℤ)
    (m n : ℤ) {z τ : ℂ}
    (hτ : FaddeevWordPeriodsSlitPlane (a :: b :: bs) τ)
    (hz : ¬ IsPeriodLatticePoint τ z) :
    faddeevWord (a :: b :: bs) m (n + 1) z τ =
      (1 - Complex.exp (2 * Real.pi * Complex.I *
        (z / fltDenominator (letterWord (a :: b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ +
          n * flt (letterWord (a :: b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ))) *
        faddeevWord (a :: b :: bs) m n z τ := by
  obtain ⟨⟨hden, hperiod⟩, _⟩ :=
    (faddeevWordPeriodsSlitPlane_cons_cons a b bs τ).mp hτ
  have hgamma := faddeevWord_factor_denominator_ne_zero (b :: bs)
    0 n hden hperiod hz
  have hshift := faddeevS_add_one
    (z / fltDenominator (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ - (n + 1 : ℤ))
    (flt (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ) hperiod
    (by convert hgamma using 1; push_cast; ring_nf)
  have hphase := faddeevWord_head_phase a (b :: bs) n (z := z) hden
    (Complex.slitPlane_ne_zero hperiod)
  rw [faddeevWord_cons_cons, faddeevWord_cons_cons]
  calc
    faddeevS (z / fltDenominator (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ -
        (n + 1 : ℤ)) (flt (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ) *
        faddeevWord (b :: bs) m 0 z τ =
      (faddeevS (z / fltDenominator (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)
          (flt (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ) *
        (1 - Complex.exp (2 * Real.pi * Complex.I *
          ((z / fltDenominator (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n) /
            flt (letterWord (b :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ)))) *
        faddeevWord (b :: bs) m 0 z τ := by
          have hstep (x : ℂ) : x - ((n + 1 : ℤ) : ℂ) + 1 = x - n := by
            push_cast
            ring
          rw [hstep] at hshift
          rw [hshift]
    _ = _ := by rw [hphase]; ring_nf
theorem faddeevWord_index_add_one_right (bs : List ℤ) (hbs : bs ≠ []) (m n : ℤ) {z τ : ℂ}
    (hτ : FaddeevWordPeriodsSlitPlane bs τ) (hz : ¬ IsPeriodLatticePoint τ z) :
    faddeevWord bs m (n + 1) z τ =
      (1 - Complex.exp (2 * Real.pi * Complex.I *
        (z / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ +
          n * flt (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ))) *
        faddeevWord bs m n z τ := by
  cases bs with
  | nil => contradiction
  | cons a bs =>
      cases bs with
      | nil => exact faddeevWord_index_add_one_right_singleton a m n hτ hz
      | cons b bs => exact faddeevWord_index_add_one_right_cons a b bs m n hτ hz
theorem faddeevWord_indices_add (bs : List ℤ) (hbs : bs ≠ []) (m n k : ℤ) {z τ : ℂ}
    (hτ : FaddeevWordPeriodsSlitPlane bs τ) (hfix : flt (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ)
    (hz : ¬ IsPeriodLatticePoint τ z)
    (hphase : Complex.exp (2 * Real.pi * Complex.I * (z + m * τ)) =
      Complex.exp (2 * Real.pi * Complex.I *
        (z / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ + n * τ))) :
    faddeevWord bs (m + k) (n + k) z τ = faddeevWord bs m n z τ := by
  have hphase_shift (j : ℤ) :
      Complex.exp (2 * Real.pi * Complex.I * (z + (m + j) * τ)) =
      Complex.exp (2 * Real.pi * Complex.I *
        (z / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ +
          (n + j) * flt (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) := by
    calc
      _ = Complex.exp (2 * Real.pi * Complex.I * (z + m * τ)) *
          Complex.exp (2 * Real.pi * Complex.I * (j * τ)) := by
            rw [← Complex.exp_add]
            congr 1
            ring_nf
      _ = Complex.exp (2 * Real.pi * Complex.I *
            (z / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ + n * τ)) *
          Complex.exp (2 * Real.pi * Complex.I * (j * τ)) := by rw [hphase]
      _ = _ := by
        rw [← Complex.exp_add, hfix]
        congr 1
        ring_nf
  have hstep (j : ℤ) :
      faddeevWord bs (m + (j + 1)) (n + (j + 1)) z τ =
        faddeevWord bs (m + j) (n + j) z τ := by
    have hR := faddeevWord_index_add_one_right bs hbs (m + j + 1) (n + j) hτ hz
    have hL := faddeevWord_index_add_one_left bs hbs (m + j) (n + j) hτ hz
    calc
      _ = (1 - Complex.exp (2 * Real.pi * Complex.I *
            (z / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ +
              (n + j) * flt (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ))) *
          faddeevWord bs (m + j + 1) (n + j) z τ := by
            simpa only [add_assoc, Int.cast_add] using hR
      _ = faddeevWord bs (m + j + 1) (n + j) z τ *
            (1 - Complex.exp (2 * Real.pi * Complex.I * (z + (m + j) * τ))) := by
              rw [← hphase_shift j]; ring_nf
      _ = _ := by simpa only [add_assoc, Int.cast_add] using hL
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih => exact (hstep i).trans ih
  | pred i ih =>
      have hp := hstep (-(i : ℤ) - 1)
      have hp' : faddeevWord bs (m + -(i : ℤ)) (n + -(i : ℤ)) z τ =
          faddeevWord bs (m + (-(i : ℤ) - 1)) (n + (-(i : ℤ) - 1)) z τ := by
        simpa only [sub_add_cancel] using hp
      exact hp'.symm.trans ih
private lemma faddeevWord_factor_add_lattice (W : SL(2, ℤ)) (n p q : ℤ) {z τ : ℂ}
    (hden : fltDenominator (W : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0) :
    (z + p * τ + q) / fltDenominator (W : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n =
      z / fltDenominator (W : (Matrix (Fin 2) (Fin 2) ℤ)) τ +
        (p * W 1 1 - q * W 1 0) * flt (W : (Matrix (Fin 2) (Fin 2) ℤ)) τ -
          (n - (q * W 0 0 - p * W 0 1)) := by
  rw [show z + (p : ℂ) * τ + q = z + (q + (p : ℂ) * τ) by ring_nf, add_div, intCast_add_intCast_mul_div_fltDenominator W τ hden q p]
  push_cast
  ring_nf
private lemma letterWord_cons_shift_index (a : ℤ) (w : List ℤ) (n p q : ℤ) :
    n + p * letterWord (a :: w) 1 1 - q * letterWord (a :: w) 1 0 =
      n - (q * letterWord w 0 0 - p * letterWord w 0 1) := by
  rw [letterWord_cons_apply_one, letterWord_cons_apply_one]
  ring
private theorem faddeevWord_add_lattice_cons (a b : ℤ) (bs : List ℤ)
    (m n p q : ℤ) {z τ : ℂ}
    (hτ : FaddeevWordPeriodsSlitPlane (a :: b :: bs) τ)
    (hz : ¬ IsPeriodLatticePoint τ z)
    (hrest : faddeevWord (b :: bs) m 0 (z + p * τ + q) τ =
      faddeevWord (b :: bs) (m + p)
        (p * letterWord (b :: bs) 1 1 - q * letterWord (b :: bs) 1 0) z τ) :
    faddeevWord (a :: b :: bs) m n (z + p * τ + q) τ =
      faddeevWord (a :: b :: bs) (m + p)
        (n + p * letterWord (a :: b :: bs) 1 1 -
          q * letterWord (a :: b :: bs) 1 0) z τ := by
  let W := letterWord (b :: bs)
  let p' : ℤ := p * W 1 1 - q * W 1 0
  let q' : ℤ := q * W 0 0 - p * W 0 1
  obtain ⟨⟨hden, _⟩, _⟩ := (faddeevWordPeriodsSlitPlane_cons_cons a b bs τ).mp hτ
  have harg :
      (z + p * τ + q) / fltDenominator (W : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n =
        z / fltDenominator (W : (Matrix (Fin 2) (Fin 2) ℤ)) τ +
          p' * flt (W : (Matrix (Fin 2) (Fin 2) ℤ)) τ - (n - q') := by
    simpa only [p', q', Int.cast_sub, Int.cast_mul] using
      (faddeevWord_factor_add_lattice W n p q (z := z) hden)
  have hindex : n + p * letterWord (a :: b :: bs) 1 1 -
      q * letterWord (a :: b :: bs) 1 0 = n - q' :=
    letterWord_cons_shift_index a (b :: bs) n p q
  calc
    faddeevWord (a :: b :: bs) m n (z + p * τ + q) τ =
        faddeevS ((z + p * τ + q) / fltDenominator (W : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)
          (flt (W : (Matrix (Fin 2) (Fin 2) ℤ)) τ) *
          faddeevWord (b :: bs) m 0 (z + p * τ + q) τ :=
            faddeevWord_cons_cons a b bs m n _ τ
    _ = faddeevS (z / fltDenominator (W : (Matrix (Fin 2) (Fin 2) ℤ)) τ +
          p' * flt (W : (Matrix (Fin 2) (Fin 2) ℤ)) τ - (n - q'))
          (flt (W : (Matrix (Fin 2) (Fin 2) ℤ)) τ) *
          faddeevWord (b :: bs) (m + p) p' z τ := by
            rw [harg]
            exact congrArg _ hrest
    _ = faddeevWord (a :: b :: bs) (m + p)
          (n + p * letterWord (a :: b :: bs) 1 1 -
            q * letterWord (a :: b :: bs) 1 0) z τ := by
            rw [hindex]
            simpa only [Int.cast_sub] using
              (faddeevWord_cons_cons_eq_index a b bs (m + p) (n - q') p' hτ hz).symm
theorem faddeevWord_add_lattice (bs : List ℤ) (hbs : bs ≠ []) (m n p q : ℤ) {z τ : ℂ}
    (hτ : FaddeevWordPeriodsSlitPlane bs τ) (hz : ¬ IsPeriodLatticePoint τ z) :
    faddeevWord bs m n (z + p * τ + q) τ =
      faddeevWord bs (m + p) (n + p * letterWord bs 1 1 - q * letterWord bs 1 0) z τ := by
  induction bs generalizing m n p q with
  | nil => contradiction
  | cons a bs ih =>
      cases bs with
      | nil =>
          have hrow10 : letterWord [a] 1 0 = 1 := by
            simp
          have hrow11 : letterWord [a] 1 1 = 0 := by
            simp
          rw [faddeevWord_singleton, faddeevWord_singleton, hrow10, hrow11]
          push_cast
          ring_nf
      | cons b bs =>
          obtain ⟨_, htail⟩ :=
            (faddeevWordPeriodsSlitPlane_cons_cons a b bs τ).mp hτ
          exact faddeevWord_add_lattice_cons a b bs m n p q hτ hz
            (by simpa only [zero_add] using ih (by simp) m 0 p q htail)
theorem faddeevWord_index_add_one_left_eventuallyEq (bs : List ℤ) (hbs : bs ≠ [])
    (m n : ℤ) {τ : ℂ} (hτ : FaddeevWordPeriodsSlitPlane bs τ) (z : ℂ) :
    (fun w => faddeevWord bs (m + 1) n w τ *
        (1 - Complex.exp (2 * Real.pi * Complex.I * (w + m * τ)))) =ᶠ[𝓝[≠] z]
      (fun w => faddeevWord bs m n w τ) := by
  have hanalytic : AnalyticAt ℂ
      (fun w : ℂ => 1 - Complex.exp (2 * Real.pi * Complex.I * (w + m * τ))) z := by
    fun_prop
  exact MeromorphicAt.eventuallyEq_nhdsNE_of_countable
    ((meromorphicAt_faddeevWord bs (m + 1) n hτ z).mul hanalytic.meromorphicAt)
    (meromorphicAt_faddeevWord bs m n hτ z)
    (countable_setOf_isPeriodLatticePoint τ)
    (fun w hw => faddeevWord_index_add_one_left bs hbs m n hτ hw)
theorem faddeevWord_index_add_one_right_eventuallyEq (bs : List ℤ) (hbs : bs ≠ [])
    (m n : ℤ) {τ : ℂ} (hτ : FaddeevWordPeriodsSlitPlane bs τ) (z : ℂ) :
    (fun w => faddeevWord bs m (n + 1) w τ) =ᶠ[𝓝[≠] z]
      (fun w => (1 - Complex.exp (2 * Real.pi * Complex.I *
        (w / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ +
          n * flt (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ))) * faddeevWord bs m n w τ) := by
  have hanalytic : AnalyticAt ℂ
      (fun w : ℂ => 1 - Complex.exp (2 * Real.pi * Complex.I *
        (w / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ +
          n * flt (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ))) z := by
    fun_prop
  exact MeromorphicAt.eventuallyEq_nhdsNE_of_countable
    (meromorphicAt_faddeevWord bs m (n + 1) hτ z)
    (hanalytic.meromorphicAt.mul (meromorphicAt_faddeevWord bs m n hτ z))
    (countable_setOf_isPeriodLatticePoint τ)
    (fun w hw => faddeevWord_index_add_one_right bs hbs m n hτ hw)
theorem faddeevWord_add_lattice_eventuallyEq (bs : List ℤ) (hbs : bs ≠ [])
    (m n p q : ℤ) {τ : ℂ} (hτ : FaddeevWordPeriodsSlitPlane bs τ) (z : ℂ) :
    (fun w => faddeevWord bs m n (w + p * τ + q) τ) =ᶠ[𝓝[≠] z]
      (fun w => faddeevWord bs (m + p)
        (n + p * letterWord bs 1 1 - q * letterWord bs 1 0) w τ) := by
  have hcomp :=
    (meromorphicAt_faddeevWord bs m n hτ (z + p * τ + q)).comp_analyticAt
      (g := fun w : ℂ => w + p * τ + q) (by fun_prop)
  exact MeromorphicAt.eventuallyEq_nhdsNE_of_countable hcomp
    (meromorphicAt_faddeevWord bs (m + p)
      (n + p * letterWord bs 1 1 - q * letterWord bs 1 0) hτ z)
    (countable_setOf_isPeriodLatticePoint τ)
    (fun w hw => faddeevWord_add_lattice bs hbs m n p q hτ hw)
end SIC
end
end

section
namespace SIC
variable {K : Type*} [Field K] [NumberField K]
structure IsSplitLinePair (p : ℕ) (I : Submodule ℤ K) (J : Fin 2 → Submodule ℤ K) : Prop where
  le : ∀ i, I ≤ J i
  relIndex_eq : ∀ i, I.toAddSubgroup.relIndex (J i).toAddSubgroup = p
  inf_le : J 0 ⊓ J 1 ≤ I
  mem_sup : ∀ y : K, (p : K) * y ∈ I → y ∈ J 0 ⊔ J 1
  mul_mem : ∀ i (a : K), (∀ x ∈ I, a * x ∈ I) → ∀ y ∈ J i, a * y ∈ J i
omit [NumberField K] in
theorem int_mul_mem_iff_dvd {p : ℕ} [Fact p.Prime] {I : Submodule ℤ K} {w : K}
    (hpw : (p : K) * w ∈ I) (hw : w ∉ I) (m : ℤ) : (m : K) * w ∈ I ↔ (p : ℤ) ∣ m := by
  let q : K ⧸ I.toAddSubgroup := QuotientAddGroup.mk w
  have hpq : p • q = 0 := by
    rw [← QuotientAddGroup.mk_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).2 (by simpa [nsmul_eq_mul] using hpw)
  have hnq : q ≠ 0 := by
    intro hz
    exact hw ((QuotientAddGroup.eq_zero_iff w).1 hz)
  have hq : addOrderOf q = p := (addOrderOf_eq_prime_iff).2 ⟨hpq, hnq⟩
  rw [← hq, addOrderOf_dvd_iff_zsmul_eq_zero]
  change (m : K) * w ∈ I ↔ m • q = 0
  rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]
  simp only [zsmul_eq_mul]
  rfl
omit [NumberField K] in
theorem pow_mul_sub_mem_of_mul_sub_mem {I J : Submodule ℤ K} {a : K}
    (ha : ∀ x ∈ I, a * x ∈ I) {t : ℤ} (ht : ∀ y ∈ J, a * y - t * y ∈ I) (k : ℕ) {y : K}
    (hy : y ∈ J) : a ^ k * y - (t : K) ^ k * y ∈ I := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ := ha _ ih
    have h₂ := I.smul_mem (t ^ k : ℤ) (ht y hy)
    convert I.add_mem h₁ h₂ using 1; simp only [pow_succ, zsmul_eq_mul, Int.cast_pow]; ring
namespace IsSplitLinePair
variable {p : ℕ} {I : Submodule ℤ K} {J : Fin 2 → Submodule ℤ K} (hJ : IsSplitLinePair p I J)
include hJ
omit [NumberField K] in
theorem prime_mul_mem (i : Fin 2) {y : K} (hy : y ∈ J i) : (p : K) * y ∈ I := by
  let H : AddSubgroup (J i).toAddSubgroup :=
    I.toAddSubgroup.comap (J i).toAddSubgroup.subtype
  have hcard : Nat.card ((J i).toAddSubgroup ⧸ H) = p := hJ.relIndex_eq i
  let q : (J i).toAddSubgroup ⧸ H := QuotientAddGroup.mk ⟨y, hy⟩
  have hzero : p • q = 0 :=
    (addOrderOf_dvd_iff_nsmul_eq_zero).1 (hcard ▸ addOrderOf_dvd_natCard q)
  have hm : p • (⟨y, hy⟩ : (J i).toAddSubgroup) ∈ H := by
    apply (QuotientAddGroup.eq_zero_iff _).1
    change (QuotientAddGroup.mk (p • (⟨y, hy⟩ : (J i).toAddSubgroup)) :
      (J i).toAddSubgroup ⧸ H) = 0
    rw [QuotientAddGroup.mk_nsmul]
    exact hzero
  change p • y ∈ I at hm
  simpa only [nsmul_eq_mul] using hm
omit [NumberField K] in
theorem exists_mem_notMem [Fact p.Prime] (i : Fin 2) : ∃ w ∈ J i, w ∉ I := by
  by_contra h
  push Not at h
  have hle : (J i).toAddSubgroup ≤ I.toAddSubgroup := fun y hy => h y hy
  have hidx : I.toAddSubgroup.relIndex (J i).toAddSubgroup = 1 :=
    AddSubgroup.relIndex_eq_one.2 hle
  exact (Fact.out : p.Prime).ne_one ((hJ.relIndex_eq i).symm.trans hidx)
omit [NumberField K] in
theorem exists_int_sub_mem [Fact p.Prime] {i : Fin 2} {w : K} (hw : w ∈ J i) (hwI : w ∉ I)
    {y : K} (hy : y ∈ J i) : ∃ m : ℤ, y - m * w ∈ I := by
  let H : AddSubgroup (J i).toAddSubgroup :=
    I.toAddSubgroup.comap (J i).toAddSubgroup.subtype
  have hcard : Nat.card ((J i).toAddSubgroup ⧸ H) = p := hJ.relIndex_eq i
  let qw : (J i).toAddSubgroup ⧸ H := QuotientAddGroup.mk ⟨w, hw⟩
  have hqw : qw ≠ 0 := by
    intro hz
    exact hwI ((QuotientAddGroup.eq_zero_iff _).1 hz)
  have htop : AddSubgroup.zmultiples qw = ⊤ :=
    zmultiples_eq_top_of_prime_card hcard hqw
  have hqy : (QuotientAddGroup.mk (⟨y, hy⟩ : (J i).toAddSubgroup) :
      (J i).toAddSubgroup ⧸ H) ∈ AddSubgroup.zmultiples qw := by rw [htop]; trivial
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 hqy
  refine ⟨m, ?_⟩
  have heq : (QuotientAddGroup.mk (⟨y, hy⟩ : (J i).toAddSubgroup) :
      (J i).toAddSubgroup ⧸ H) =
      QuotientAddGroup.mk (m • (⟨w, hw⟩ : (J i).toAddSubgroup)) := by
    simpa only [QuotientAddGroup.mk_zsmul] using hm.symm
  have hsub := (QuotientAddGroup.eq_iff_sub_mem).1 heq
  change y - m • w ∈ I at hsub
  simpa only [zsmul_eq_mul] using hsub
omit [NumberField K] in
private theorem components_mem {r₀ r₁ : ℤ} {y₀ y₁ : K}
    (hy₀ : y₀ ∈ J 0) (hy₁ : y₁ ∈ J 1)
    (h : (r₀ : K) * y₀ + (r₁ : K) * y₁ ∈ I) :
    (r₀ : K) * y₀ ∈ I ∧ (r₁ : K) * y₁ ∈ I := by
  have h₀J : (r₀ : K) * y₀ ∈ J 0 := by
    simpa only [zsmul_eq_mul] using (J 0).smul_mem r₀ hy₀
  have h₁J : (r₁ : K) * y₁ ∈ J 1 := by
    simpa only [zsmul_eq_mul] using (J 1).smul_mem r₁ hy₁
  have h₀J₁ : (r₀ : K) * y₀ ∈ J 1 := by
    convert (J 1).sub_mem (hJ.le 1 h) h₁J using 1; abel
  have h₀ : (r₀ : K) * y₀ ∈ I := hJ.inf_le ⟨h₀J, h₀J₁⟩
  refine ⟨h₀, ?_⟩
  convert I.sub_mem h h₀ using 1; abel
omit [NumberField K] in
theorem dvd_of_add_mem [Fact p.Prime] {w : Fin 2 → K} (hw : ∀ i, w i ∈ J i)
    (hwI : ∀ i, w i ∉ I) {m : Fin 2 → ℤ} (hm : (m 0 : K) * w 0 + m 1 * w 1 ∈ I) :
    ∀ i, (p : ℤ) ∣ m i := by
  obtain ⟨hx0, hx1⟩ := hJ.components_mem (hw 0) (hw 1) hm
  intro i
  fin_cases i
  · exact (int_mul_mem_iff_dvd (hJ.prime_mul_mem 0 (hw 0)) (hwI 0) (m 0)).1 hx0
  · exact (int_mul_mem_iff_dvd (hJ.prime_mul_mem 1 (hw 1)) (hwI 1) (m 1)).1 hx1
omit [NumberField K] in
theorem exists_scalar [Fact p.Prime] {a : K} (ha : ∀ x ∈ I, a * x ∈ I) :
    ∃ t : Fin 2 → ℤ, ∀ i, ∀ y ∈ J i, a * y - t i * y ∈ I := by
  have hscalar (i : Fin 2) : ∃ t : ℤ, ∀ y ∈ J i, a * y - t * y ∈ I := by
    obtain ⟨w, hw, hwI⟩ := hJ.exists_mem_notMem i
    obtain ⟨t, ht⟩ := hJ.exists_int_sub_mem hw hwI (hJ.mul_mem i a ha w hw)
    refine ⟨t, fun y hy => ?_⟩
    obtain ⟨m, hm⟩ := hJ.exists_int_sub_mem hw hwI hy
    have h₁ := ha _ hm
    have h₂ := I.smul_mem m ht
    have h₃ := I.smul_mem t hm
    convert I.sub_mem (I.add_mem h₁ h₂) h₃ using 1
    simp only [zsmul_eq_mul]
    ring
  classical
  exact ⟨fun i => (hscalar i).choose, fun i => (hscalar i).choose_spec⟩
omit [NumberField K] in
private theorem int_mul_mem_of_dvd {i : Fin 2} {y : K} (hy : y ∈ J i) {m : ℤ}
    (hm : (p : ℤ) ∣ m) : (m : K) * y ∈ I := by
  obtain ⟨n, rfl⟩ := hm
  have hp := hJ.prime_mul_mem i hy
  convert I.smul_mem n hp using 1
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  ring
private theorem lattice_ne_bot [Fact p.Prime] : I ≠ ⊥ := by
  have hpK : (p : K) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  intro hbot
  obtain ⟨w, hw, hwI⟩ := hJ.exists_mem_notMem 0
  have hpw := hJ.prime_mul_mem 0 hw
  rw [hbot] at hpw hwI
  simp only [Submodule.mem_bot] at hpw hwI
  exact hwI ((mul_eq_zero.mp hpw).resolve_left hpK)
omit hJ in
private theorem integral_trace_norm (hIne : I ≠ ⊥) (hI : I.FG) {a : K}
    (ha : ∀ x ∈ I, a * x ∈ I) :
    ∃ T N : ℤ, (T : ℚ) = Algebra.trace ℚ K a ∧ (N : ℚ) = Algebra.norm ℚ a := by
  have haint : IsIntegral ℤ a :=
    isIntegral_of_smul_mem_submodule I hIne hI a (by simpa only [smul_eq_mul] using ha)
  obtain ⟨T, hT⟩ := (IsIntegrallyClosed.isIntegral_iff).1
    (Algebra.isIntegral_trace (L := ℚ) (F := K) haint)
  obtain ⟨N, hN⟩ := (IsIntegrallyClosed.isIntegral_iff).1
    (Algebra.isIntegral_norm (L := K) (K := ℚ) haint)
  exact ⟨T, N, hT, hN⟩
private theorem scalar_root_dvd [Fact p.Prime] (hfin : Module.finrank ℚ K = 2)
    {a : K} (ha : ∀ x ∈ I, a * x ∈ I) {t : Fin 2 → ℤ}
    (ht : ∀ i, ∀ y ∈ J i, a * y - t i * y ∈ I) (T N : ℤ)
    (hT : (T : ℚ) = Algebra.trace ℚ K a) (hN : (N : ℚ) = Algebra.norm ℚ a)
    (i : Fin 2) : (p : ℤ) ∣ t i ^ 2 - T * t i + N := by
  have hTK : (T : K) = ((Algebra.trace ℚ K) a : K) := by exact_mod_cast hT
  have hNK : (N : K) = ((Algebra.norm ℚ) a : K) := by exact_mod_cast hN
  have hpoly : a ^ 2 = (T : K) * a - (N : K) := by
    rw [sq_eq_trace_mul_sub_norm hfin a, ← hTK, ← hNK]
  obtain ⟨w, hw, hwI⟩ := hJ.exists_mem_notMem i
  have hpow := pow_mul_sub_mem_of_mul_sub_mem ha (ht i) 2 hw
  have hsm := I.smul_mem T (ht i w hw)
  have heq : a ^ 2 * w = (T : K) * (a * w) - (N : K) * w := by
    rw [hpoly]
    ring
  have hmem : ((t i ^ 2 - T * t i + N : ℤ) : K) * w ∈ I := by
    convert I.add_mem (I.neg_mem hpow) hsm using 1
    simp only [zsmul_eq_mul, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow]
    rw [heq]
    ring
  exact (int_mul_mem_iff_dvd (hJ.prime_mul_mem i hw) hwI _).1 hmem
omit hJ in
private theorem trace_eq_of_uniform_scalar [Fact p.Prime]
    (hfin : Module.finrank ℚ K = 2) (hIne : I ≠ ⊥) (hI : I.FG)
    {a : K} {s : ℤ} (hs : ∀ y : K, (p : K) * y ∈ I → a * y - (s : K) * y ∈ I) :
    ∃ U : ℤ, Algebra.trace ℚ K a = ((2 * s + p * U : ℤ) : ℚ) := by
  have hpK : (p : K) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let θ : K := (a - (s : K)) / (p : K)
  have hθeq : a = (s : K) + (p : K) * θ := by
    dsimp [θ]
    field_simp
    ring
  have hθstable : ∀ x ∈ I, θ * x ∈ I := by
    intro x hx
    have hy : (p : K) * (x / (p : K)) ∈ I := by
      convert hx using 1
      field_simp
    have h := hs (x / (p : K)) hy
    convert h using 1
    dsimp [θ]
    field_simp
  obtain ⟨U, _, hU, _⟩ := integral_trace_norm hIne hI hθstable
  change (U : ℚ) = Algebra.trace ℚ K θ at hU
  have htr : (Algebra.trace ℚ K) a =
      2 * (s : ℚ) + (p : ℚ) * (Algebra.trace ℚ K) θ := by
    rw [hθeq, map_add]
    have hts : (s : K) = algebraMap ℚ K (s : ℚ) := by
      simp only [eq_ratCast, Rat.cast_intCast]
    rw [hts, Algebra.trace_algebraMap]
    have hps : (p : K) * θ = (p : ℚ) • θ := by
      rw [Rat.smul_def]
      norm_cast
    rw [hps, map_smul, hfin]
    simp only [nsmul_eq_mul, smul_eq_mul]
    ring
  refine ⟨U, ?_⟩
  rw [htr, ← hU]
  push_cast
  ring
private theorem trace_sub_sum_dvd_of_eq_scalar [Fact p.Prime]
    (hfin : Module.finrank ℚ K = 2) (hIne : I ≠ ⊥) (hI : I.FG)
    {a : K} {t : Fin 2 → ℤ} (ht : ∀ i, ∀ y ∈ J i, a * y - t i * y ∈ I)
    (T : ℤ) (hT : (T : ℚ) = Algebra.trace ℚ K a)
    (hdiff : (p : ℤ) ∣ t 1 - t 0) : (p : ℤ) ∣ T - t 0 - t 1 := by
  have hscalar : ∀ y : K, (p : K) * y ∈ I → a * y - (t 0 : K) * y ∈ I := by
    intro y hy
    obtain ⟨y₀, hy₀, y₁, hy₁, hadd⟩ := Submodule.mem_sup.1 (hJ.mem_sup y hy)
    have h₁div := hJ.int_mul_mem_of_dvd hy₁ hdiff
    have h₁scalar : a * y₁ - (t 0 : K) * y₁ ∈ I := by
      convert I.add_mem (ht 1 y₁ hy₁) h₁div using 1
      push_cast
      ring
    rw [← hadd]
    convert I.add_mem (ht 0 y₀ hy₀) h₁scalar using 1; ring
  obtain ⟨U, hU⟩ := trace_eq_of_uniform_scalar hfin hIne hI hscalar
  have hTq : (T : ℚ) = ((2 * t 0 + p * U : ℤ) : ℚ) := by rw [hT, hU]
  have hTint : T = 2 * t 0 + p * U := by exact_mod_cast hTq
  obtain ⟨k, hk⟩ := hdiff
  refine ⟨U - k, ?_⟩
  linear_combination hTint - hk
theorem exists_trace_norm_eq [Fact p.Prime] (hfin : Module.finrank ℚ K = 2) (hI : I.FG)
    {a : K} (ha : ∀ x ∈ I, a * x ∈ I) {t : Fin 2 → ℤ}
    (ht : ∀ i, ∀ y ∈ J i, a * y - t i * y ∈ I) :
    ∃ u w : ℤ, Algebra.trace ℚ K a = ((t 0 + t 1 + p * u : ℤ) : ℚ) ∧
      Algebra.norm ℚ a = ((t 0 * t 1 + p * w : ℤ) : ℚ) := by
  have hIne : I ≠ ⊥ := hJ.lattice_ne_bot
  obtain ⟨T, N, hT, hN⟩ := integral_trace_norm hIne hI ha
  have hroot (i : Fin 2) : (p : ℤ) ∣ t i ^ 2 - T * t i + N :=
    hJ.scalar_root_dvd hfin ha ht T N hT hN i
  have hTdiv : (p : ℤ) ∣ T - t 0 - t 1 := by
    by_cases hne : ¬ (p : ℤ) ∣ t 0 - t 1
    · have hprime : Prime (p : ℤ) := by
        rw [Int.prime_iff_natAbs_prime]
        simpa using (Fact.out : p.Prime)
      have hfactor : (p : ℤ) ∣ (t 0 - t 1) * (t 0 + t 1 - T) := by
        convert dvd_sub (hroot 0) (hroot 1) using 1; ring
      have hsumdiv : (p : ℤ) ∣ t 0 + t 1 - T :=
        (hprime.dvd_mul.1 hfactor).resolve_left hne
      convert dvd_neg.mpr hsumdiv using 1; ring
    · have hdiff : (p : ℤ) ∣ t 1 - t 0 := by
        convert dvd_neg.mpr (not_not.mp hne) using 1; ring
      exact hJ.trace_sub_sum_dvd_of_eq_scalar hfin hIne hI ht T hT hdiff
  obtain ⟨u, hu⟩ := hTdiv
  obtain ⟨v, hv⟩ := hroot 0
  have hTeq : T = t 0 + t 1 + p * u := by linear_combination hu
  have hNeq : N = t 0 * t 1 + p * (v + t 0 * u) := by
    linear_combination hv + t 0 * hu
  refine ⟨u, v + t 0 * u, ?_, ?_⟩
  · rw [← hT]; exact_mod_cast hTeq
  · rw [← hN]; exact_mod_cast hNeq
omit [NumberField K] hJ in
private theorem mem_of_int_mul_mem [Fact p.Prime] {w : K} (hpw : (p : K) * w ∈ I)
    {m : ℤ} (hmw : (m : K) * w ∈ I) (hm : ¬ (p : ℤ) ∣ m) : w ∈ I := by
  by_contra hw
  exact hm ((int_mul_mem_iff_dvd hpw hw m).1 hmw)
omit [NumberField K] in
theorem mem_or_mem_of_mul_sub_mem [Fact p.Prime] {a : K} {t : Fin 2 → ℤ}
    (ht : ∀ i, ∀ y ∈ J i, a * y - t i * y ∈ I) (hne : ¬ (p : ℤ) ∣ t 0 - t 1) {y : K}
    (hy : (p : K) * y ∈ I) {c : ℤ} (hc : a * y - c * y ∈ I) : y ∈ J 0 ∨ y ∈ J 1 := by
  obtain ⟨y₀, hy₀, y₁, hy₁, hadd⟩ := Submodule.mem_sup.1 (hJ.mem_sup y hy)
  have hlin : ((t 0 - c : ℤ) : K) * y₀ + ((t 1 - c : ℤ) : K) * y₁ ∈ I := by
    convert I.sub_mem hc (I.add_mem (ht 0 y₀ hy₀) (ht 1 y₁ hy₁)) using 1
    rw [← hadd]
    push_cast
    ring
  obtain ⟨h₀, h₁⟩ := hJ.components_mem hy₀ hy₁ hlin
  by_cases hd₀ : (p : ℤ) ∣ t 0 - c
  · have hd₁ : ¬ (p : ℤ) ∣ t 1 - c := by
      intro hd₁
      apply hne
      convert dvd_sub hd₀ hd₁ using 1; ring
    left
    have hy₁I := mem_of_int_mul_mem (hJ.prime_mul_mem 1 hy₁) h₁ hd₁
    rw [← hadd]
    exact (J 0).add_mem hy₀ (hJ.le 0 hy₁I)
  · right
    have hy₀I := mem_of_int_mul_mem (hJ.prime_mul_mem 0 hy₀) h₀ hd₀
    rw [← hadd]
    exact (J 1).add_mem (hJ.le 1 hy₀I) hy₁
omit [NumberField K] in
theorem mem_of_mul_mem [Fact p.Prime] {a : K} {t : Fin 2 → ℤ}
    (ht : ∀ i, ∀ y ∈ J i, a * y - t i * y ∈ I) (h0 : ¬ (p : ℤ) ∣ t 0)
    (h1 : ¬ (p : ℤ) ∣ t 1) {y : K} (hy : (p : K) * y ∈ I) (hay : a * y ∈ I) : y ∈ I := by
  obtain ⟨y₀, hy₀, y₁, hy₁, hadd⟩ := Submodule.mem_sup.1 (hJ.mem_sup y hy)
  have hlin : (t 0 : K) * y₀ + (t 1 : K) * y₁ ∈ I := by
    convert I.sub_mem hay (I.add_mem (ht 0 y₀ hy₀) (ht 1 y₁ hy₁)) using 1
    rw [← hadd]
    ring
  obtain ⟨ht₀, ht₁⟩ := hJ.components_mem hy₀ hy₁ hlin
  have hy₀I := mem_of_int_mul_mem (hJ.prime_mul_mem 0 hy₀) ht₀ h0
  have hy₁I := mem_of_int_mul_mem (hJ.prime_mul_mem 1 hy₁) ht₁ h1
  rw [← hadd]
  exact I.add_mem hy₀I hy₁I
omit [NumberField K] in
theorem mul_mem_of_dvd {a : K} {t : Fin 2 → ℤ} (ht : ∀ i, ∀ y ∈ J i, a * y - t i * y ∈ I)
    (h0 : (p : ℤ) ∣ t 0) (h1 : (p : ℤ) ∣ t 1) {y : K} (hy : (p : K) * y ∈ I) : a * y ∈ I := by
  obtain ⟨y₀, hy₀, y₁, hy₁, hadd⟩ := Submodule.mem_sup.1 (hJ.mem_sup y hy)
  have h₀ := hJ.int_mul_mem_of_dvd hy₀ h0
  have h₁ := hJ.int_mul_mem_of_dvd hy₁ h1
  have ha₀ : a * y₀ ∈ I := by
    convert I.add_mem (ht 0 y₀ hy₀) h₀ using 1; ring
  have ha₁ : a * y₁ ∈ I := by
    convert I.add_mem (ht 1 y₁ hy₁) h₁ using 1; ring
  rw [← hadd, mul_add]
  exact I.add_mem ha₀ ha₁
end IsSplitLinePair
end SIC
end
