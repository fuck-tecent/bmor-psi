import Conjectures.Tfc.Tf081.TrialTest
import Conjectures.Tfc.Tf081.DataRegular

/- Adapted from Tf082SmoothTests.GroundProfile. The moving coefficients
k force the common limiting slope to be t/r. -/
open MeasureTheory Metric Set Function Filter Topology Real TF082Q
noncomputable section
namespace TF081

theorem trial_lower {k e s : ℕ → ℝ} {r t : ℝ} {u : ℕ → X → ℝ} (y : ℕ → X)
    (hk : Tendsto k atTop (𝓝 r)) (he : Tendsto e atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t)) (ht : 0 < t)
    (hd : ∀ j, 1/2 ≤ k j ∧ k j ≤ 2 ∧ 0 < e j ∧ e j < 1/2 ∧ 0 < s j ∧ tuple (k j) (e j) (s j) (u j))
    {f : X → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hn : ∀ x, 0 ≤ f x) (hA : area f = 1) (hE : Ent f = 0) {a : ℝ} (ha : a < F (t/r) f) :
    ∀ᶠ j in atTop, a < Real.log (quotient (k j) (e j) (s j)
      (density (2/(2-e j)) (u j) (y j))) / (k j * (e j)^2) := by
  obtain ⟨hp,hl⟩ := test_quotient hk he hs ht (fun j => (hd j).1) (fun j => (hd j).2.2.1) hf hc hA hE
  filter_upwards [hp,hl.eventually_const_lt ha] with j hj hj'
  obtain ⟨hk₀,hk₁,hj₀,hj₁,hj₂,hj₃⟩ := hd j
  exact lt_of_lt_of_le hj' (div_le_div_of_nonneg_right (Real.log_le_log hj
    (test_le_density hk₀ hk₁ hj₀ hj₁ hj₂ hj₃ (y j) hf.continuous hc hn hA))
      (mul_nonneg (by linarith) (sq_nonneg _)))

theorem lower_all {a b t z : ℝ} {k e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (ha : 0 < a) (hk : Tendsto k atTop (𝓝 z)) (he : Tendsto e atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (hd : data a b k e s u y) {g : X → ℝ} (hg : TF082.valid g) {r : ℝ} (hr : r < F (t/z) g) :
    ∀ᶠ j in atTop, r < scaled k e s u y j := by
  have ht : 0 < t := ha.trans_le (ge_of_tendsto' hs fun j => (hd j).2.2.2.2.1)
  obtain ⟨f,hf,hdf,hc,hn,hv⟩ := TF082.Approx.approximate (κ := κ) (t := t/z) hg hr
  refine trial_lower (u := u) y hk he hs ht ?_ (hdf 1) hc hn hf.2.2.2.2.1 hf.2.2.2.2.2.1 hv
  intro j
  obtain ⟨ha₀,hb₀,h₁,h₂,h₃,_,h₄,_⟩ := hd j
  exact ⟨ha₀,hb₀,h₁,h₂,ha.trans_le h₃,h₄⟩

theorem lower_sup {a b t z : ℝ} {k e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (ha : 0 < a) (hk : Tendsto k atTop (𝓝 z)) (he : Tendsto e atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (hd : data a b k e s u y) :
    ∀ r < S (t/z), ∀ᶠ j in atTop, r < scaled k e s u y j := by
  intro r hr
  have hn : {c : ℝ | ∃ f, TF082.valid f ∧ c = F (t/z) f}.Nonempty :=
    ⟨_,_,(profile_regular ha hd 0).1,rfl⟩
  obtain ⟨_,⟨f,hf,rfl⟩,hh⟩ := exists_lt_of_lt_csSup hn hr
  exact lower_all ha hk he hs hd hf hh

theorem lower_liminf {a b t z : ℝ} {k e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (ha : 0 < a) (hk : Tendsto k atTop (𝓝 z)) (he : Tendsto e atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (hd : data a b k e s u y) (hu : IsCoboundedUnder (· ≥ ·) atTop (scaled k e s u y)) :
    S (t/z) ≤ liminf (scaled k e s u y) atTop := by
  apply le_of_forall_lt_imp_le_of_dense
  exact fun r hr => le_liminf_of_le hu ((lower_sup ha hk he hs hd r hr).mono fun _ h => h.le)

theorem upper_suffices {a b t z : ℝ} {k e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (ha : 0 < a) (hk : Tendsto k atTop (𝓝 z)) (he : Tendsto e atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (hd : data a b k e s u y)
    (hu : ∀ r > S (t/z), ∀ᶠ j in atTop, scaled k e s u y j < r) :
    Tendsto (scaled k e s u y) atTop (𝓝 (S (t/z))) :=
  tendsto_order.mpr ⟨lower_sup ha hk he hs hd,hu⟩


open TF082 (valid centered decreasing optimizer_centered)

theorem lower_upper_max {a b t z : ℝ} {k e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (ha : 0 < a) (hk : Tendsto k atTop (𝓝 z)) (he : Tendsto e atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (hd : data a b k e s u y) {sub : ℕ → ℕ} (hsub : StrictMono sub)
    {f : X → ℝ} (hu : ∀ r : ℝ, F (t/z) f < r → ∀ᶠ n in atTop, scaled k e s u y (sub n) < r) :
    ∀ g, valid g → F (t/z) g ≤ F (t/z) f := by
  intro g hg
  by_contra! h
  obtain ⟨r,h₁,h₂⟩ := exists_between h
  have hlow := hsub.tendsto_atTop.eventually (lower_all ha hk he hs hd hg h₂)
  obtain ⟨n,hl,hh⟩ := (hlow.and (hu r h₁)).exists
  exact hl.not_ge hh.le

theorem finish {a b t z : ℝ} {k e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (ha : 0 < a) (hk : Tendsto k atTop (𝓝 z)) (he : Tendsto e atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (hd : data a b k e s u y)
    (hupper : ∀ (sub : ℕ → ℕ), StrictMono sub →
      ∃ (j : ℕ → ℕ) (f : X → ℝ), StrictMono j ∧ valid f ∧ decreasing f ∧
        Tendsto (fun n => eLpNorm (fun x => profile e u y (sub (j n)) x - f x)
          (ENNReal.ofReal 2) volume) atTop (𝓝 0) ∧
        (∀ᵐ x ∂volume, Tendsto (fun n => profile e u y (sub (j n)) x) atTop (𝓝 (f x))) ∧
        (∀ r : ℝ, F (t/z) f < r → ∀ᶠ n in atTop, scaled k e s u y (sub (j n)) < r)) :
    Tendsto (scaled k e s u y) atTop (𝓝 (S (t/z))) ∧
    (∀ sub : ℕ → ℕ, StrictMono sub → ∃ (k : ℕ → ℕ) (g : X → ℝ), StrictMono k ∧
      (valid g ∧ centered g ∧ ∀ f, valid f → F (t/z) f ≤ F (t/z) g) ∧
      Tendsto (fun n => eLpNorm (fun x => profile e u y (sub (k n)) x - g x)
        (ENNReal.ofReal 2) volume) atTop (𝓝 0) ∧
      (∀ᵐ x ∂volume, Tendsto (fun n => profile e u y (sub (k n)) x) atTop (𝓝 (g x)))) := by
  have ht : 0 < t := ha.trans_le (ge_of_tendsto' hs fun j => (hd j).2.2.2.2.1)
  constructor
  · apply upper_suffices ha hk he hs hd
    intro r hr
    by_contra h
    obtain ⟨sub,hsub,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
    obtain ⟨j,f,hj,hf,_,_,_,hu⟩ := hupper sub hsub
    have hm := lower_upper_max ha hk he hs hd (hsub.comp hj) (f := f) hu
    rw [TF082.Seq.max_value hf hm] at hr
    obtain ⟨n,hn⟩ := (hu r hr).exists
    exact hbad (j n) hn
  · intro sub hsub
    obtain ⟨j,f,hj,hf,hr,h₂,hl,hu⟩ := hupper sub hsub
    have hm := lower_upper_max ha hk he hs hd (hsub.comp hj) (f := f) hu
    have hc := optimizer_centered (κ := TF082Q.κ) (div_pos ht (lt_of_lt_of_le (by norm_num) (ge_of_tendsto' hk fun j => (hd j).1))) hf hr hm
    exact ⟨j,f,hj,⟨hf,hc,hm⟩,h₂,hl⟩


end TF081
