import Conjectures.Legendre.RichertWeightFloor.SieveWindow
import Conjectures.Legendre.RichertWeightFloor.SharpGood
import Conjectures.Legendre.RichertWeightFloor.Leaf
import Conjectures.Legendre.RichertWeightFloor.PrimeEndpoint
import Conjectures.Legendre.RichertWeightFloor.Cousin

section SieveEndpointPart

open Filter Finset Dyadic2k.RI IwaniecLaborde
open scoped Topology

namespace LegendreFloor.Sieve

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem endpoint_fixed {P : ι → ℝ} {ρ R τ a K ε : ℝ} {f : Family ι}
    {upper : Bool} (hτ : 0 < τ) (hτ' : τ < 1/1000) (hρ : 0 < ρ)
    (hcov : Cover τ (ballBox P ρ) R) (hP : ∀ i, 0 < P i) (hR : 0 ≤ R)
    (hε : 0 < ε) (hf : Regular P ρ f)
    (hweight : ∀ᶠ n : ℕ in atTop, ∃ g : AF,
      DivBound g 1 ∧ (∀ d, g d ≠ 0 → size n d ≤ R) ∧
      (∀ m, m ≠ 0 →
        let b : ℝ := if m.Coprime (IwaniecLaborde.primorial (leafCutoff a n)) then 1 else 0
        if upper then b ≤ divisorSum g m else divisorSum g m ≤ b) ∧
      (if upper then L n * mass n g else -(L n * mass n g)) ≤ K) :
    ∀ᶠ n : ℕ in atTop, (if upper then 1 else -1) * score n (f n) a ≤ K + ε := by
  classical
  let U : ι → ℝ := fun i => (ballBox P ρ i).2
  have hU (i : ι) : 0 ≤ U i := by dsimp [U, ballBox]; linarith [hP i]
  have hsum := hcov.sum_le hτ.le hR (fun i => by dsimp [ballBox]; linarith)
  change (∑ i, U i) + R ≤ 1 at hsum
  have hU1 : (∑ i, U i) ≤ 1 := by linarith
  have hR1 : R ≤ 1 := by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hU i]
  obtain ⟨c, hc, hreg⟩ := hf
  obtain ⟨γ, hγ, hbil⟩ := sharp_good τ hτ hτ' (Fintype.card ι + 1 + 1)
  let B := splitCost ι
  have hB : 0 < B := by
    have hcard : 0 < Fintype.card (Finset ι × Bool) := Fintype.card_pos
    dsimp only [B, splitCost]
    exact_mod_cast hcard
  have hob := Asymptotics.isLittleO_iff.mp (isLittleO_log_rpow_atTop hγ)
    (show 0 < c * ε / B by positivity)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hreg, hbil, hweight, X_tendsto.eventually hob]
    with n hn hreg hbil hweight hlog
  obtain ⟨g, hgb, hgc, hgp, hgm⟩ := hweight
  let F := ∏ i, f n i
  let T := ∏ i, mass n (f n i)
  have hT : c ≤ T := hreg.2
  have hT0 := hc.trans_le hT
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hX := x_gt hn
  have hX0 := zero_lt_one.trans hX
  have hL : 0 < L n := Real.log_pos hX
  have hden : 0 < (2 * (n : ℝ)) * T := by positivity
  have hpos : Positive F := positive_prod (fun i => (hreg.1 i).1)
  have hloc : ∀ i, Located n (ballBox P ρ i) (f n i) := fun i => (hreg.1 i).2.2
  have hfs : ∀ d, F d ≠ 0 → size n d ≤ ∑ i, U i :=
    fun d hd => (located_prod hloc Finset.univ d hd).2
  have hFshort : Short n F := short_of_size hn (fun d h => (hfs d h).trans hU1)
  have hgshort : Short n g := short_of_size hn (fun d h => (hgc d h).trans hR1)
  have hFgshort : Short n (F*g) := by
    apply short_of_size hn
    intro d hd
    obtain ⟨u,v,rfl,hu,hv⟩ := factors_of_mul_ne hd
    rw [size_mul (index_ne_zero hu) (index_ne_zero hv)]
    exact (add_le_add (hfs _ hu) (hgc _ hv)).trans hsum
  have hFmass : mass n F = T := mass_prod hn hU hU1 (fun i d hd => (hloc i d hd).2)
  have hpair : PairEstimate n τ (Fintype.card ι + 1 + 1) ((n : ℝ) * X n ^ (-γ)) := hbil
  have hrem : |residue n (F*g)| ≤ B * (n * X n ^ (-γ)) :=
    hcov.residue_bound hn hpair (f n) (fun i => (hreg.1 i).2.1) hloc g hgb hgc
  change ‖L n‖ ≤ c * ε / B * ‖X n ^ γ‖ at hlog
  rw [Real.norm_of_nonneg hL.le, Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at hlog
  have hdecay : L n * X n ^ (-γ) ≤ c * ε / B := by
    have hh := mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hX0.le (-γ))
    rw [mul_assoc, ← Real.rpow_add hX0, add_neg_cancel, Real.rpow_zero, mul_one] at hh
    exact hh
  have htail : L n * |residue n (F*g)| ≤ (2 * (n : ℝ) * T) * ε := by
    calc
      _ ≤ L n * (B * (n * X n ^ (-γ))) := mul_le_mul_of_nonneg_left hrem hL.le
      _ = (L n * X n ^ (-γ)) * (B * n) := by ring
      _ ≤ (c * ε / B) * (B * n) := mul_le_mul_of_nonneg_right hdecay (by positivity)
      _ = c * n * ε := by field_simp
      _ ≤ (2 * (n : ℝ) * T) * ε := by
        apply mul_le_mul_of_nonneg_right _ hε.le
        nlinarith [mul_le_mul_of_nonneg_right hT hn0.le, mul_nonneg hn0.le hT0.le]
  cases upper
  · have hpp : ∀ m, m ≠ 0 → divisorSum g m ≤
        (if Nat.Coprime m (IwaniecLaborde.primorial (leafCutoff a n)) then 1 else 0 : ℝ) := by
      intro m hm
      simpa only [Bool.false_eq_true, ite_false] using hgp m hm
    have hs := sieve_lower hpos hFshort hgshort hFgshort hpp
    rw [hFmass] at hs
    change -(L n * mass n g) ≤ K at hgm
    rw [ite_eq_right (by decide : ¬ false = true), neg_one_mul, score, ← neg_div]
    change -(L n * sift n (leafCutoff a n) F) / (2 * n * T) ≤ K + ε
    apply (div_le_iff₀ hden).2
    have hneg := mul_le_mul_of_nonneg_left (neg_le_abs (residue n (F*g))) hL.le
    nlinarith only [mul_le_mul_of_nonneg_left hs hL.le,
      mul_le_mul_of_nonneg_right hgm hden.le, hneg, htail]
  · have hpp : ∀ m, m ≠ 0 →
        (if Nat.Coprime m (IwaniecLaborde.primorial (leafCutoff a n)) then 1 else 0 : ℝ)
          ≤ divisorSum g m := by
      intro m hm
      simpa only [ite_true] using hgp m hm
    have hs := sieve_upper hpos hFshort hgshort hFgshort hpp
    rw [hFmass] at hs
    change L n * mass n g ≤ K at hgm
    rw [ite_eq_left (rfl : true = true), one_mul, score]
    change L n * sift n (leafCutoff a n) F / (2 * n * T) ≤ K + ε
    apply (div_le_iff₀ hden).2
    have habs := mul_le_mul_of_nonneg_left (le_abs_self (residue n (F*g))) hL.le
    nlinarith only [mul_le_mul_of_nonneg_left hs hL.le,
      mul_le_mul_of_nonneg_right hgm hden.le, habs, htail]

private theorem endpoint_radius {z ρ A ε : ℝ} {M : ℝ → ℝ}
    (hz : 0 < z) (hρ : 0 < ρ) (hzA : z < A) (hε : 0 < ε) (hM : ContinuousAt M z) :
    ∃ d, 0 < d ∧ d ≤ ρ ∧ ∀ a : ℝ, |a-z| < d → 0 < a ∧ a < A ∧ |M a-M z| < ε := by
  obtain ⟨b, hb, hclose⟩ := Metric.continuousAt_iff.mp hM ε hε
  let d := min ρ (min (z/2) (min ((A-z)/2) b))
  refine ⟨d, lt_min hρ (lt_min (by positivity) (lt_min (by linarith) hb)), min_le_left _ _,
    fun a ha => ?_⟩
  have hdz : d ≤ z/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hdA : d ≤ (A-z)/2 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hdb : d ≤ b := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hal,hau⟩ := abs_lt.mp ha
  refine ⟨by linarith, by linarith, ?_⟩
  simpa only [Real.dist_eq] using hclose
    (by rw [Real.dist_eq]; exact ha.trans_le hdb : dist a z < b)

theorem bound_upper_leaf {P : ι → ℝ} {z τ ρ R : ℝ}
    (hτ : 0 < τ) (hτ' : τ < 1/1000) (hρ : 0 < ρ) (hcov : Cover τ (ballBox P ρ) R)
    (hP : ∀ i, 0 < P i) (hz : 0 < z) (hR : 1 < R/z) :
    Bound P z 1 (upperMain R z) := by
  have hzR : z < R := by simpa using (lt_div_iff₀ hz).mp hR
  have hR0 := hz.trans hzR
  have hsum := hcov.sum_le hτ.le hR0.le (fun i => by dsimp [ballBox]; linarith)
  have hR1 : R ≤ 1 := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      (show 0 ≤ (ballBox P ρ i).2 by dsimp [ballBox]; linarith [hP i])]
  intro ε hε
  have hcont : ContinuousAt (upperMain R) z :=
    upperMain_continuousAt continuousAt_const continuousAt_id hR0 hz
  obtain ⟨d, hd, hdρ, hnear⟩ := endpoint_radius hz hρ hzR (show 0 < ε/3 by positivity) hcont
  refine ⟨d, hd, fun f hf a ha => ?_⟩
  obtain ⟨ha0, haR, hclose⟩ := hnear a ha
  have hleaf := leaf_upper ha0 (by simpa using (lt_div_iff₀ ha0).mpr (by simpa using haR)) hR1
    (show 0 < ε/3 by positivity)
  have hweights : ∀ᶠ n : ℕ in atTop, ∃ g : AF,
      DivBound g 1 ∧ (∀ d, g d ≠ 0 → size n d ≤ R) ∧
      (∀ m, m ≠ 0 → (if m.Coprime (IwaniecLaborde.primorial (leafCutoff a n)) then 1 else 0 : ℝ)
        ≤ divisorSum g m) ∧ L n * mass n g ≤ upperMain R a + ε/3 := hleaf
  have hb := endpoint_fixed (upper := true) hτ hτ' hρ hcov hP hR0.le
    (show 0 < ε/3 by positivity) (hf.mono hdρ) hweights
  filter_upwards [hb] with n hn
  simp only [ite_true] at hn
  linarith only [hn, (abs_lt.mp hclose).2]

theorem bound_lower_leaf {P : ι → ℝ} {z τ ρ R : ℝ}
    (hτ : 0 < τ) (hτ' : τ < 1/1000) (hρ : 0 < ρ) (hcov : Cover τ (ballBox P ρ) R)
    (hP : ∀ i, 0 < P i) (hz : 0 < z) (hR : 2 ≤ R/z) :
    Bound P z (-1) (-lowerMain R z) := by
  have hR0 : 0 < R := by have := (le_div_iff₀ hz).mp hR; linarith
  rcases eq_or_lt_of_le hR with hEq | hlt
  · have hzmain : lowerMain R z = 0 := by
      unfold lowerMain
      rw [← hEq, leafLowerProfile_at_two, mul_zero]
    intro ε hε
    refine ⟨ρ,hρ,fun f hf a ha => ?_⟩
    obtain ⟨c, hc, hf⟩ := hf
    filter_upwards [hf, eventually_ge_atTop (2 : ℕ)] with n hn hN
    have hT : 0 ≤ ∏ i, mass n (f n i) := (hc.trans_le hn.2).le
    have hL : 0 ≤ L n := Real.log_nonneg (x_gt hN).le
    have hs : 0 ≤ sift n ⌈X n ^ a⌉₊ (∏ i, f n i) :=
      (positive_prod fun i => (hn.1 i).1).sift_nonneg _ _
    have hscore : 0 ≤ score n (f n) a := by unfold score; positivity
    rw [hzmain]
    linarith
  have hzR : z < R/2 := by have hh := (lt_div_iff₀ hz).mp hlt; linarith
  have hsum := hcov.sum_le hτ.le hR0.le (fun i => by dsimp [ballBox]; linarith)
  have hR1 : R ≤ 1 := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      (show 0 ≤ (ballBox P ρ i).2 by dsimp [ballBox]; linarith [hP i])]
  intro ε hε
  have hcont : ContinuousAt (lowerMain R) z :=
    lowerMain_continuousAt continuousAt_const continuousAt_id hR0 hz
  obtain ⟨d, hd, hdρ, hnear⟩ := endpoint_radius hz hρ hzR (show 0 < ε/3 by positivity) hcont
  refine ⟨d, hd, fun f hf a ha => ?_⟩
  obtain ⟨ha0, haR, hclose⟩ := hnear a ha
  have hleaf := leaf_lower ha0 ((le_div_iff₀ ha0).mpr (by linarith)) hR1
    (show 0 < ε/3 by positivity)
  have hweights : ∀ᶠ n : ℕ in atTop, ∃ g : AF,
      DivBound g 1 ∧ (∀ d, g d ≠ 0 → size n d ≤ R) ∧
      (∀ m, m ≠ 0 → divisorSum g m ≤
        (if m.Coprime (IwaniecLaborde.primorial (leafCutoff a n)) then 1 else 0 : ℝ)) ∧
      -(L n * mass n g) ≤ -lowerMain R a + ε/3 := by
    filter_upwards [hleaf] with n hn
    obtain ⟨g, hg, hs, hp, hm⟩ := hn
    exact ⟨g, hg, hs, hp, by change lowerMain R a - ε/3 ≤ L n * mass n g at hm; linarith⟩
  have hb := endpoint_fixed (upper := false) hτ hτ' hρ hcov hP hR0.le
    (show 0 < ε/3 by positivity) (hf.mono hdρ) hweights
  filter_upwards [hb] with n hn
  simp only [Bool.false_eq_true, ite_false] at hn
  linarith only [hn, (abs_lt.mp hclose).1]

end

end LegendreFloor.Sieve

end SieveEndpointPart

section SieveStepPart

open Filter Finset
open scoped Topology

namespace LegendreFloor.Sieve
noncomputable section

variable {ι : Type} [Fintype ι] {P : ι → ℝ} {f : Family ι} {δ u v t : ℝ}

def localLimit (P : ι → ℝ) : Filter (ℕ × (ι → AF)) where
  sets := {s | ∃ ρ : ℝ, 0 < ρ ∧ ∀ f : Family ι, Regular P ρ f →
    ∀ᶠ n : ℕ in atTop, (n,f n) ∈ s}
  univ_sets := ⟨1,one_pos,fun _ _ => Eventually.of_forall fun _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro s u ⟨ρ,hρ,hf⟩ hsu
    exact ⟨ρ,hρ,fun f hg => (hf f hg).mono fun _ h => hsu h⟩
  inter_sets := by
    rintro s u ⟨ρ,hρ,hf⟩ ⟨κ,hκ,hg⟩
    exact ⟨min ρ κ,lt_min hρ hκ,fun f h =>
      (hf f (h.mono (min_le_left _ _))).and (hg f (h.mono (min_le_right _ _)))⟩

lemma eventually_local {p : ℕ × (ι → AF) → Prop} :
    (∀ᶠ i in localLimit P, p i) ↔
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ f : Family ι, Regular P ρ f →
      ∀ᶠ n : ℕ in atTop, p (n,f n) := Iff.rfl

lemma Regular.eventually_pos (h : Regular P δ f) :
    ∀ᶠ n : ℕ in atTop, Positive (∏ i, f n i) ∧ 0 < ∏ i, mass n (f n i) := by
  obtain ⟨c,hc,hf⟩ := h
  filter_upwards [hf] with n hn
  exact ⟨positive_prod fun i => (hn.1 i).1,hc.trans_le hn.2⟩

lemma mass_plain_pos (hu : 0 < u) (huv : u < v) (hv : v ≤ 1) :
    ∀ᶠ n : ℕ in atTop, 0 < mass n (markBox (band n u v) (fun _ => 1)) :=
  (tendsto_mass_plain hu huv.le hv).eventually_const_lt
    (sub_pos.mpr (Real.log_lt_log hu huv))

lemma Regular.adjoin (hf : Regular P δ f) (hu : 0 < u) (huv : u < v)
    (hv : v ≤ 1) (htu : t - δ ≤ u) (htv : v ≤ t + δ) :
    Regular (addPrime P t) δ (addBand f u v) := by
  obtain ⟨c,hc,hf⟩ := hf
  let b := (Real.log v - Real.log u) / 2
  have hb : 0 < b := half_pos (sub_pos.mpr (Real.log_lt_log hu huv))
  have hbt : b < Real.log v - Real.log u :=
    half_lt_self (sub_pos.mpr (Real.log_lt_log hu huv))
  refine ⟨b*c,mul_pos hb hc,?_⟩
  filter_upwards [hf, (tendsto_mass_plain hu huv.le hv).eventually_const_lt hbt,
    eventually_ge_atTop 2] with n hn hs hn2
  constructor
  · rintro (_ | i)
    · refine ⟨positive_plain n u v,unit_plain n u v,?_⟩
      intro d hd
      have he := (mem_band_iff hn2).mp (mem_band_of_markBox hd)
      exact ⟨htu.trans he.2.1,he.2.2.le.trans htv⟩
    · exact hn.1 i
  · rw [Fintype.prod_option]
    exact mul_le_mul hs.le hn.2 hc.le (hb.trans hs).le

lemma score_anti {n : ℕ} {g : ι → AF} (hn : 2 ≤ n)
    (hf : Positive (∏ i, g i)) (hm : 0 < ∏ i, mass n (g i)) (huv : u ≤ v) :
    score n g v ≤ score n g u := by
  unfold score
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg (x_gt hn).le)
  exact hf.antitone (Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (x_gt hn).le huv)) n

lemma score_ratio {n : ℕ} (hu : 0 < mass n (markBox (band n u v) (fun _ => 1))) (z : ℝ) :
    score n (addBand f u v n) z * mass n (markBox (band n u v) (fun _ => 1)) =
      L n * sift n ⌈X n ^ z⌉₊ ((∏ i, f n i) * markBox (band n u v) (fun _ => 1)) /
        (2 * n * ∏ i, mass n (f n i)) := by
  unfold score
  rw [Fintype.prod_option, Fintype.prod_option]
  simp only [addBand]
  rw [mul_comm (markBox _ _), mul_comm (mass _ _), ← mul_assoc, div_mul_eq_div_div,
    div_mul_cancel₀ _ hu.ne']

lemma score_step {n : ℕ} (hn : 2 ≤ n) (hf : Positive (∏ i, f n i))
    (hm : 0 < ∏ i, mass n (f n i)) (huv : u ≤ v)
    (hu : 0 < mass n (markBox (band n u v) (fun _ => 1))) :
    let B := mass n (markBox (band n u v) (fun _ => 1))
    score n (addBand f u v n) v * B ≤ score n (f n) u - score n (f n) v ∧
    score n (f n) u - score n (f n) v ≤ score n (addBand f u v n) u * B := by
  dsimp only
  rw [score_ratio hu, score_ratio hu, score, score, ← sub_div, ← mul_sub]
  have hh := sift_bracket_band hn hf huv
  have hL : 0 ≤ L n := Real.log_nonneg (x_gt hn).le
  exact ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh.1 hL) (by positivity),
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh.2 hL) (by positivity)⟩

end
end LegendreFloor.Sieve

end SieveStepPart

section SieveSlopePart

open Filter Finset MeasureTheory
open scoped Topology

namespace LegendreFloor.Sieve
noncomputable section

variable {ι : Type} [Fintype ι] {P : ι → ℝ} {f : Family ι} {δ u v t σ B : ℝ}

private lemma slope_radius (ht : 0 < t) (B ε : ℝ) (hε : 0 < ε) :
    ∃ κ r : ℝ, 0 < κ ∧ 0 < r ∧ ∀ u v : ℝ, 0 < u → u < v →
      u ≤ t → t ≤ v → v-u < r →
      (B+κ)*(Real.log v - Real.log u) ≤ (B/t + ε)*(v-u) := by
  let φ (p : ℝ × ℝ) := (B + p.2) / p.1
  have hc : ContinuousAt φ (t,0) := by unfold φ; fun_prop (disch := exact ht.ne')
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨r/2,r,half_pos hr,hr,?_⟩
  intro u v hu huv hut htv hw
  have hcL : ContinuousOn Real.log (Set.Icc u v) :=
    Real.continuousOn_log.mono fun _ hx => (hu.trans_le hx.1).ne'
  obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope Real.log (fun x => x⁻¹) huv hcL
    (fun _ hx => Real.hasDerivAt_log (hu.trans hx.1).ne')
  have hdist : dist (c,r/2) (t,0) < r := by
    rw [Prod.dist_eq,max_lt_iff]
    simp only [Real.dist_eq, abs_lt]
    constructor <;> constructor <;> linarith [hc'.1,hc'.2]
  have hh := h hdist
  simp only [Real.dist_eq, φ, add_zero, abs_lt] at hh
  rw [← (eq_div_iff (sub_pos.mpr huv).ne').mp he, ← mul_assoc, ← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by linarith [hh.2]) (sub_pos.mpr huv).le

lemma Bound.slope (hs : σ = 1 ∨ σ = -1) (ht : 0 < t) (ht1 : t < 1)
    (hB : Bound (addPrime P t) t (-σ) B) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v : ℝ, u ≤ t → t ≤ v → v-u < δ →
      ∀ f : Family ι, Regular P δ f → ∀ᶠ n : ℕ in atTop,
      σ * score n (f n) v - σ * score n (f n) u ≤
        (B/t + ε)*(v-u) + ε*(v-u) := by
  obtain ⟨κ,r,hκ,hr,hp⟩ := slope_radius ht B ε hε
  obtain ⟨ρ,hρ,hb⟩ := hB κ hκ
  let δ := min (min t (1-t)) (min r ρ)
  have hδ : 0 < δ := lt_min (lt_min ht (sub_pos.mpr ht1)) (lt_min hr hρ)
  refine ⟨δ,hδ,?_⟩
  intro u v hut htv hw f hf
  rcases (hut.trans htv).eq_or_lt with he | huv
  · subst v
    simp
  obtain ⟨htw,hrw⟩ := lt_min_iff.mp hw
  have hu : 0 < u := by linarith [(lt_min_iff.mp htw).1]
  have hv : v ≤ 1 := by linarith [(lt_min_iff.mp htw).2]
  obtain ⟨hr',hwρ⟩ := lt_min_iff.mp hrw
  have hprice := hp u v hu huv hut htv hr'
  have hmass := tendsto_mass_plain hu huv.le hv
  have htop := (hmass.const_mul (B+κ)).eventually
    (ge_mem_nhds (hprice.trans_lt (lt_add_of_pos_right _ (mul_pos hε (sub_pos.mpr huv)))))
  have hδρ : δ ≤ ρ := (min_le_right _ _).trans (min_le_right _ _)
  have hchild := hb _ ((hf.mono hδρ).adjoin (t := t) hu huv hv (by linarith) (by linarith))
  have hv' : |v-t| < ρ := abs_lt.mpr (by constructor <;> linarith)
  have hu' : |u-t| < ρ := abs_lt.mpr (by constructor <;> linarith)
  filter_upwards [eventually_ge_atTop 2, htop, hchild v hv', hchild u hu',
    hf.eventually_pos, mass_plain_pos hu huv hv] with n hn hM hbv hbu hf' hm
  refine le_trans ?_ hM
  change _ ≤ (B+κ)*mass n (markBox (band n u v) (fun _ => 1))
  obtain ⟨hl,hh⟩ := score_step (f := f) hn hf'.1 hf'.2 huv.le hm
  rcases hs with rfl | rfl
  · have h := mul_le_mul_of_nonneg_right hbv hm.le
    linarith only [h, hl]
  · have h := mul_le_mul_of_nonneg_right hbu hm.le
    linarith only [h, hh]

lemma slope_change {a z : ℝ} {C : ℝ → ℝ} (hs : σ = 1 ∨ σ = -1)
    (ha : 0 < a) (haz : a ≤ z) (hz : z < 1)
    (ht : ∀ x ∈ Set.Icc a z, Bound (addPrime P x) x (-σ) (C x))
    (hi : IntervalIntegrable (fun x => C x / x) volume a z) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : Family ι, Regular P δ f → ∀ᶠ n : ℕ in atTop,
      σ * score n (f n) z - σ * score n (f n) a ≤ (∫ x in a..z, C x / x) + ε := by
  let F (i : ℕ × (ι → AF)) (x : ℝ) := σ * score i.1 i.2 x
  apply (eventually_local (P := P) (p := fun i => F i z - F i a ≤
    (∫ x in a..z, C x / x) + ε)).mp
  refine slope_integral (F := F) haz hi ?_ ε hε
  intro x hx r hr
  obtain ⟨δ,hδ,hh⟩ := Bound.slope hs (ha.trans_le hx.1) (hx.2.trans_lt hz) (ht x hx) r hr
  refine ⟨δ,hδ,?_⟩
  intro u v _ hu hv _ hw
  exact eventually_local.mpr ⟨δ,hδ,hh u v hu hv hw⟩

end
end LegendreFloor.Sieve

end SieveSlopePart

section SieveLiftPart

open Finset Filter MeasureTheory
open scoped Topology

namespace LegendreFloor.Sieve
noncomputable section

variable {ι : Type} [Fintype ι] {P : ι → ℝ} {z B σ : ℝ}

lemma Bound.of_relax (h : ∀ ε : ℝ, 0 < ε → Bound P z σ (B+ε)) : Bound P z σ B := by
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := h (ε/2) (half_pos hε) (ε/2) (half_pos hε)
  refine ⟨δ,hδ,?_⟩
  intro f hf v hv
  filter_upwards [hh f hf v hv] with n hn
  linarith

lemma Bound.raise (h : Bound P z 1 B) {w : ℝ} (hw : z ≤ w) : Bound P w 1 B := by
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := h ε hε
  refine ⟨δ,hδ,?_⟩
  intro f hf v hv
  have hz : |(v-w+z)-z| < δ := by simpa using hv
  filter_upwards [eventually_ge_atTop 2, hf.eventually_pos, hh f hf _ hz] with n hn hp hb
  have hsc := score_anti (u := v-w+z) (v := v) hn hp.1 hp.2 (by linarith)
  linarith

/-- Extend a bound at a single cut to a neighborhood. The child estimate
only has to be finite at the endpoint. -/
lemma bound_extend {Y : ℝ} (hs : σ = -1) (hz : 0 < z) (hz' : z < 1)
    (hc : Bound (addPrime P z) z (-σ) Y)
    (h : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in localLimit P, σ * score i.1 i.2 z ≤ B + ε) : Bound P z σ B := by
  intro ε hε
  obtain ⟨ρ,hρ,hb⟩ := eventually_local.mp (h (ε/2) (half_pos hε))
  obtain ⟨r,hr,hstep⟩ := Bound.slope (Or.inr hs) hz hz' hc 1 one_pos
  let C := |Y/z| + 2
  have hC : 0 < C := by unfold C; positivity
  let δ := min (min ρ r) (ε/2/C)
  have hδ : 0 < δ := lt_min (lt_min hρ hr) (by positivity)
  have hδρ : δ ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hδr : δ ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨δ,hδ,?_⟩
  intro f hf a ha
  have hl := hb f (hf.mono hδρ)
  change ∀ᶠ n : ℕ in atTop, σ * score n (f n) z ≤ B + ε/2 at hl
  rcases le_total a z with haz | hza
  · filter_upwards [hl, hf.eventually_pos, eventually_ge_atTop 2] with n hn hp hn2
    have hsc := score_anti hn2 hp.1 hp.2 haz
    rw [hs] at hn ⊢
    linarith
  · have hza' := (abs_lt.mp ha).2
    have hu := hstep z a le_rfl hza (hza'.trans_le hδr) f (hf.mono hδr)
    have hC' : (Y/z + 1)*(a-z) + 1*(a-z) ≤ ε/2 := by
      have hsmall := (lt_div_iff₀ hC).mp (hza'.trans_le (min_le_right _ _))
      have hle := mul_le_mul_of_nonneg_right (le_abs_self (Y/z)) (sub_nonneg.mpr hza)
      unfold C at hsmall
      linarith
    filter_upwards [hl,hu] with n hn he
    linarith

lemma partial_shift {a : ℝ} {C : ℝ → ℝ} (hs : σ = 1 ∨ σ = -1)
    (ha : 0 < a) (haz : a ≤ z) (hz : z < 1)
    (hb : Bound P a σ B)
    (ht : ∀ x ∈ Set.Icc a z, Bound (addPrime P x) x (-σ) (C x))
    (hi : IntervalIntegrable (fun x => C x / x) volume a z) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in localLimit P,
      σ * score i.1 i.2 z ≤ (B + ∫ x in a..z, C x / x) + ε := by
  intro ε hε
  obtain ⟨ρ,hρ,hh⟩ := hb (ε/2) (half_pos hε)
  obtain ⟨r,hr,hc⟩ := slope_change hs ha haz hz ht hi (ε/2) (half_pos hε)
  apply eventually_local.mpr
  refine ⟨min ρ r, lt_min hρ hr,?_⟩
  intro f hf
  filter_upwards [hh f (hf.mono (min_le_left _ _)) a (by simpa using hρ),
    hc f (hf.mono (min_le_right _ _))] with n hn he
  linarith only [hn,he]

lemma bound_shift {a : ℝ} {C : ℝ → ℝ} (hs : σ = 1 ∨ σ = -1)
    (ha : 0 < a) (haz : a ≤ z) (hz : z < 1)
    (hb : Bound P a σ B)
    (ht : ∀ x ∈ Set.Icc a z, Bound (addPrime P x) x (-σ) (C x))
    (hi : IntervalIntegrable (fun x => C x / x) volume a z) :
    Bound P z σ (B + ∫ x in a..z, C x / x) := by
  rcases hs with rfl | rfl
  · rcases haz.eq_or_lt with rfl | haz'
    · simpa using hb
    intro ε hε
    have hh := intervalIntegral.continuousOn_primitive_interval' hi Set.left_mem_uIcc
    rw [Set.uIcc_of_le haz] at hh
    obtain ⟨d,hd,hr⟩ := Metric.continuousWithinAt_iff.mp (hh z ⟨haz,le_rfl⟩) (ε/2) (half_pos hε)
    let w := max a (z-d/2)
    have haw : a ≤ w := le_max_left _ _
    have hwz : w < z := max_lt haz' (by linarith)
    have hwd : dist w z < d := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [show z-d/2 ≤ w from le_max_right _ _]
    have hnear := hr (show w ∈ Set.Icc a z from ⟨haw,hwz.le⟩) hwd
    rw [Real.dist_eq, abs_lt] at hnear
    have hwint : IntervalIntegrable (fun x => C x / x) volume a w :=
      hi.mono_set (by rw [Set.uIcc_of_le haw, Set.uIcc_of_le haz]
                      exact Set.Icc_subset_Icc le_rfl hwz.le)
    have hwchild := fun x (hx : x ∈ Set.Icc a w) => ht x ⟨hx.1,hx.2.trans hwz.le⟩
    obtain ⟨ρ,hρ,hf⟩ := eventually_local.mp (partial_shift (Or.inl rfl)
      ha haw (hwz.trans hz) hb hwchild hwint (ε/2) (half_pos hε))
    refine ⟨min ρ (z-w), lt_min hρ (sub_pos.mpr hwz),?_⟩
    intro f hreg u hu
    have hwu : w ≤ u := by linarith [(abs_lt.mp (hu.trans_le (min_le_right _ _))).1]
    filter_upwards [hf f (hreg.mono (min_le_left _ _)),hreg.eventually_pos,
      eventually_ge_atTop 2] with n hn hp hn2
    have he := score_anti hn2 hp.1 hp.2 hwu
    linarith only [he,hn,hnear.2]
  · exact bound_extend rfl (ha.trans_le haz) hz (ht z ⟨haz,le_rfl⟩)
      (partial_shift (Or.inr rfl) ha haz hz hb ht hi)

end
end LegendreFloor.Sieve

end SieveLiftPart

section SieveOpenPart

open Filter Finset Set
open scoped Topology

namespace LegendreFloor.Sieve

/-- The strict inequalities for one reciprocal-phase order. -/
def StrictGoodOrder (μ ν : ℝ) (r : ℕ) : Prop :=
  let t := 1 - μ - 2 * ν
  let g := ((r : ℝ) * t - 1 / 2) / ((2 : ℝ) ^ r - 2)
  1 / 2 - μ < g ∧ 1 / 2 - μ < t / (2 : ℝ) ^ (r - 2) - g

theorem strictGoodOrder_four (μ ν : ℝ) :
    StrictGoodOrder μ ν 4 ↔ 7 / 2 < 10 * μ - 8 * ν ∧ 14 < 29 * μ + 2 * ν := by
  norm_num [StrictGoodOrder]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem strictGoodOrder_five (μ ν : ℝ) :
    StrictGoodOrder μ ν 5 ↔ 21 / 2 < 25 * μ - 10 * ν ∧ 63 < 125 * μ + 10 * ν := by
  norm_num [StrictGoodOrder]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

def StrictExpo (μ ν : ℝ) : Prop :=
  μ < 1 / 2 ∧ ν < 22 / 100 ∧
    (ν < 1/6 ∨ μ + 2 * ν < 3 / 4 ∨
      ∃ r : ℕ, (r = 4 ∨ r = 5) ∧ StrictGoodOrder μ ν r)

/-- Each exact exponent vector can be split with strict admissibility margins. -/
def OpenCover {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → ℝ) (R : ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → r ≤ R → ∃ s : Finset ι, ∃ left : Bool,
    StrictExpo ((∑ i ∈ s, P i) + if left then r else 0)
      ((∑ i ∈ sᶜ, P i) + if left then 0 else r)

private theorem StrictExpo.eventually_relaxed {μ ν : ℝ} (h : StrictExpo μ ν) :
    ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0, μ, ν), Expo p.1 p.2.1 p.2.2 := by
  let p₀ : ℝ × ℝ × ℝ := (0, μ, ν)
  have cont (f : ℝ × ℝ × ℝ → ℝ) (hf : Continuous f) (h₀ : f p₀ < 0) :
      ∀ᶠ p in 𝓝 p₀, f p ≤ 0 :=
    (hf.continuousAt.eventually (eventually_lt_nhds h₀)).mono fun _ hp => hp.le
  obtain ⟨hμ, hν, hrest⟩ := h
  have hpμ := cont (fun p => p.2.1 - (1 / 2 - p.1)) (by fun_prop) (by dsimp [p₀]; linarith)
  have hpν := cont (fun p => p.2.2 - (22 / 100 - p.1)) (by fun_prop) (by dsimp [p₀]; linarith)
  have hp : ∀ᶠ p in 𝓝 p₀, p.2.1 ≤ 1 / 2 - p.1 ∧ p.2.2 ≤ 22 / 100 - p.1 := by
    filter_upwards [hpμ, hpν] with p h1 h2
    exact ⟨sub_nonpos.mp h1, sub_nonpos.mp h2⟩
  rcases hrest with h₁ | h₂ | ⟨r, hr, h₃⟩
  · have hp₁ := cont (fun p => p.2.2 - (1/6 - p.1)) (by fun_prop) (by dsimp [p₀]; linarith)
    filter_upwards [hp, hp₁] with p hh h1
    exact ⟨hh.1, hh.2, Or.inl (sub_nonpos.mp h1)⟩
  · have hp₂ := cont (fun p => p.2.1 + 2 * p.2.2 - (3 / 4 - p.1)) (by fun_prop)
      (by dsimp [p₀]; linarith)
    filter_upwards [hp, hp₂] with p hh h2
    exact ⟨hh.1, hh.2, Or.inr (Or.inl (sub_nonpos.mp h2))⟩
  · let t (p : ℝ × ℝ × ℝ) := 1 - p.2.1 - 2 * p.2.2
    let g (p : ℝ × ℝ × ℝ) := ((r : ℝ) * t p - 1 / 2) / ((2 : ℝ) ^ r - 2)
    let f₁ (p : ℝ × ℝ × ℝ) := 1 / 2 - p.2.1 + p.1 - g p
    let f₂ (p : ℝ × ℝ × ℝ) := 1 / 2 - p.2.1 + p.1 - (t p / (2 : ℝ) ^ (r - 2) - g p)
    have hf₁ : Continuous f₁ := by unfold f₁ g t; fun_prop
    have hf₂ : Continuous f₂ := by unfold f₂ g t; fun_prop
    obtain ⟨h31, h32⟩ := h₃
    have h31' : f₁ p₀ < 0 := by dsimp [f₁, p₀, g, t]; exact sub_neg.mpr (by simpa using h31)
    have h32' : f₂ p₀ < 0 := by dsimp [f₂, p₀, g, t]; exact sub_neg.mpr (by simpa using h32)
    filter_upwards [hp, cont f₁ hf₁ h31', cont f₂ hf₂ h32'] with p hh h1 h2
    exact ⟨hh.1, hh.2, Or.inr (Or.inr ⟨r, hr, sub_nonpos.mp h1, sub_nonpos.mp h2⟩)⟩

private theorem StrictExpo.radius {μ ν : ℝ} (h : StrictExpo μ ν) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ τ x y : ℝ, |τ| < ρ → |x - μ| < ρ → |y - ν| < ρ → Expo τ x y := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp h.eventually_relaxed
  refine ⟨ρ, hρ, fun τ x y hτ hx hy => ?_⟩
  exact hball (y := (τ, x, y)) (by
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero,
      max_lt_iff, max_lt_iff]
    exact ⟨hτ, hx, hy⟩)

private theorem ballBox_total_abs {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : ι → ℝ} {δ x : ℝ} {s : Finset ι} (hδ : 0 ≤ δ) (hx : Between (total (ballBox P δ) s) x) :
    |x - ∑ i ∈ s, P i| ≤ (Fintype.card ι : ℝ) * δ := by
  have h₁ : (total (ballBox P δ) s).1 = (∑ i ∈ s, P i) - (s.card : ℝ) * δ := by
    simp [total, ballBox, sum_sub_distrib, nsmul_eq_mul]
  have h₂ : (total (ballBox P δ) s).2 = (∑ i ∈ s, P i) + (s.card : ℝ) * δ := by
    simp [total, ballBox, sum_add_distrib, nsmul_eq_mul]
  have hc : (s.card : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast card_le_univ s
  have hcd := mul_le_mul_of_nonneg_right hc hδ
  have hx₁ := hx.1
  have hx₂ := hx.2
  rw [h₁] at hx₁
  rw [h₂] at hx₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Strict pointwise splits on the compact residual range yield a single positive slack
and a single positive radius for all prime-band exponent intervals. -/
theorem OpenCover.cover {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : ι → ℝ} {R : ℝ} (hR : 0 ≤ R) (h : OpenCover P R) :
    ∃ τ δ : ℝ, 0 < τ ∧ τ < 1 / 1000 ∧ 0 < δ ∧ Cover τ (ballBox P δ) R := by
  classical
  let S := Set.Icc (0 : ℝ) R
  have hp (r : S) := h r.val r.prop.1 r.prop.2
  choose split side hstrict using hp
  have hradius (r : S) := (hstrict r).radius
  choose radius hpos happ using hradius
  let U (r : S) := Metric.ball (r : ℝ) (radius r / 2)
  have hU : S ⊆ ⋃ r : S, U r := fun r hr =>
    Set.mem_iUnion.mpr ⟨⟨r, hr⟩, Metric.mem_ball_self (by positivity [hpos ⟨r, hr⟩])⟩
  obtain ⟨cover, hcover⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hU
  have hne : cover.Nonempty := by
    obtain ⟨r, hr, _⟩ := Set.mem_iUnion₂.mp (hcover (show (0 : ℝ) ∈ S from ⟨le_rfl, hR⟩))
    exact ⟨r, hr⟩
  let ρ := cover.inf' hne radius
  have hρ : 0 < ρ := (Finset.lt_inf'_iff _).mpr fun r _ => hpos r
  let τ := min (ρ / 2) (1 / 2000 : ℝ)
  let K : ℝ := Fintype.card ι
  let δ := ρ / (4 * (K + 1))
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hτ : 0 < τ := lt_min (by positivity) (by norm_num)
  have hτsmall : τ < 1 / 1000 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ : 0 < δ := div_pos hρ (by linarith)
  have hδK : K * δ ≤ ρ / 4 := by
    have hm := mul_le_mul_of_nonneg_right (by linarith : K ≤ K + 1) hδ.le
    have heq : (K + 1) * δ = ρ / 4 := by dsimp [δ]; field_simp
    rwa [heq] at hm
  refine ⟨τ, δ, hτ, hτsmall, hδ, fun u hu hUR => ?_⟩
  obtain ⟨r, hr, huBall⟩ := Set.mem_iUnion₂.mp (hcover (show u ∈ S from ⟨hu, hUR⟩))
  have hρr : ρ ≤ radius r := Finset.inf'_le radius hr
  have huClose : |u - (r : ℝ)| < radius r / 2 := by simpa [U, Metric.mem_ball, Real.dist_eq] using huBall
  have hτr : |τ| < radius r := by
    rw [abs_of_pos hτ]
    have ht : τ ≤ ρ / 2 := min_le_left _ _
    linarith [hpos r]
  refine ⟨split r, side r, fun x y hx hy => ?_⟩
  have hx0 := ballBox_total_abs hδ.le hx
  have hy0 := ballBox_total_abs hδ.le hy
  have close (v w : ℝ) (hv : |v - w| ≤ K * δ) (left : Bool) :
      |(v + if left then u else 0) - (w + if left then (r : ℝ) else 0)| < radius r := by
    cases left
    · simpa using hv.trans_lt (by linarith [hpos r] : K * δ < radius r)
    · change |(v + u) - (w + (r : ℝ))| < radius r
      rw [show (v + u) - (w + (r : ℝ)) = (v - w) + (u - (r : ℝ)) by ring]
      exact (abs_add_le _ _).trans_lt (by linarith [hpos r])
  apply happ r τ _ _ hτr
  · exact close x _ hx0 (side r)
  · cases hside : side r
    · simpa [hside] using close y (∑ i ∈ (split r)ᶜ, P i) hy0 true
    · simpa [hside] using close y (∑ i ∈ (split r)ᶜ, P i) hy0 false

end LegendreFloor.Sieve

end SieveOpenPart
