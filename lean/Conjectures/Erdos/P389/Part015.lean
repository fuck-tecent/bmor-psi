import Conjectures.Erdos.P389.Part014


                 
section
open scoped BigOperators
open Finset Filter Topology

noncomputable section

variable {ι Δ : Type*} [Fintype ι] {w : E396Window}
    {P Q : ℕ → Finset ℕ} {B H : ℕ → ℕ} {D : ℕ → ℤ → Δ}

                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.patternGap (w : E396Window) (P : ℕ → Finset ℕ) (v : ι → ℤ)
    (x : w.A) (X : ℕ) : ℝ :=
  let f := fun t : ℕ × ℤ => ∏ i, x.val X (t.2 + v i * t.1)
  w.divisorSum P X f - w.recipSum P X f

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.patternGap_eq (w : E396Window) (P : ℕ → Finset ℕ) (v : ι → ℤ)
    (x : w.A) (X : ℕ) :
    w.patternGap P v x X =
      w.avg X (fun n => ∑ p ∈ P X, if (p : ℤ) ∣ n then
        ∏ i, x.val X (n+v i*(p:ℤ)) else 0) -
      ∑ p ∈ P X, (p:ℝ)⁻¹ * w.avg X (fun n => ∏ i, x.val X (n+v i*(p:ℤ))) := by
  dsimp only [E396Window.patternGap]
  rw [w.divisorSum_apply,w.recipSum_eq]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.patternGap_le (w : E396Window) (P : ℕ → Finset ℕ) (v : ι → ℤ)
    (x : w.A) (X : ℕ) (hp : ∀ p ∈ P X, 0 < p) :
    |w.patternGap P v x X| ≤ e396_weighted (P X) (fun p =>
      |w.avg X (fun n => ((if (p:ℤ) ∣ n then (p:ℝ) else 0)-1) *
        ∏ i, x.val X (n+v i*p))|) := by
  dsimp only [E396Window.patternGap,e396_weighted]
  rw [w.divisorSum_swap,w.recipSum_eq,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro p hmem
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hp p hmem).ne'
  let F := fun n : ℤ => ∏ i, x.val X (n + v i * (p:ℤ))
  let G := fun n : ℤ => ((if (p:ℤ) ∣ n then (p:ℝ) else 0)-1) * F n
  have he : (fun n : ℤ => if (p:ℤ) ∣ n then F n else 0) - (p:ℝ)⁻¹ • F =
      (p:ℝ)⁻¹ • G := by
    funext n
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,G]
    split <;> field_simp <;> ring
  have ht := congrArg (w.avg X) he
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at ht
  change |w.avg X (fun n => if (p:ℤ) ∣ n then F n else 0) - (p:ℝ)⁻¹ * w.avg X F| ≤
    (p:ℝ)⁻¹ * |w.avg X G|
  rw [ht,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)⁻¹)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.predict_gap (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B) (v : ι → ℤ) (hs : w.entropyScales P Q H)
    (hD : ∀ᶠ X in w.base, ∀ i k : ℤ,
      (∀ q ∈ Q X, (q:ℤ) ∣ i ↔ (q:ℤ) ∣ k) → D X i = D X k)
    (z : w.A) (hb : w.bounded z) (hz : e396Predict w.base H D z.val) :
    Tendsto (w.patternGap P v (w.trim B z)) w.base (𝓝 0) := by
  have ht := (E396Window.predict_discrepancy hw h v hs hD
    (hb.trim B) (hz.trim hs.grow B)).mul (hp.mass_tendsto hw h)
  rw [zero_mul] at ht
  obtain ⟨δ,hd,hδ⟩ := hs.mass
  apply squeeze_zero_norm' _ ht
  filter_upwards [hδ,hp.grow 0] with X hX hu
  have hm : e396_mass (P X) ≠ 0 := (hd.trans_le hX).ne'
  rw [Real.norm_eq_abs, show e396_pmass P X = e396_mass (P X) from rfl, div_mul_cancel₀ _ hm]
  exact w.patternGap_le P v _ _ hu

end
end

                      
section
open scoped BigOperators
open Finset Filter Topology

noncomputable section

variable {ι Δ : Type*} [Fintype ι] {w : E396Window}
    {P Q : ℕ → Finset ℕ} {B H : ℕ → ℕ} {D : ℕ → ℤ → Δ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.patternGap_perturb [Nonempty ι]
    (w : E396Window) (P : ℕ → Finset ℕ) (B : ℕ → ℕ) (v : ι → ℤ)
    (x y : w.A) (X : ℕ) {c A : ℝ} (hc : 0 < c) (hu : c ≤ 1)
    (hx : ∀ i, w.divisorSum P X (fun t =>
        |(w.trim B x).val X (t.2+v i*t.1)|^Fintype.card ι) ≤ A ∧
        w.recipSum P X (fun t =>
        |(w.trim B x).val X (t.2+v i*t.1)|^Fintype.card ι) ≤ A)
    (hy : ∀ i, w.divisorSum P X (fun t =>
        |(w.trim B (x-y)).val X (t.2+v i*t.1)|^Fintype.card ι) ≤ c^Fintype.card ι ∧
        w.recipSum P X (fun t =>
        |(w.trim B (x-y)).val X (t.2+v i*t.1)|^Fintype.card ι) ≤ c^Fintype.card ι) :
    |w.patternGap P v (w.trim B x) X - w.patternGap P v (w.trim B y) X| ≤
      2 * c * (2^(Fintype.card ι - 1) * (Fintype.card ι * A + Fintype.card ι)) := by
  let f (z : w.A) (i : ι) (t : ℕ × ℤ) := (w.trim B z).val X (t.2+v i*t.1)
  have he (i : ι) (t : ℕ × ℤ) : f x i t - f y i t = f (x-y) i t := by
    unfold f
    rw [w.trim_sub]
    rfl
  have ha := e396_mean_perturb (w.divisorSum P X) (w.divisorSum_mono _ _)
    (f x) (f y) hc hu (fun i => (hx i).1) (D := c^Fintype.card ι)
    (fun i => by simp only [he]; exact (hy i).1)
  have hb := e396_mean_perturb (w.recipSum P X) (w.recipSum_mono _ _)
    (f x) (f y) hc hu (fun i => (hx i).2) (D := c^Fintype.card ι)
    (fun i => by simp only [he]; exact (hy i).2)
  dsimp only [E396Window.patternGap]
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add ha hb).trans_eq ?_)
  rw [mul_comm (Fintype.card ι : ℝ) (c^Fintype.card ι),
    inv_mul_cancel_left₀ (by positivity)]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.readable_gap
    (hp : w.PrimeBand P) (hw : w.harmonic B) (h : lowDigitLong id B)
    (v : ι → ℤ) (hs : w.entropyScales P Q H)
    (hD : ∀ᶠ X in w.base, ∀ i k : ℤ,
      (∀ q ∈ Q X, (q:ℤ) ∣ i ↔ (q:ℤ) ∣ k) → D X i = D X k)
    {x : w.A} (hx : w.readable H D x) :
    Tendsto (w.patternGap P v (w.trim B x)) w.base (𝓝 0) := by
  cases isEmpty_or_nonempty ι with
  | inl he =>
    have h₀ : e396Predict w.base H D (0 : w.A).val :=
      e396Predict.of_side (Eventually.of_forall fun _ _ _ _ => rfl)
    exact (hp.predict_gap hw h v hs hD 0 (w.bdd_zero) h₀).congr
      (fun X => by simp [E396Window.patternGap])
  | inr he =>
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let r := Fintype.card ι
    have hr : 0 < r := Fintype.card_pos
    have hm : w.moments x.val := x.property
    obtain ⟨R,hR⟩ := hm (r*2) 0
    let t := |R| + 1
    have ht : 0 < t := by unfold t; positivity
    have hh : ∀ᶠ X in w.base, w.avg X (fun n => |x.val X n|^(r*2)) ≤ t^2 := by
      filter_upwards [hR] with X hX
      simp only [add_zero] at hX
      refine hX.trans ?_
      unfold t
      nlinarith only [abs_nonneg R,le_abs_self R,Erdos389Aux.rootSqNonnegative |R|]
    obtain ⟨C,hC,hmove⟩ := hp.move_small hw h
    let A := C*t
    let K := 2^(r-1) * ((r:ℝ)*A+r)
    have hK : 0 < K := by unfold K A; positivity
    let c := min 1 (ε / (4*K))
    have hc : 0 < c := by unfold c; positivity
    have hu : c ≤ 1 := min_le_left _ _
    have hε' : 2*c*K ≤ ε/2 := by
      have hh := (le_div_iff₀ (by positivity : 0 < 4*K)).mp
        (show c ≤ ε / (4*K) from min_le_right _ _)
      linarith only [hh]
    have hδ : 0 < c^r / C := by positivity
    obtain ⟨y,hb,hp',ha⟩ := hx (r*2) (by positivity) ((c^r/C)^2) (by positivity)
    have hy : ∀ᶠ X in w.base, w.avg X (fun n => |(x-y).val X n|^(r*2)) ≤ (c^r/C)^2 :=
      ha.mono fun _ h' => h'.le
    have hu₁ := Filter.eventually_all.mpr
      (fun i => hmove x r hr.ne' t ht hh (v i))
    have hu₂ := Filter.eventually_all.mpr
      (fun i => hmove (x-y) r hr.ne' _ hδ hy (v i))
    have hz := hp.predict_gap hw h v hs hD y hb hp'
    filter_upwards [hu₁,hu₂,Metric.tendsto_nhds.mp hz _ (half_pos hε)]
      with X h₁ h₂ h₃
    rw [Real.dist_eq,sub_zero] at h₃ ⊢
    rw [show C * (c^r/C) = c^r from mul_div_cancel₀ _ hC.ne'] at h₂
    have he := (w.patternGap_perturb P B v x y X hc hu h₁ h₂).trans hε'
    exact (abs_sub_le _ (w.patternGap P v (w.trim B y) X) 0).trans_lt
      (by rw [sub_zero]; linarith only [he,h₃]) |>.trans_eq' (by simp)

                                                                       
                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.readable_discrepancy
    (hp : w.PrimeBand P) (hw : w.harmonic B) (h : lowDigitLong id B)
    (v : ι → ℤ) (hs : w.entropyScales P Q H)
    (hD : ∀ᶠ X in w.base, ∀ i k : ℤ,
      (∀ q ∈ Q X, (q:ℤ) ∣ i ↔ (q:ℤ) ∣ k) → D X i = D X k)
    {x : w.A} (hx : w.readable H D x) :
    Tendsto (fun X =>
      w.avg X (fun n => ∑ p ∈ P X, if (p : ℤ) ∣ n then
        ∏ i, (w.trim B x).val X (n+v i*(p:ℤ)) else 0) -
      ∑ p ∈ P X, (p:ℝ)⁻¹ * w.avg X (fun n =>
        ∏ i, (w.trim B x).val X (n+v i*(p:ℤ)))) w.base (𝓝 0) :=
  (hp.readable_gap hw h v hs hD hx).congr (w.patternGap_eq _ _ _)

end
end

                    
section
open scoped BigOperators
open Finset Filter Topology

noncomputable section

variable {Δ : Type*} {D : ℕ → ℤ → Δ} {H L B : ℕ → ℕ} {P : ℕ → Finset ℕ}
    {w : E396Window} {x y : w.A}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_min_approx {x y W R : ℝ} (hx : 0 ≤ x) (hx' : x ≤ W)
    (hy : 0 ≤ y) (hy' : y ≤ W) (hR : 0 < R) (k : ℕ) :
    |x - min R y|^(k+1) ≤ R^k * |x-y| + W^(k+2)/R := by
  have hw := hx.trans hx'
  by_cases h : W ≤ R
  · rw [min_eq_right (hy'.trans h), pow_succ]
    have hu : |x-y| ≤ R := by rw [abs_le]; constructor <;> linarith
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) hu _) (abs_nonneg _)).trans
        (le_add_of_nonneg_right (by positivity))
  · have hu : |x-min R y| ≤ W := by
      have ha := le_min hR.le hy
      have hb := (min_le_right R y).trans hy'
      rw [abs_le]
      constructor <;> linarith
    refine (pow_le_pow_left₀ (abs_nonneg _) hu _).trans
      (le_add_of_nonneg_of_le (by positivity) ?_)
    rw [le_div_iff₀ hR, pow_succ W (k+1)]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (by positivity)

                                                                           
                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.readable_of_dominated (W : w.A) (hx : 0 ≤ x ∧ x ≤ W)
    (ha : ∀ δ : ℝ, 0 < δ → ∃ z T : w.A, (0 ≤ z ∧ z ≤ W) ∧
      e396Predict w.base H D z.val ∧
      (∀ X n, |x.val X n - z.val X n| ≤ T.val X n) ∧ w.E T < δ) :
    w.readable H D x := by
  intro k hk ε hp
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let R := 3 * (|w.E (W^(k+2))|+1) / ε
  have hR : 0 < R := by unfold R; positivity
  let δ := ε / (3 * R^k)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨z,T,hz,hpred,he,hT⟩ := ha δ hd
  let g := fun X n => min R (z.val X n)
  have hg (X : ℕ) (n : ℤ) : |g X n| ≤ R := by
    have hz0 : 0 ≤ z.val X n := (show (0 : ℕ → ℤ → ℝ) ≤ z.val from hz.1) X n
    exact (abs_of_nonneg (le_min hR.le hz0)).le.trans (min_le_left _ _)
  let a : w.A := ⟨g,w.bdd R hg⟩
  refine ⟨a,⟨R,hg⟩,hpred.map (min R),?_⟩
  have hlim : w.E (W^(k+2)) < |w.E (W^(k+2))| + 1 :=
    lt_add_of_le_of_pos (le_abs_self _) zero_lt_one
  filter_upwards [(w.limit _).eventually (gt_mem_nhds hT),
    (w.limit _).eventually (gt_mem_nhds hlim)] with X ht hw'
  have hu : (fun n => |x.val X n - a.val X n|^(k+1)) ≤
      R^k • (T.val X) + R⁻¹ • ((W^(k+2)).val X) := by
    intro n
    have hh := e396_min_approx
      (show 0 ≤ x.val X n from (show (0 : ℕ → ℤ → ℝ) ≤ x.val from hx.1) X n)
      (show x.val X n ≤ W.val X n from (show x.val ≤ W.val from hx.2) X n)
      (show 0 ≤ z.val X n from (show (0 : ℕ → ℤ → ℝ) ≤ z.val from hz.1) X n)
      (show z.val X n ≤ W.val X n from (show z.val ≤ W.val from hz.2) X n)
      hR k
    rw [div_eq_inv_mul] at hh
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left (he X n) (by positivity)) le_rfl)
  refine lt_of_le_of_lt (w.mono X hu) ?_
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  change w.avg X (T.val X) < δ at ht
  change w.avg X ((W^(k+2)).val X) < |w.E (W^(k+2))| + 1 at hw'
  refine lt_trans (add_lt_add (mul_lt_mul_of_pos_left ht (by positivity : 0 < R^k))
    (mul_lt_mul_of_pos_left hw' (by positivity : 0 < R⁻¹))) ?_
  have h₁ : R^k * δ = ε/3 := by unfold δ; field_simp
  have h₂ : R⁻¹ * (|w.E (W^(k+2))| + 1) = ε/3 := by unfold R; field_simp
  rw [h₁,h₂]
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.sample_sparse (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B) (hx : 0 ≤ x ∧ x ≤ 1) (hs : e396Sparse w.base L x.val)
    (hsep : ∀ᶠ X in w.base, ∀ q ∈ P X, 0 < q ∧ q ≤ H X ∧ L X * q ≤ H X)
    (hcost : ∀ ε : ℝ, 0 < ε → ∀ᶠ X in w.base,
      (∑ q ∈ P X, Real.log (q : ℝ)) ≤ ε * H X) :
    e396Sparse w.base H (hp.sample hw h x hx).val :=
  (hs.divisors P (fun _ _ v => v) hsep hp.mass hcost).map
    (fun z => (w.E (hp.array hw h))⁻¹ * z)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.abs_gap_unit (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    ∃ t : w.A, (0 ≤ t ∧ t ≤ 1) ∧ ∀ X n, t.val X n = |x.val X n - y.val X n| := by
  let f := fun X n => |x.val X n - y.val X n|
  have h0 : (0 : ℕ → ℤ → ℝ) ≤ f := fun X n => abs_nonneg _
  have h1 : f ≤ (1 : ℕ → ℤ → ℝ) := by
    intro X n
    have hu : 0 ≤ x.val X n := (show (0 : ℕ → ℤ → ℝ) ≤ x.val from hx.1) X n
    have hv : x.val X n ≤ 1 := (show x.val ≤ (1 : ℕ → ℤ → ℝ) from hx.2) X n
    have hu' : 0 ≤ y.val X n := (show (0 : ℕ → ℤ → ℝ) ≤ y.val from hy.1) X n
    have hv' : y.val X n ≤ 1 := (show y.val ≤ (1 : ℕ → ℤ → ℝ) from hy.2) X n
    change |x.val X n - y.val X n| ≤ 1
    rw [abs_le]
    constructor <;> linarith
  exact ⟨⟨f,w.bdd (f := f) 1 (fun X n =>
    (abs_of_nonneg (abs_nonneg _)).le.trans (h1 X n))⟩,⟨h0,h1⟩,fun _ _ => rfl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.sample_dist (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    {t : w.A} (ht : 0 ≤ t ∧ t ≤ 1) (he : ∀ X n, t.val X n = |x.val X n - y.val X n|)
    (X : ℕ) (n : ℤ) :
    |(hp.sample hw h x hx).val X n - (hp.sample hw h y hy).val X n| ≤
      (hp.sample hw h t ht).val X n := by
  have h0 : 0 ≤ hp.array hw h := by
    change (0 : ℕ → ℤ → ℝ) ≤ (hp.array hw h).val
    exact fun _ _ => Nat.cast_nonneg _
  have hE : 0 ≤ (w.E (hp.array hw h))⁻¹ := inv_nonneg.mpr (by simpa using w.E_mono h0)
  rw [hp.sample_apply,hp.sample_apply,hp.sample_apply,← mul_sub, abs_mul,
    abs_of_nonneg hE,← sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ hE
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro p _
  split <;> simp [he]

                                                                     
                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.sample_readable (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B) (hx : 0 ≤ x ∧ x ≤ 1) (ha : w.approx (w.books L) x)
    (hsep : ∀ᶠ X in w.base, ∀ q ∈ P X, 0 < q ∧ q ≤ H X ∧ L X * q ≤ H X)
    (hcost : ∀ ε : ℝ, 0 < ε → ∀ᶠ X in w.base,
      (∑ q ∈ P X, Real.log (q : ℝ)) ≤ ε * H X)
    (hL : 0 < w.E (hp.array hw h))
    (hsize : Tendsto (fun X => Real.log ((H X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0)) :
    w.readable H D (hp.sample hw h x hx) := by
  apply E396Window.readable_of_dominated _ (hp.sample_bounds hw h x hx)
  intro δ hd
  obtain ⟨y,hy,he⟩ := ha.books_unit_moments hx.1 hx.2 _ (half_pos hd)
  obtain ⟨t,ht,he'⟩ := E396Window.abs_gap_unit hx hy.2
  have hys : w.sparse L y := hy.1
  refine ⟨hp.sample hw h y hy.2,hp.sample hw h t ht,hp.sample_bounds hw h y hy.2,
    e396Predict.of_sparse (hp.sample_sparse hw h hy.2 hys.2 hsep hcost),
    hp.sample_dist hw h hx hy.2 ht he',?_⟩
  rw [hp.E_sample hw h t ht hL hsize (hsep.mono (fun _ hs q hq => (hs q hq).2.1))]
  apply lt_of_le_of_lt _ (half_lt_self hd)
  refine le_of_tendsto (w.limit t) ?_
  filter_upwards [he] with X hX
  have heq : t.val X = fun n => |x.val X n - y.val X n|^1 := by
    funext n
    rw [he',pow_one]
  rw [heq]
  exact (hX 1 zero_lt_one).le

end
end

                   
section
open scoped BigOperators
open Finset Filter Topology

noncomputable section

variable {Δ : Type*} {D : ℕ → ℤ → Δ} {H L B : ℕ → ℕ}
    {w : E396Window} {x y : w.A}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.readable_const (w : E396Window)
    (H : ℕ → ℕ) (D : ℕ → ℤ → Δ) (c : ℝ) :
    w.readable H D (algebraMap ℝ w.A c) :=
  E396Window.readable_of_predict (e396Predict.of_side
    (Eventually.of_forall fun _ _ _ _ => rfl))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.readable.one (w : E396Window)
    (H : ℕ → ℕ) (D : ℕ → ℤ → Δ) : w.readable H D 1 := by
  simpa only [map_one] using w.readable_const H D 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.readable.neg (hx : w.readable H D x) :
    w.readable H D (-x) := by
  simpa only [map_zero,zero_sub] using
    (w.readable_const H D 0).sub hx

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.readable.add (hx : w.readable H D x)
    (hy : w.readable H D y) : w.readable H D (x+y) := by
  simpa only [sub_neg_eq_add] using hx.sub hy.neg

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.readable_of_approx (hx : w.approx (w.books H) x)
    (hb : w.bounded x) : w.readable H D x := by
  obtain ⟨C,hC⟩ := hb
  let c := |C| + 1
  have hc : 0 < c := by unfold c; positivity
  let Z := w.test (w.books H) (w.books_bdd H)
  have hz : x ∈ Z := ⟨⟨C,hC⟩,hx⟩
  let a := algebraMap ℝ w.A c
  let y := (2*c)⁻¹ • (x+a)
  have hy : y ∈ Z := Z.smul_mem (Z.add_mem hz (Z.algebraMap_mem _)) _
  have hu : ∀ X n, 0 ≤ y.val X n ∧ y.val X n ≤ 1 := by
    intro X n
    have hh := abs_le.mp ((hC X n).trans
      ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)))
    change 0 ≤ (2*c)⁻¹ * (x.val X n + c) ∧ (2*c)⁻¹ * (x.val X n + c) ≤ 1
    rw [← div_eq_inv_mul]
    exact ⟨div_nonneg (by unfold c; linarith only [hh.1]) (by positivity),
      (div_le_one (by positivity)).mpr (by unfold c; linarith only [hh.2])⟩
  have hy0 : 0 ≤ y := show (0 : ℕ → ℤ → ℝ) ≤ y.val from fun X n => (hu X n).1
  have hy1 : y ≤ 1 := show y.val ≤ (1 : ℕ → ℤ → ℝ) from fun X n => (hu X n).2
  have hread : w.readable H D y :=
    E396Window.readable_of_estimator hy.2 ⟨hy0,hy1⟩
  have hr := ((w.readable_const H D (2*c)).mul hread).sub (w.readable_const H D c)
  have he : algebraMap ℝ w.A (2*c) * y - algebraMap ℝ w.A c = x := by
    rw [← Algebra.smul_def]
    unfold y
    rw [smul_smul,mul_inv_cancel₀ (by positivity),one_smul]
    exact add_sub_cancel_right _ _
  rwa [he] at hr

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.tests_readable {d : ℕ} {R : (ℕ → ℕ) → Prop}
    (hR : ∀ T, R T → Tendsto T w.base atTop ∧ w.shortStable T ∧
      ∀ᶠ X in w.base, T X ≤ H X)
    (hx : x ∈ w.tests d R) : w.readable H D x :=
  E396Window.readable_of_approx (E396Window.tests_compress hR hx) hx.1

variable {ι : Type*} {P : ι → ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.primePoly_predict (hw : w.harmonic B) (h : lowDigitLong id B)
    (hp : ∀ i, w.PrimeBand (P i))
    (hD : ∀ i, ∀ᶠ X in w.base, ∀ n m, D X n = D X m →
      ∀ p ∈ P i X, ((p : ℤ) ∣ n ↔ (p : ℤ) ∣ m))
    (hx : x ∈ hw.primePoly h hp) : e396Predict w.base H D x.val := by
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    rcases (show w.Xscalar z ∨ ∃ i, z = (hp i).array hw h from hz) with hz|⟨i,rfl⟩
    · exact e396Predict.of_side (Eventually.of_forall
        fun X n m _ => (hz X n).trans (hz X m).symm)
    · apply e396Predict.of_side
      filter_upwards [hD i] with X hX n m he
      change ((e396_pcount (P i) X n : ℕ) : ℝ) = (e396_pcount (P i) X m : ℝ)
      unfold e396_pcount
      rw [Finset.filter_congr (hX n m he)]
  | algebraMap r => exact e396Predict.of_side (Eventually.of_forall fun _ _ _ _ => rfl)
  | add _ _ _ _ ha hb => exact ha.zip hb (·+·)
  | mul _ _ _ _ ha hb => exact ha.zip hb (·*·)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.primePoly_readable (hw : w.harmonic B) (h : lowDigitLong id B)
    (hp : ∀ i, w.PrimeBand (P i))
    (hD : ∀ i, ∀ᶠ X in w.base, ∀ n m, D X n = D X m →
      ∀ p ∈ P i X, ((p : ℤ) ∣ n ↔ (p : ℤ) ∣ m))
    (hx : x ∈ hw.primePoly h hp) : w.readable H D x :=
  E396Window.readable_of_predict (hw.primePoly_predict h hp hD hx)

end
end

                
section
open Filter Topology Finset Function

variable {w : E396Window} {B M : ℕ → ℕ} {P : ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.divPair_expand (w : E396Window) (d : ℕ) (R : (ℕ → ℕ) → Prop)
    (x : w.A) (hword : ∀ (κ : Type) [Fintype κ] (z : κ → w.A), (∀ j, w.Dual d R (z j)) →
      Tendsto (fun X => w.divisorMean P X (w.divPair x (∏ j, z j) X)) w.base (𝓝 0))
    (z : w.A) (hz : z ∈ w.duals d R) :
    Tendsto (fun X => w.divisorMean P X (w.divPair x z X)) w.base (𝓝 0) := by
  refine w.expand d R (fun y =>
    Tendsto (fun X => w.divisorMean P X (w.divPair x y X)) w.base (𝓝 0))
    hword ?_ ?_ ?_ z hz
  · have he (X : ℕ) : w.divPair x 0 X = 0 := by
      funext t
      exact mul_zero _
    simp only [he, map_zero]
    exact tendsto_const_nhds
  · intro a b ha hb
    have he (X : ℕ) : w.divPair x (a+b) X = w.divPair x a X + w.divPair x b X := by
      funext t
      exact mul_add _ _ _
    simpa only [he, map_add, add_zero] using ha.add hb
  · intro c a ha
    have he (X : ℕ) : w.divPair x (c • a) X = c • w.divPair x a X := by
      funext t
      exact mul_left_comm _ _ _
    simpa only [he, map_smul, smul_eq_mul, mul_zero] using ha.const_mul c

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.divPair_limit (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B) (hL : 0 < w.E (hp.array hw h)) (x S : w.A) (hS : 0 ≤ S ∧ S ≤ 1) :
    Tendsto (fun X => w.divisorMean P X (w.divPair x S X)) w.base
      (𝓝 (w.E (x * hp.sample hw h S hS))) := by
  have ht : Tendsto (fun X => w.divisorSum P X (w.divPair x S X)) w.base
      (𝓝 (w.E (x * hp.sampleRaw hw h S hS))) := by
    refine (w.limit _).congr fun X => ?_
    rw [w.divisorSum_apply]
    congr 1
    funext n
    change x.val X n * (∑ p ∈ P X, if (p:ℤ) ∣ n then S.val X (n / (p:ℤ)) else 0) = _
    simp only [mul_sum, mul_ite, mul_zero, E396Window.divPair]
  rw [E396Window.PrimeBand.sample, mul_smul_comm, map_smul]
  exact ((hp.divisorSum_mass hw h).inv₀ hL.ne').mul ht

                                                                           
                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.divPair_cs (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B) (hL : 0 < w.E (hp.array hw h))
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ M X) (x z : w.A) (hz : w.bounded z)
    {a : ℝ} (ha : Tendsto (fun X => w.divisorMean P X (w.divPair x z X)) w.base (𝓝 a)) :
    a^2 ≤ ((w.E (hp.array hw h))⁻¹ * w.E (x^2 * hp.array hw h)) * w.E (z^2) := by
  have hz' : w.bounded (z^2) := by rw [sq]; exact hz.mul hz
  have ht : Tendsto (fun X => w.divisorMean P X
      (fun t => (z^2 : w.A).val X (t.2 / t.1))) w.base (𝓝 (w.E (z^2))) := by
    have ht' := ((hp.divisorSum_mass hw h).inv₀ hL.ne').mul
      (hp.sample_const hw h (z^2) hz' hL hsize hM)
    rw [inv_mul_cancel_left₀ hL.ne'] at ht'
    exact ht'
  apply le_of_tendsto_of_tendsto (ha.pow 2) ((hp.divisorMean_limit hw h hL (x^2)).mul ht)
  refine Eventually.of_forall fun X => ?_
  have hpos : ∀ F, 0 ≤ w.divisorMean P X (F^2) := by
    intro F
    rw [← map_zero (w.divisorMean P X)]
    exact w.divisorMean_mono P X (fun t => Erdos389Aux.rootSqNonnegative _)
  exact erdos389_entropy_cauchy _ hpos (fun t => x.val X t.2) (fun t => z.val X (t.2 / t.1))



                                                                         
                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.sample_orth (hp : w.PrimeBand P) (hw : w.harmonic B)
    (h : lowDigitLong id B) (hL : 0 < w.E (hp.array hw h))
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ M X) (d : ℕ) [Nontrivial (Fin d)]
    (R : (ℕ → ℕ) → Prop) (hR : ∀ L, R L → Tendsto L w.base atTop)
    (x : w.A) (hd : ∀ v : Finset (Fin d) → ℤ, Injective v →
      Tendsto (fun X => w.avg X (fun n => ∑ p ∈ P X,
        if (p:ℤ) ∣ n then ∏ T, (w.trim B x).val X (n+v T*(p:ℤ)) else 0)) w.base (𝓝 0))
    (S : w.A) (hS : 0 ≤ S ∧ S ≤ 1) (hT : S ∈ w.tests d R) :
    w.E (x * hp.sample hw h S hS) = 0 := by
  rw [← hw.E_trim_mul]
  let y := w.trim B x
  let a := w.E (y * hp.sample hw h S hS)
  let A := (w.E (hp.array hw h))⁻¹ * w.E (y^2 * hp.array hw h)
  by_contra hn
  have ha : 0 < a^2 := sq_pos_of_ne_zero hn
  obtain ⟨z,hz,hclose⟩ := hT.2 (a^2 / (|A|+1)) (by positivity)
  have hz' : z ∈ w.tests d R := ⟨w.duals_bdd d R _ hz, E396Window.approx.mem hz⟩
  have ht := w.divPair_expand d R y
    (fun _ _ z hz => hp.divPair_word hw h hL d R hR x hd z hz) _ hz
  have hu : Tendsto (fun X => w.divisorMean P X (w.divPair y (S-z) X)) w.base (𝓝 a) := by
    have hu' := (hp.divPair_limit hw h hL y S hS).sub ht
    rw [sub_zero] at hu'
    refine hu'.congr fun X => ?_
    rw [← map_sub]
    congr 1
    funext t
    exact (mul_sub _ _ _).symm
  have hcs : a^2 ≤ A * w.E ((S-z)^2) :=
    hp.divPair_cs hw h hL hsize hM y _ ((w.tests d R).sub_mem hT hz').1 hu
  have hA : A ≤ |A|+1 := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  have hlow := hcs.trans (mul_le_mul_of_nonneg_right hA (w.E_sq (S-z)))
  rw [mul_comm] at hlow
  exact not_lt_of_ge hlow ((lt_div_iff₀ (by positivity : 0 < |A|+1)).mp hclose)
end

                
section
open Finset Filter Topology

                                                                               
                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_prime_trunc_point {ι : Type*} [Fintype ι] [DecidableEq ι]
    (root : ι) (f : ι → ℝ) (C : ℝ) (hC : 0 < C) :
    |(∏ i, f i) - (∏ i, if i=root then f i else C * e396_cut01 C (f i))| ≤
      (∑ i, |f i| ^ (Fintype.card ι + 1)) / C := by
  by_cases h : ∀ i, i ≠ root → |f i| ≤ C
  · have heq : ∀ i, (if i=root then f i else C * e396_cut01 C (f i)) = f i := by
      intro i
      by_cases hi : i = root
      · exact ite_eq_left hi
      rw [ite_eq_right hi, e396_cut01, ite_eq_left (h i hi), mul_div_cancel₀ _ hC.ne']
    simp only [heq, sub_self, abs_zero]
    positivity
  push Not at h
  obtain ⟨j,hj,hj'⟩ := h
  have hz : (∏ i, if i=root then f i else C * e396_cut01 C (f i)) = 0 := by
    apply prod_eq_zero (mem_univ j)
    rw [ite_eq_right hj, e396_cut01, ite_eq_right hj'.not_ge, mul_zero]
  rw [hz, sub_zero, abs_prod, le_div_iff₀ hC]
  obtain ⟨m,hm,hmax⟩ := exists_max_image univ (fun i => |f i|) ⟨j,mem_univ _⟩
  calc
    _ ≤ (∏ _ : ι, |f m|) * |f m| := by
      exact mul_le_mul (prod_le_prod₀ (fun _ _ => abs_nonneg _) hmax)
        (hj'.le.trans (hmax _ (mem_univ _))) hC.le (by positivity)
    _ = |f m| ^ (Fintype.card ι + 1) := by rw [prod_const, card_univ, pow_succ]
    _ ≤ _ := single_le_sum (f := fun i => |f i| ^ (Fintype.card ι + 1))
      (fun _ _ => by positivity) hm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_prime_trunc_avg {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (hmono : Monotone E) (root : ι)
    (f : ι → Ω → ℝ) (C M : ℝ) (hC : 0 < C)
    (hb : ∀ i, E (fun n => |f i n| ^ (Fintype.card ι + 1)) ≤ M) :
    |E (fun n => ∏ i, f i n) -
      E (fun n => ∏ i, if i=root then f i n else C * e396_cut01 C (f i n))| ≤
      (Fintype.card ι : ℝ) * M / C := by
  let q (i : ι) (n : Ω) := |f i n| ^ (Fintype.card ι + 1)
  rw [← map_sub]
  refine (e396_linear_abs _ hmono _).trans ?_
  refine le_trans (b := E (C⁻¹ • (∑ i, q i))) (hmono ?_) ?_
  · intro n
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← div_eq_inv_mul]
    exact e396_prime_trunc_point root (fun i => f i n) C hC
  · rw [map_smul, map_sum, smul_eq_mul, ← div_eq_inv_mul]
    refine div_le_div_of_nonneg_right ?_ hC.le
    simpa only [sum_const, nsmul_eq_mul, card_univ] using
      (sum_le_sum (s := univ) (f := fun i => E (q i)) (g := fun _ => M) (fun i _ => hb i))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.prime_trunc (w : E396Window) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℕ → ℕ → ℤ → ℝ) (P : ℕ → Finset ℕ) (root : ι)
    (hf : ∀ k : ℕ, ∃ M : ℝ, ∀ᶠ X in w.base, ∀ p ∈ P X, ∀ i,
      w.avg X (fun n => |f i X p n| ^ k) ≤ M) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X in w.base, ∀ p ∈ P X,
      |w.avg X (fun n => ∏ i, f i X p n) -
        w.avg X (fun n => ∏ i, if i=root then f i X p n else C * e396_cut01 C (f i X p n))| ≤ ε := by
  intro ε hε
  obtain ⟨M,hM⟩ := hf (Fintype.card ι + 1)
  let A := (Fintype.card ι : ℝ) * M
  let C := (|A| + 1) / ε
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [hM] with X hX p hp
  refine (e396_prime_trunc_avg _ (w.mono X) root (fun i => f i X p) C M hC (hX p hp)).trans ?_
  change A / C ≤ ε
  rw [div_le_iff₀ hC, show ε * C = |A| + 1 from mul_div_cancel₀ _ hε.ne']
  exact le_add_of_le_of_nonneg (le_abs_self A) zero_le_one
end

                
section
open Finset Filter Topology
open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] {w : E396Window}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_weighted_close {P : Finset ℕ} (hP : 0 < e396_mass P)
    (F G : ℕ → ℝ) (ε : ℝ)
    (h : ∀ p ∈ P, |F p - G p| ≤ ε) :
    |e396_weighted P F / e396_mass P - e396_weighted P G / e396_mass P| ≤ ε := by
  rw [← sub_div,abs_div,abs_of_pos hP, div_le_iff₀ hP, e396_weighted,
    e396_weighted, ← sum_sub_distrib,e396_mass,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro p hp
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)⁻¹),mul_comm ε]
  exact mul_le_mul_of_nonneg_left (h p hp) (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.prime_corr_approx [DecidableEq ι] {P : ℕ → Finset ℕ}
    (hP : w.AdmissibleP P) (f : ι → ℕ → ℕ → ℤ → ℝ) (r : ι)
    (hf : ∀ k : ℕ, ∃ M : ℝ, ∀ᶠ X in w.base, ∀ p ∈ P X, ∀ i,
      w.avg X (fun n => |f i X p n| ^ k) ≤ M)
    (hc : ∀ C : ℝ, 0 < C →
      Tendsto (fun X => e396_weighted (P X) (fun p => w.avg X (fun n =>
        ∏ i, if i=r then f i X p n else C * e396_cut01 C (f i X p n))) / e396_mass (P X))
        w.base (𝓝 0)) :
    Tendsto (fun X => e396_weighted (P X) (fun p => w.avg X (fun n =>
      ∏ i, f i X p n)) / e396_mass (P X)) w.base (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C,hC,hb⟩ := w.prime_trunc f P r hf (ε/2) (by positivity)
  have he := Metric.tendsto_nhds.mp (hc C hC) (ε/2) (by positivity)
  filter_upwards [hP.pos,hb,he] with X hp hbX heX
  have hi := e396_weighted_close hp _ _ _ hbX
  rw [← Real.dist_eq] at hi
  have hsum := add_lt_add_of_le_of_lt hi heX
  rw [add_halves] at hsum
  exact lt_of_le_of_lt (dist_triangle _ _ _) hsum

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.prime_corr_nonzero {Y : ℕ → ℕ} (hw : w.harmonic Y) (h : lowDigitLong id Y)
    {P : ℕ → Finset ℕ} (hP : w.AdmissibleP P)
    {M : ℕ → ℕ} (hPM : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ M X)
    (hslow : ∀ C : ℕ, ∀ᶠ X in w.base, C * M X ≤ X)
    {R : (ℕ → ℕ) → Prop} (hR : w.APscales P R)
    (x : w.A) (hx : ∀ C : ℕ, w.APmoments (fun X => C * M X) x)
    (a : ι → ℤ) (ha : Function.Injective a)
    {s : ℕ} (hs : Fintype.card ι + 1 ≤ s)
    (horth : ∀ z ∈ w.tests s R, w.E (x*z) = 0)
    (r : ι) (hr : a r ≠ 0) :
    Tendsto (fun X => e396_weighted (P X) (fun p => w.avg X (fun n =>
      ∏ i, x.val X (n+a i*(p:ℤ)))) / e396_mass (P X)) w.base (𝓝 0) := by
  classical
  obtain ⟨B,hB⟩ := e396_slope_bound a
  let f (i : ι) (X p : ℕ) (n : ℤ) := x.val X (n+a i*p)
  refine E396Window.prime_corr_approx hP f r ?_ ?_
  · intro k
    obtain ⟨A,hA⟩ := hx B k
    refine ⟨A,?_⟩
    filter_upwards [hA,hPM] with X hX hp
    intro p hp' i
    refine hX (a i*p) ?_
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg p),Nat.cast_mul]
    exact mul_le_mul (hB i) (by exact_mod_cast hp p hp') (by positivity) (by positivity)
  intro C hC
  let J := {i : ι // i ≠ r}
  let b (i : J) := a i.val
  let g (X : ℕ) (_ : J) (n : ℤ) := e396_cut01 C (x.val X n)
  have hab (i : J) : a r ≠ b i := fun hi => i.property (ha hi).symm
  have hs' : Fintype.card J + 2 ≤ s := by
    have hlt : Fintype.card J < Fintype.card ι :=
      Fintype.card_subtype_lt (p := fun i => i ≠ r) (x := r) (by simp)
    omega
  have hp := E396Window.prime_corr hw h hP hPM (hslow (4*B+1)) hR
    (hB r) (fun i : J => hB i.val) hr hab (g := g)
    (fun X i n => e396_cut01_bound hC _) (hx _)
    (fun z hz => horth z (w.tests_mono hs' (fun _ hz => hz) hz))
  refine E396Window.weighted_mul (fun X p => e396_AProw (a r) b (x.val X) (g X) p) _
    (C ^ Fintype.card J) ?_ hp
  intro X p n
  rw [e396_prod_except r, ite_eq_left rfl,e396_AProw]
  have hne (i : {i : ι // i ≠ r}) : i.val ≠ r := i.property
  simp only [hne, ite_false, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ]
  rw [mul_left_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.prime_corr_unbounded [Nonempty ι]
    {Y : ℕ → ℕ} (hw : w.harmonic Y) (h : lowDigitLong id Y)
    {P : ℕ → Finset ℕ} (hP : w.AdmissibleP P)
    {M : ℕ → ℕ} (hPM : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ M X)
    (hslow : ∀ C : ℕ, ∀ᶠ X in w.base, C * M X ≤ X)
    {R : (ℕ → ℕ) → Prop} (hR : w.APscales P R)
    (x : w.A) (hx : ∀ C : ℕ, w.APmoments (fun X => C * M X) x)
    (a : ι → ℤ) (ha : Function.Injective a)
    {s : ℕ} (hs : Fintype.card ι + 1 ≤ s)
    (horth : ∀ z ∈ w.tests s R, w.E (x*z) = 0) :
    Tendsto (fun X => e396_weighted (P X) (fun p => w.avg X (fun n =>
      ∏ i, x.val X (n+a i*(p:ℤ)))) / e396_mass (P X)) w.base (𝓝 0) := by
  classical
  by_cases hn : ∃ r, a r ≠ 0
  · obtain ⟨r,hr⟩ := hn
    exact E396Window.prime_corr_nonzero hw h hP hPM hslow hR x hx a ha hs horth r hr
  push Not at hn
  obtain ⟨r⟩ := (inferInstance : Nonempty ι)
  have he (X p : ℕ) (n : ℤ) : (∏ i, x.val X (n+a i*(p:ℤ))) = x.val X n := by
    rw [Finset.prod_eq_single_of_mem r (mem_univ r)]
    · simp [hn]
    intro i _ hi
    exact (hi (ha ((hn i).trans (hn r).symm))).elim
  have he' : w.E x = 0 := by simpa using horth 1 (w.tests s R).one_mem
  simp only [he]
  have hl := w.limit x
  rw [he'] at hl
  refine hl.congr' ?_
  filter_upwards [hP.pos] with X hp
  rw [e396_weighted,← sum_mul,← e396_mass,mul_comm,mul_div_cancel_right₀ _ hp.ne']


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.APscales.band {P : ℕ → Finset ℕ}
    {R : (ℕ → ℕ) → Prop} (H : ℕ → ℕ) (hR : R H)
    (hH : ∀ᶠ X in w.base, 0 < H X)
    (hP : ∀ c : ℕ, ∀ᶠ X in w.base, ∀ p ∈ P X, c * H X ≤ p) :
    w.APscales P R := by
  intro D hD h
  refine ⟨H,hR,hH,?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c,hc⟩ := exists_nat_gt ε⁻¹
  filter_upwards [hD.eventually (eventually_gt_atTop 0), h, hP (2*c)] with X hd hh hp
  obtain ⟨p,hp',_,hh'⟩ := hh
  have hi : (c:ℝ) * H X < D X := by
    have hu := (hp p hp').trans_lt hh'
    rw [mul_assoc] at hu
    exact_mod_cast (Nat.lt_of_mul_lt_mul_left hu : c * H X < D X)
  have hc' : ε⁻¹ * H X < D X :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc.le (by positivity)) hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ (by positivity)]
  rwa [inv_mul_lt_iff₀ hε] at hc'
end
end

                  
section
open scoped BigOperators
open Finset Filter Topology

noncomputable section

variable {ι Δ : Type*} [Fintype ι] {w : E396Window}
    {P Q : ℕ → Finset ℕ} {B H M : ℕ → ℕ} {D : ℕ → ℤ → Δ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.sup_slow (hp : w.PrimeBand P) (C : ℕ) :
    ∀ᶠ X in w.base, C * (P X).sup id ≤ X := by
  filter_upwards [hp.grow C,hp.small 2] with X hp' hs
  rcases (P X).eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_sup _ h id
  rw [he]
  exact (Nat.mul_le_mul_right p (hp' p hp).le).trans (by rw [← sq]; exact hs p hp)

                                                                   
                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.readable_distinct [Nonempty ι]
    (hp : w.PrimeBand P) (hw : w.harmonic B) (h : lowDigitLong id B)
    (hP : w.AdmissibleP P) {R : (ℕ → ℕ) → Prop} (hR : w.APscales P R)
    (hs : w.entropyScales P Q H)
    (hD : ∀ᶠ X in w.base, ∀ i k : ℤ,
      (∀ q ∈ Q X, (q:ℤ) ∣ i ↔ (q:ℤ) ∣ k) → D X i = D X k)
    {x : w.A} (hx : w.readable H D x)
    {s : ℕ} (hord : Fintype.card ι + 1 ≤ s)
    (horth : ∀ z ∈ w.tests s R, w.E (x*z) = 0)
    (v : ι → ℤ) (hv : Function.Injective v) :
    Tendsto (fun X => w.avg X (fun n => ∑ p ∈ P X, if (p : ℤ) ∣ n then
      ∏ i, (w.trim B x).val X (n+v i*(p:ℤ)) else 0)) w.base (𝓝 0) := by
  let T (X : ℕ) := (P X).sup id
  have hT : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ T X := Eventually.of_forall
    fun _ _ ht => Finset.le_sup (f := id) ht
  have ht := E396Window.prime_corr_unbounded hw h hP hT hp.sup_slow hR
    (w.trim B x) (fun C => hw.APmoments_trim _ (hp.sup_slow C) x) v hv hord
    (fun z hz => (hw.E_trim_mul x z).trans (horth z hz))
  have hg := (hp.readable_discrepancy hw h v hs hD hx).add (ht.mul (hp.mass_tendsto hw h))
  rw [zero_mul,add_zero] at hg
  refine hg.congr' ?_
  filter_upwards [hP.pos] with X hX
  rw [show e396_pmass P X = e396_mass (P X) from rfl, div_mul_cancel₀ _ hX.ne']
  unfold e396_weighted
  rw [sub_add_cancel]

                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.readable_orth
    (hp : w.PrimeBand P) (hw : w.harmonic B) (h : lowDigitLong id B)
    (hP : w.AdmissibleP P) {R : (ℕ → ℕ) → Prop} (hR : w.APscales P R)
    (hs : w.entropyScales P Q H)
    (hD : ∀ᶠ X in w.base, ∀ i k : ℤ,
      (∀ q ∈ Q X, (q:ℤ) ∣ i ↔ (q:ℤ) ∣ k) → D X i = D X k)
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ M X)
    {d s : ℕ} [Nontrivial (Fin d)] (hord : 2^d+1 ≤ s)
    {R₀ : (ℕ → ℕ) → Prop} (hr : ∀ L, R₀ L → Tendsto L w.base atTop)
    {S : w.A} (hS : 0 ≤ S ∧ S ≤ 1) (hT : S ∈ w.tests d R₀)
    {x : w.A} (hx : w.readable H D x)
    (horth : ∀ z ∈ w.tests s R, w.E (x*z) = 0) :
    w.E (x * hp.sample hw h S hS) = 0 := by
  obtain ⟨δ,hd,hδ⟩ := hs.mass
  have hL : 0 < w.E (hp.array hw h) :=
    hd.trans_le (ge_of_tendsto (hp.mass_tendsto hw h) hδ)
  refine hp.sample_orth hw h hL hsize hM d R₀ hr x ?_ S hS hT
  exact hp.readable_distinct hw h hP hR hs hD hx
    (by simpa only [Fintype.card_finset,Fintype.card_fin] using hord) horth

end
end

                
section
open Filter Finset Topology

                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_log_pow_lt_exp (k : ℕ) (hk : 0 < k) :
    ∀ X, (Nat.log 2 X)^k < 2 ^ (k * (e396_H X + 1)) := by
  intro X
  rw [Nat.mul_comm k, pow_mul]
  exact pow_lt_pow_left₀ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.log 2 X))
    (Nat.zero_le _) hk.ne'

                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_H_pow_mul_L_pow_le {D m : ℕ} (hm : m < D) (c k : ℕ) :
    ∀ᶠ X in atTop, c * e396_H X ^ k * e396_L D X ^ m ≤ Nat.log 2 X := by
  have hD : 0 < D := Nat.zero_lt_of_lt hm
  filter_upwards [e396_H_pow_le_L hD c k, e396_L_pow_le hD] with X h hX
  refine (Nat.mul_le_mul_right _ h).trans (le_trans ?_ hX)
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by unfold e396_L; positivity) hm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_exp_H_mul_L_le {D m : ℕ} (hm : m < D) (c k : ℕ) :
    ∀ᶠ X in atTop, 2 ^ (c * e396_H X ^ k * e396_L D X ^ m) ≤ X := by
  filter_upwards [e396_H_pow_mul_L_pow_le hm c k, eventually_gt_atTop 0] with X h hX
  exact Nat.pow_le_of_le_log hX.ne' h

                                                                   
                                                                      
                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cost_polylog {D m : ℕ} (hm : m < D) (c k : ℕ) :
    ∀ᶠ X in atTop,
      2 ^ (80 * (c * (e396_L D X)^m) * (k * (e396_H X + 1)+1)^2) ≤ X := by
  filter_upwards [e396_exp_H_mul_L_le hm (80*c*(2*k+1)^2) 2,
    e396_tendsto_H.eventually_ge_atTop 1] with X h hX
  refine le_trans (Nat.pow_le_pow_right (by decide) ?_) h
  have hl : k * (e396_H X + 1) + 1 ≤ (2*k+1) * e396_H X := by
    nlinarith only [hX, Nat.mul_le_mul_left k hX]
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2)).trans_eq ?_
  ring
end

                 
section
                                            
open Finset Filter Topology
noncomputable section

variable {w : E396Window} {P Q : ℕ → Finset ℕ} {H : ℕ → ℕ} {D m k : ℕ}

                                                                        
                                                                         
                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.entropyScales.polylog
    (hg : Tendsto H w.base atTop)
    (hp : ∀ᶠ X in w.base, ∀ p ∈ P X, Nat.Prime p)
    (hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X in w.base, δ ≤ e396_mass (P X))
    (hq : ∀ᶠ X in w.base, ∀ q ∈ Q X, Nat.Prime q)
    (hd : ∀ᶠ X in w.base, Disjoint (P X) (Q X))
    (hm : m < D)
    (hP : ∀ᶠ X in w.base, ∀ p ∈ P X, 2 * H X ≤ p ∧ p ≤ e396_L D X ^ m)
    (hQ : ∀ᶠ X in w.base, ∀ q ∈ Q X, q ≤ (Nat.log 2 X) ^ k) :
    w.entropyScales P Q H := by
  refine ⟨hg,hp,hδ,hq,hd,?_⟩
  intro c hc
  obtain ⟨δ,hδ,hmass⟩ := hδ
  have hc' : ∀ᶠ X in atTop, 2*c * e396_L D X ^ m ≤ Nat.log 2 X := by
    simpa using e396_H_pow_mul_L_pow_le hm (2*c) 0
  filter_upwards [hP,hQ,hmass,hg.eventually_gt_atTop 0,
    w.cofinal hc',w.cofinal (e396_cost_polylog hm (2*c) (k+1)),
    w.cofinal (e396_tendsto_log.eventually_ge_atTop 1)]
    with X hP' hQ' hmass' hH hsmall hcost hlog
  let T := e396_L D X ^ m
  have hpos : 0 < T := by unfold T e396_L; positivity
  have hnonempty : (P X).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,e396_mass,sum_empty] at hmass'
    exact hδ.not_ge hmass'
  obtain ⟨p,hp'⟩ := hnonempty
  have hHT : H X ≤ T := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
    ((hP' _ hp').1.trans (hP' _ hp').2)
  let j := Nat.log 2 (H X) + 1
  let L := Nat.log 2 T + 1 - j
  have hJL : j+L = Nat.log 2 T + 1 := Nat.add_sub_of_le
    (Nat.add_le_add_right (Nat.log_mono_right hHT) 1)
  have hcT : c * 2 ^ (j+L) ≤ 2*c * T := by
    rw [hJL,pow_succ]
    calc
      _ ≤ c * (T * 2) := Nat.mul_le_mul_left c (Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ hpos.ne'))
      _ = _ := by ring
  have hk : Nat.log 2 X ≤ (Nat.log 2 X)^(k+1) := by
    simpa using Nat.pow_le_pow_right hlog (show 1 ≤ k+1 by omega)
  have hk' := e396_log_pow_lt_exp (k+1) (by omega) X
  refine ⟨j,L,(k+1)*(e396_H X+1),(Nat.lt_pow_succ_log_self (by decide) (H X)).le,
    ?_,?_,hcT.trans (hsmall.trans (hk.trans hk'.le)),?_⟩
  · intro p hp''
    rw [hJL]
    refine ⟨Nat.le_log_of_pow_le (by decide) ?_,Nat.lt_succ_of_le (Nat.log_mono_right (hP' _ hp'').2)⟩
    unfold j
    rw [pow_succ']
    exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hH.ne')).trans (hP' _ hp'').1
  · intro q hq'
    exact ((hQ' q hq').trans (Nat.pow_le_pow_right hlog (Nat.le_succ k))).trans_lt hk'
  · refine (Nat.pow_le_pow_right (by decide) ?_).trans hcost
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcT)


                      
end
end

            
section
open Filter Topology Finset Function

noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_letters (Q : ℕ → Finset ℕ) (X : ℕ) (n : ℤ) :=
  (Q X).filter fun q : ℕ => (q:ℤ) ∣ n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_letters_eq (Q : ℕ → Finset ℕ) (X : ℕ) (n m : ℤ) :
    e396_letters Q X n = e396_letters Q X m ↔
      ∀ p ∈ Q X, (p:ℤ) ∣ n ↔ (p:ℤ) ∣ m := by
  constructor
  · intro h p hp
    have hh := Finset.ext_iff.mp h p
    simpa [e396_letters,hp] using hh
  · exact fun h => filter_congr h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.reader (w : E396Window) (P : ℕ → Finset ℕ) (H : ℕ → ℕ) (x : w.A) :=
  ∃ Q : ℕ → Finset ℕ, w.entropyScales P Q H ∧ w.readable H (e396_letters Q) x

variable {w : E396Window} {J : ℕ} {P : Fin J → ℕ → Finset ℕ} {B H L M : ℕ → ℕ}
    {x : w.A} {d s : ℕ} {R : (ℕ → ℕ) → Prop}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.harmonic.weight (hw : w.harmonic B) (h : lowDigitLong id B)
    (P : Fin J → ℕ → Finset ℕ) (ν : w.A) : Prop :=
  0 ≤ ν ∧ w.E ν = 1 ∧ ∃ (ι : Type) (_ : Fintype ι)
    (Q : ι → ℕ → Finset ℕ) (hQ : ∀ i, w.PrimeBand (Q i)) (k : ℕ),
      (∀ i j, i ≠ j → ∀ᶠ X in w.base, Disjoint (Q i X) (Q j X)) ∧
      (∀ i j, ∀ᶠ X in w.base, Disjoint (Q i X) (P j X)) ∧
      (∀ i, ∀ᶠ X in w.base, ∀ q ∈ Q i X, q ≤ (Nat.log 2 X)^k) ∧
      ν ∈ hw.primePoly h hQ

variable {hw : w.harmonic B} {h : lowDigitLong id B} {ν : w.A}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.weight.marginal (hν : hw.weight h P ν)
    (s : ℕ) [NeZero s] [Nontrivial (Fin s)] (L : ℕ → ℕ)
    (hL : Tendsto L w.base atTop) :
    ∀ z ∈ w.tests s (fun T => T = L), w.E ((ν - 1) * z) = 0 := by
  obtain ⟨_,hn,ι,_,Q,hQ,k,hd,_,_,hp⟩ := hν
  exact hw.primePoly_centered h hQ hd s (fun T => T = L) (by rintro _ rfl; exact hL) ν hp hn


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.weight.moments (hν : hw.weight h P ν)
    (j : Fin J) (hp : w.PrimeBand (P j)) :
    w.E (ν * hp.array hw h) = w.E (hp.array hw h) ∧
    w.E (ν * (hp.array hw h * (hp.array hw h - 1))) = w.E (hp.array hw h)^2 := by
  obtain ⟨_,hn,ι,_,Q,hQ,k,hd,hd',_,ht⟩ := hν
  have he (b : ℕ) := hw.E_indep_fall h hQ hd hp (fun i => hd' i j) ν ht b
  constructor
  · simpa only [hp.fall_one,hn,one_mul] using he 1
  · rw [mul_sub,mul_one,← sq,hp.array_sq,hp.fall_one,add_sub_cancel_right]
    rw [he 2,hp.E_fall,hn,one_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.sideLaw (w : E396Window) (P : ℕ → Finset ℕ) (H : ℕ → ℕ) : Prop :=
  ∀ (Q : ℕ → Finset ℕ) (k : ℕ), (∀ᶠ X in w.base, ∀ q ∈ Q X, q.Prime) →
    (∀ᶠ X in w.base, Disjoint (P X) (Q X)) →
    (∀ᶠ X in w.base, ∀ q ∈ Q X, q ≤ (Nat.log 2 X)^k) →
      w.entropyScales P Q H

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.weight.readable (hν : hw.weight h P ν)
    (j : Fin J) (hs : w.sideLaw (P j) H) :
    ∃ Q : ℕ → Finset ℕ, w.entropyScales (P j) Q H ∧ w.readable H (e396_letters Q) ν := by
  obtain ⟨_,_,ι,_,Q,hQ,k,_,hd,hk,ht⟩ := hν
  let U (X : ℕ) := univ.biUnion (fun i => Q i X)
  have hc (X : ℕ) (p : ℕ) : p ∈ U X ↔ ∃ i, p ∈ Q i X := by simp [U]
  refine ⟨U, hs U k ?_ ?_ ?_, hw.primePoly_readable h hQ ?_ ht⟩
  · filter_upwards [eventually_all.mpr (fun i => (hQ i).prime)] with X hX p hp
    obtain ⟨i,hi⟩ := (hc X p).mp hp
    exact hX i p hi
  · filter_upwards [eventually_all.mpr (fun i => hd i j)] with X hX
    refine Finset.disjoint_left.mpr ?_
    intro p hp hp'
    obtain ⟨i,hi⟩ := (hc X p).mp hp'
    exact Finset.disjoint_left.mp (hX i) hi hp
  · filter_upwards [eventually_all.mpr hk] with X hX p hp
    obtain ⟨i,hi⟩ := (hc X p).mp hp
    exact hX i p hi
  · intro i
    exact Eventually.of_forall fun X n m he p hp =>
      (e396_letters_eq U X n m).mp he p ((hc X p).mpr ⟨i,hp⟩)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.sample_project {U : ℕ → Finset ℕ}
    (hu : w.PrimeBand U) (hw : w.harmonic B) (h : lowDigitLong id B)
    (hU : 0 < w.E (hu.array hw h)) (S : w.A) (hS : 0 ≤ S ∧ S ≤ 1)
    (s : ℕ) [NeZero s] [Nontrivial (Fin s)] (L : ℕ → ℕ)
    (hL : Tendsto L w.base atTop) :
    ∃ T : w.A, w.isEstimator (w.tests s (fun a => a = L)) T ∧
      ∀ z ∈ w.tests s (fun a => a = L), w.E ((hu.sample hw h S hS - T)*z) = 0 := by
  let W := (w.E (hu.array hw h))⁻¹ • hu.array hw h
  have hn : w.E W = 1 := by
    unfold W
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hU.ne']
  have hh (i : Unit) : w.PrimeBand ((fun _ : Unit => U) i) := hu
  have hm : W ∈ hw.primePoly h (Q := fun _ : Unit => U) hh :=
    (hw.primePoly h hh).smul_mem (hw.primePoly_mem h hh ()) _
  have hb := hu.sample_bounds hw h S hS
  exact w.test_project _ (w.duals_bdd s (fun a => a = L)) _ W hb.1 hb.2
    (hw.primePoly_centered h hh (fun i j he => (he (Subsingleton.elim i j)).elim)
      s (fun a => a = L) (by rintro _ rfl; exact hL) W hm hn)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.reader_orth {U : ℕ → Finset ℕ}
    (hu : w.PrimeBand U) (hw : w.harmonic B) (h : lowDigitLong id B)
    (hP : w.AdmissibleP U) (hap : w.APscales U (fun T => T = L))
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ U X, p ≤ M X)
    [Nontrivial (Fin d)] (hord : 2^d+1 ≤ s) (hr : ∀ T, R T → Tendsto T w.base atTop)
    {S : w.A} (hS : 0 ≤ S ∧ S ≤ 1) (hT : S ∈ w.tests d R)
    (hx : w.reader U H x) (ho : ∀ z ∈ w.tests s (fun T => T = L), w.E (x*z) = 0) :
    w.E (x * hu.sample hw h S hS) = 0 := by
  obtain ⟨Q,hQ,hx⟩ := hx
  exact hu.readable_orth hw h hP hap hQ
    (Eventually.of_forall fun X i k hh => (e396_letters_eq Q X i k).mpr hh)
    hsize hM hord hr hS hT hx ho
end
end

                     
section
open Filter Topology Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.nu_weight {w : E396Window} {B : ℕ → ℕ} {U : ℕ → Finset ℕ}
    (hu : w.PrimeBand U) (hw : w.harmonic B) (h : lowDigitLong id B)
    (hU : 0 < w.E (hu.array hw h)) (M : ℕ) {J : ℕ} (P : Fin J → ℕ → Finset ℕ)
    (hd : ∀ j, ∀ᶠ X in w.base, Disjoint (U X) (P j X)) (k : ℕ)
    (hk : ∀ᶠ X in w.base, ∀ q ∈ U X, q ≤ (Nat.log 2 X)^k) :
    hw.weight h P (hu.nu hw h M) :=
  ⟨hu.nu_nonneg hw h M,hu.E_nu hw h hU M,Unit,inferInstance,fun _ => U,fun _ => hu,k,
    fun _ _ hne => (hne (Subsingleton.elim _ _)).elim,fun _ => hd,fun _ => hk,hu.nu_mem hw h M⟩
end

                      
section
open Filter Topology Finset

variable {w : E396Window} {B L : ℕ → ℕ} {U : ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.nuAvg_weight (hu : w.PrimeBand U) (hw : w.harmonic B)
    (h : lowDigitLong id B) (hU : 0 < w.E (hu.array hw h)) (M : ℕ)
    {J : ℕ} (P : Fin J → ℕ → Finset ℕ)
    (hd : ∀ j, ∀ᶠ X in w.base, Disjoint (U X) (P j X)) (k : ℕ)
    (hk : ∀ᶠ X in w.base, ∀ q ∈ U X, q ≤ (Nat.log 2 X)^k) :
    hw.weight h P (w.nuAvg (hu.nu hw h) M) :=
  ⟨E396Window.nuAvg_pos (hu.nu_nonneg hw h) M,
    E396Window.nuAvg_E (hu.E_nu hw h hU) M,Unit,inferInstance,fun _ => U,fun _ => hu,k,
    fun _ _ hne => (hne (Subsingleton.elim _ _)).elim,fun _ => hd,fun _ => hk,
    E396Window.nuAvg_mem (hu.nu_mem hw h) M⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.E_Y_nuAvg (hu : w.PrimeBand U) (hw : w.harmonic B)
    (h : lowDigitLong id B) (hU : 0 < w.E (hu.array hw h))
    (hsize : Tendsto (fun X => Real.log ((L X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ U X, p ≤ L X)
    (u M : ℕ) :
    w.E (w.Y u * w.nuAvg (hu.nu hw h) M) = w.E (w.Y u) := by
  have hh := w.nuAvg_pair (hu.nu hw h) M (w.Y u) 1
  simpa only [mul_one,hu.E_Y_nu hw h hU hsize hM,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one,inv_mul_cancel_left₀ (by positivity : (M:ℝ)+1 ≠ 0)]
    using hh
end

              
section
open Finset Filter Topology

                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_band_mass (T U : ℕ) : ℝ :=
  ∑ p ∈ (Ico T U).filter Nat.Prime, (p:ℝ)⁻¹

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_band_nonneg (T U : ℕ) : 0 ≤ e396_band_mass T U :=
  Finset.sum_nonneg fun _ _ => by positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_band_join {T U V : ℕ} (ht : T ≤ U) (hu : U ≤ V) :
    e396_band_mass T V = e396_band_mass T U + e396_band_mass U V := by
  simp only [e396_band_mass, Finset.sum_filter]
  exact (Finset.sum_Ico_consecutive _ ht hu).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_band_mono {T U V : ℕ} (h : U ≤ V) :
    e396_band_mass T U ≤ e396_band_mass T V := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro p hp
  obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp hp).1
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,hu.trans_le h⟩,(mem_filter.mp hp).2⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_band_square_upper {T : ℕ} (hT : 1 < T) :
    e396_band_mass T (T^2) ≤ 4 := by
  let S := (Ico T (T^2)).filter Nat.Prime
  let U := T^2
  have hs : ∀ p ∈ S, Nat.Prime p ∧ p ≤ U ∧ U ≤ p^2 := by
    intro p hp
    obtain ⟨hle,hp'⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ico.mp hle
    exact ⟨hp',hu.le,Nat.pow_le_pow_left hl _⟩
  have ht := tail_recip_band (Nat.one_lt_pow (by decide : 2 ≠ 0) hT) S hs
  have hU : 0 < (U:ℝ) := by unfold U; positivity
  apply le_of_mul_le_mul_left _ hU
  rw [e396_band_mass,Finset.mul_sum]
  trans ∑ p ∈ S, 2 * ((U / p:ℕ):ℝ)
  · apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hpp,hle,_⟩ := hs p hp
    have hu : U ≤ 2*(U/p)*p := by
      have hx := Nat.lt_mul_div_succ U hpp.pos
      have hy : 1 ≤ U / p := (Nat.one_le_div_iff hpp.pos).mpr hle
      rw [mul_comm _ p]
      exact hx.le.trans (Nat.mul_le_mul_left p (by omega))
    rw [← div_eq_mul_inv, div_le_iff₀ (by exact_mod_cast hpp.pos)]
    exact_mod_cast hu
  · rw [← Finset.mul_sum, ← Nat.cast_sum]
    have he : (((∑ p ∈ S, U/p : ℕ)):ℝ) ≤ 2*U := by exact_mod_cast ht
    linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_theta_lower :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) * Real.log 2 / 2 ≤ Chebyshev.theta n := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1 / 2)).bound
    (by positivity : 0 < Real.log 2 / 8)
  filter_upwards [eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually he] with n hn hn'
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by linarith
  have ha := Real.log_nonneg hn1
  simp only [Real.norm_eq_abs,abs_of_nonneg ha,← Real.sqrt_eq_rpow,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hn'
  have hb : Real.log ((n:ℝ)+1) ≤ 2 * Real.log n := by
    rw [two_mul, ← Real.log_mul (by positivity : (n:ℝ) ≠ 0) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hc : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn1
  have hd : 2 * Real.sqrt n * Real.log n ≤ (n:ℝ)*Real.log 2 / 4 := by
    have hh := mul_le_mul_of_nonneg_left hn' (by positivity : 0 ≤ 2 * Real.sqrt n)
    apply hh.trans
    have := congrArg (fun x : ℝ => x * Real.log 2) (Real.sq_sqrt (Nat.cast_nonneg n))
    linarith
  refine le_trans ?_ (Chebyshev.theta_ge n)
  nlinarith [mul_le_mul_of_nonneg_right hc ha]

                                                                     
                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_band_chunk {T t : ℕ} (hT : 1 < T) (ht : T ≤ t) (hu : 16*t ≤ T^2)
    (htheta : ((8*t:ℕ):ℝ) * Real.log 2 / 2 ≤ Chebyshev.theta (8*t:ℕ)) :
    Real.log 2 ≤ 8 * Real.log T * e396_band_mass t (16*t) := by
  have ht0 : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hlogT : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num),two_mul]
  have htheta' := Chebyshev.theta_le_log4_mul_x (by positivity : 0 ≤ (t:ℝ))
  rw [h4] at htheta'
  have he : 2 * (t:ℝ) * Real.log 2 ≤
      Chebyshev.theta (8*t:ℕ) - Chebyshev.theta t := by
    rw [Nat.cast_mul,Nat.cast_ofNat] at htheta ⊢
    linarith
  let S := Nat.primesLE (8*t) \ Nat.primesLE t
  have hd : Chebyshev.theta (8*t:ℕ) - Chebyshev.theta t =
      ∑ p ∈ S, Real.log p := by
    rw [Chebyshev.theta_eq_sum_primesLE_log,Chebyshev.theta_eq_sum_primesLE_log]
    exact (eq_sub_iff_add_eq.mpr (sum_sdiff (Nat.primesLE_mono (by omega : t ≤ 8*t)))).symm
  have hs : S ⊆ (Ico t (16*t)).filter Nat.Prime := by
    intro p hp
    obtain ⟨hl,hu'⟩ := mem_sdiff.mp hp
    obtain ⟨hl,hp'⟩ := Nat.mem_primesLE.mp hl
    have hne : ¬p ≤ t := fun h => hu' (Nat.mem_primesLE.mpr ⟨h,hp'⟩)
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hp'⟩
  have hg : (∑ p ∈ S, Real.log p) ≤ 8 * (t:ℝ) * (2 * Real.log T) *
      e396_band_mass t (16*t) := by
    unfold e396_band_mass
    rw [mul_sum]
    refine le_trans (b := ∑ p ∈ S, 8 * (t:ℝ) * (2 * Real.log T) * (p:ℝ)⁻¹)
      (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
    intro p hp
    obtain ⟨hp8,hpp⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hpp.pos
    have hplog : Real.log p ≤ 2 * Real.log T := by
      have h := Real.log_le_log hp0 (show (p:ℝ) ≤ (T:ℝ)^2 by
        exact_mod_cast (show p ≤ T^2 by omega))
      simpa only [Real.log_pow,Nat.cast_ofNat] using h
    rw [← div_eq_mul_inv, le_div_iff₀ hp0, mul_comm (Real.log _)]
    exact mul_le_mul_of_nonneg_left hplog hp0.le |>.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hp8) (by positivity))
  rw [hd] at he
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*t by positivity)
  exact (he.trans hg).trans_eq (by ring)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_band_chunks {T : ℕ} (hT : 1 < T)
    (htheta : ∀ n : ℕ, T ≤ n → (n:ℝ) * Real.log 2 / 2 ≤ Chebyshev.theta n)
    (m : ℕ) (hm : 16^m ≤ T) :
    (m:ℝ) * Real.log 2 ≤ 8 * Real.log T * e396_band_mass T (16^m*T) := by
  induction m with
  | zero => simp [e396_band_mass]
  | succ m ih =>
    rw [pow_succ'] at hm ⊢
    have hu : 16 * (16^m*T) ≤ T^2 := by
      rw [← mul_assoc, sq]
      exact Nat.mul_le_mul_right T hm
    have ht : T ≤ 16^m*T := Nat.le_mul_of_pos_left _ (by positivity)
    have hc := e396_band_chunk hT ht hu (htheta _ (by omega))
    rw [Nat.cast_succ,add_mul,one_mul,mul_assoc (16:ℕ),
      e396_band_join ht (by omega : 16^m * T ≤ 16 * (16^m * T)), mul_add]
    exact add_le_add (ih (by omega)) hc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_band_log_bound {T : ℕ} (hT : 16 ≤ T) :
    Real.log T ≤ 8 * ((Nat.log 16 T:ℕ):ℝ) * Real.log 2 := by
  let m := Nat.log 16 T
  have hm : 1 ≤ m := Nat.le_log_of_pow_le (by decide : 1 < (16:ℕ)) (by simpa using hT)
  have he : T < 16^(m+1) := Nat.lt_pow_succ_log_self (by decide : 1 < (16:ℕ)) T
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow,Nat.cast_ofNat]
  have hu := Real.log_le_log (by positivity : 0 < (T:ℝ)) (by
    exact_mod_cast he.le : (T:ℝ) ≤ (16:ℝ)^(m+1))
  rw [Real.log_pow,Nat.cast_succ,h16] at hu
  have hb : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  change Real.log T ≤ 8 * (m:ℝ) * Real.log 2
  nlinarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_band_square :
    ∀ᶠ T : ℕ in atTop, 1/64 ≤ e396_band_mass T (T^2) ∧ e396_band_mass T (T^2) ≤ 4 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 e396_theta_lower
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 16] with T ht hT
  have hp : 1 < T := by omega
  have hlog : 0 < Real.log T := Real.log_pos (by exact_mod_cast hp)
  have hl := e396_band_log_bound hT
  have hm := Nat.pow_log_le_self 16 (by omega : T ≠ 0)
  have hh := e396_band_chunks hp (fun n hn => hN n (ht.trans hn)) _ hm
  have hu : 16^Nat.log 16 T*T ≤ T^2 := by rw [sq]; exact Nat.mul_le_mul_right T hm
  refine ⟨le_trans ?_ (e396_band_mono hu),e396_band_square_upper hp⟩
  apply le_of_mul_le_mul_left _ hlog
  linarith

                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_band_square_chain :
    ∀ᶠ T : ℕ in atTop, ∀ j : ℕ,
      (j:ℝ)/64 ≤ e396_band_mass T (T^(2^j)) ∧
        e396_band_mass T (T^(2^j)) ≤ 4 * (j:ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 e396_band_square
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 2] with T ht hT
  intro j
  induction j with
  | zero => simp [e396_band_mass]
  | succ j ih =>
    have hu : T ≤ T^(2^j) := Nat.le_self_pow (by positivity) _
    have hv : T^(2^j) ≤ (T^(2^j))^2 := Nat.le_self_pow (by decide) _
    have hh := hN _ (ht.trans hu)
    rw [pow_succ 2, pow_mul, e396_band_join hu hv,Nat.cast_succ]
    constructor <;> linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_band_increment {T U : ℕ} (ht : 0 < T) (hu : T ≤ U) :
    e396_band_mass U (U+1) ≤ (T:ℝ)⁻¹ := by
  have he : Ico U (U+1) = {U} := by ext n; simp
  have hinv := inv_anti₀ (by exact_mod_cast ht : (0:ℝ) < T)
    (by exact_mod_cast hu : (T:ℝ) ≤ U)
  rw [e396_band_mass, he, Finset.sum_filter, sum_singleton]
  split <;> first | exact hinv | positivity

                                                                   
                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_band_prefix {L V : ℕ} {m : ℝ} (hL : 0 < L) (hV : L ≤ V)
    (hm : 0 ≤ m) (hv : m ≤ e396_band_mass L V) :
    ∃ U : ℕ, L ≤ U ∧ U ≤ V ∧ m ≤ e396_band_mass L U ∧
      e396_band_mass L U ≤ m + (L:ℝ)⁻¹ := by
  induction V, hV using Nat.le_induction with
  | base =>
    exact ⟨L,le_rfl,le_rfl,hv,by simp [e396_band_mass]; positivity⟩
  | succ V hV ih =>
    by_cases h : m ≤ e396_band_mass L V
    · obtain ⟨U,hu,hu',he,he'⟩ := ih h
      exact ⟨U,hu,hu'.trans (Nat.le_succ _),he,he'⟩
    · refine ⟨V+1, hV.trans (Nat.le_succ _),le_rfl,hv,?_⟩
      rw [e396_band_join hV (Nat.le_succ V)]
      exact add_le_add (le_of_not_ge h) (e396_band_increment hL hV)

                                                                     
                                                                       
                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_band_target (m : ℝ) (hm : 0 ≤ m) :
    ∃ K : ℕ, 1 < K ∧ ∀ᶠ L : ℕ in atTop, ∃ U : ℕ, L ≤ U ∧ U ≤ L^K ∧
      m ≤ e396_band_mass L U ∧ e396_band_mass L U ≤ m + (L:ℝ)⁻¹ := by
  obtain ⟨j,hj⟩ := exists_nat_gt (64*m)
  have hj0 : (0:ℝ) < j := lt_of_le_of_lt (by positivity) hj
  have hj' : j ≠ 0 := Nat.ne_of_gt (by exact_mod_cast hj0)
  refine ⟨2^j,Nat.one_lt_pow hj' (by decide),?_⟩
  filter_upwards [eventually_gt_atTop 0,e396_band_square_chain] with L hL he
  exact e396_band_prefix hL (Nat.le_self_pow (by positivity) _) hm
    ((show m ≤ j/64 by linarith).trans (he j).1)

                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_reciprocal_square :
    ∀ᶠ T : ℕ in atTop,
      1/64 ≤ ∑ p ∈ (Ico T (T^2)).filter Nat.Prime, (p:ℝ)⁻¹ ∧
      (∑ p ∈ (Ico T (T^2)).filter Nat.Prime, (p:ℝ)⁻¹) ≤ 4 :=
  e396_band_square


                                                                       
                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_prime_bands (m : ℝ) (hm : 0 ≤ m) :
    ∃ (K : ℕ) (P : ℕ → Finset ℕ), 1 < K ∧
      (∀ L, ∃ U, L ≤ U ∧ U ≤ L^K ∧ P L = (Ico L U).filter Nat.Prime) ∧
      (∀ L, ∀ p ∈ P L, p.Prime ∧ L ≤ p ∧ p < L^K) ∧
      (∀ᶠ L : ℕ in atTop, m ≤ ∑ p ∈ P L, (p:ℝ)⁻¹ ∧
        (∑ p ∈ P L, (p:ℝ)⁻¹) ≤ m + (L:ℝ)⁻¹) ∧
      Tendsto (fun L => ∑ p ∈ P L, (p:ℝ)⁻¹) atTop (𝓝 m) := by
  obtain ⟨K,hK,hs⟩ := e396_band_target m hm
  obtain ⟨N,hN⟩ := eventually_atTop.1 hs
  have hex (L : ℕ) : ∃ U : ℕ, L ≤ U ∧ U ≤ L^K ∧ (N ≤ L →
      m ≤ e396_band_mass L U ∧ e396_band_mass L U ≤ m + (L:ℝ)⁻¹) := by
    by_cases h : N ≤ L
    · obtain ⟨U,hU,hU',hh⟩ := hN L h
      exact ⟨U,hU,hU',fun _ => hh⟩
    exact ⟨L,le_rfl,Nat.le_self_pow (by omega) _,fun ht => (h ht).elim⟩
  choose U hU hU' hmass using hex
  let P (L : ℕ) := (Ico L (U L)).filter Nat.Prime
  have hev : ∀ᶠ L in atTop, m ≤ ∑ p ∈ P L, (p:ℝ)⁻¹ ∧
      (∑ p ∈ P L, (p:ℝ)⁻¹) ≤ m + (L:ℝ)⁻¹ := eventually_atTop.2 ⟨N,hmass⟩
  refine ⟨K,P,hK,fun L => ⟨U L,hU L,hU' L,rfl⟩,?_,hev,?_⟩
  · intro L p hp
    obtain ⟨hp,hq⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ico.mp hp
    exact ⟨hq,hl,hu.trans_le (hU' L)⟩
  · have hh : Tendsto (fun L : ℕ => m + (L:ℝ)⁻¹) atTop (𝓝 m) := by
      simpa only [add_zero,Pi.inv_apply] using
        (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.const_add m
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (hev.mono fun _ h => h.1) (hev.mono fun _ h => h.2)
end

               
section
open Finset Filter Topology

                                                                   
                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.AdmissibleP.power_band {w : E396Window} {L : ℕ → ℕ}
    (hL : Tendsto L w.base atTop) {K : ℕ} {P : ℕ → Finset ℕ}
    (hs : ∀ᶠ X in w.base, ∀ p ∈ P X, p.Prime ∧ L X ≤ p ∧ p < L X ^ K)
    {m : ℝ} (hm : 0 < m) (hmass : ∀ᶠ X in w.base, m ≤ e396_pmass P X) :
    w.AdmissibleP P := by
  let k := fun X => Nat.log 2 (L X)
  have hk : Tendsto k w.base atTop := by
    refine tendsto_atTop.2 ?_
    intro j
    filter_upwards [hL.eventually (eventually_ge_atTop (2^j))] with X hX
    exact Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ)) hX
  refine E396Window.AdmissibleP.band w P k (2*K) m hm hk
    (hs.mono fun _ h _ hp => (h _ hp).1) ?_ hmass
  filter_upwards [hs,hk.eventually (eventually_ge_atTop 1)] with X hX hkX
  intro p hp
  obtain ⟨hp',hl,hu⟩ := hX p hp
  refine ⟨Nat.log_mono_right hl, ?_⟩
  have he : p < 2 ^ ((k X + 1) * K) := by
    rw [pow_mul]
    exact hu.trans_le (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ))
      (L X)).le K)
  have hlog := (Nat.log_lt_iff_lt_pow (by decide : 1 < (2:ℕ)) hp'.ne_zero).mpr he
  refine hlog.le.trans ?_
  calc
    _ ≤ 2 * k X * K := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

                                                                     
                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.target_bands (w : E396Window) (m : ℝ) (hm : 0 < m) :
    ∃ (K : ℕ) (P : ℕ → Finset ℕ), 1 < K ∧
      (∀ L, ∀ p ∈ P L, p.Prime ∧ L ≤ p ∧ p < L^K) ∧
      ∀ L : ℕ → ℕ, Tendsto L w.base atTop →
        (∀ k : ℕ, ∀ᶠ X in w.base, L X ^ k ≤ X) →
        w.PrimeBand (P ∘ L) ∧ w.AdmissibleP (P ∘ L) ∧
        (∀ᶠ X in w.base, m ≤ e396_pmass (P ∘ L) X) ∧
        Tendsto (e396_pmass (P ∘ L)) w.base (𝓝 m) := by
  obtain ⟨K,P,hK,_,hp,he,ht⟩ := e396_prime_bands m hm.le
  refine ⟨K,P,hK,hp,?_⟩
  intro L hL hs
  have hh : ∀ᶠ X in w.base, m ≤ e396_pmass (P ∘ L) X :=
    (hL.eventually he).mono fun _ he' => he'.1
  have ht' : Tendsto (e396_pmass (P ∘ L)) w.base (𝓝 m) := ht.comp hL
  have hb : ∀ᶠ X in w.base, ∀ p ∈ (P ∘ L) X, p.Prime ∧ L X ≤ p ∧ p < L X ^ K :=
    Eventually.of_forall fun X => hp (L X)
  refine ⟨⟨?_,?_,?_,?_⟩, E396Window.AdmissibleP.power_band hL hb hm hh,hh,ht'⟩
  · exact hb.mono fun _ h _ hp => (h _ hp).1
  · intro H
    filter_upwards [hb,hL.eventually (eventually_gt_atTop H)] with X hX hH
    exact fun _ hp => hH.trans_le (hX _ hp).2.1
  · intro k
    filter_upwards [hb,hs (K*k)] with X hX hX'
    rw [pow_mul] at hX'
    exact fun _ hp => (Nat.pow_le_pow_left (hX _ hp).2.2.le k).trans hX'
  · refine ⟨m+1, ?_⟩
    exact ht'.eventually (ge_mem_nhds (by linarith : m < m+1))


                                                                     
                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.disjoint_target_bands (w : E396Window) (m : ℝ) (hm : 0 < m)
    (L : ℕ → ℕ) (hL : Tendsto L w.base atTop)
    (hs : ∀ k : ℕ, ∀ᶠ X in w.base, L X ^ k ≤ X) :
    ∃ (K : ℕ) (Q : ℕ → ℕ → Finset ℕ), 1 < K ∧
      (∀ j X, ∀ p ∈ Q j X, p.Prime ∧ L X^(K^j) ≤ p ∧ p < L X^(K^(j+1))) ∧
      (∀ i j : ℕ, i < j → ∀ X, Disjoint (Q i X) (Q j X)) ∧
      ∀ j, w.PrimeBand (Q j) ∧ w.AdmissibleP (Q j) ∧
        (∀ᶠ X in w.base, m ≤ e396_pmass (Q j) X) ∧
        Tendsto (e396_pmass (Q j)) w.base (𝓝 m) := by
  obtain ⟨K,P,hK,hp,ht⟩ := w.target_bands m hm
  let A (j X : ℕ) := L X^(K^j)
  let Q (j : ℕ) := P ∘ A j
  have he (j X : ℕ) (p : ℕ) (h : p ∈ Q j X) :
      p.Prime ∧ L X^(K^j) ≤ p ∧ p < L X^(K^(j+1)) := by
    rw [pow_succ, pow_mul]
    exact hp _ _ h
  refine ⟨K,Q,hK,he,?_,?_⟩
  · intro i j hij X
    refine Finset.disjoint_left.mpr ?_
    intro p hi hj
    have hu := (he i X p hi).2.2
    have hl := (he j X p hj).2.1
    have hn : 0 < L X := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,zero_pow (by positivity : K^(i+1) ≠ 0)] at hu
      omega
    exact hu.not_ge ((Nat.pow_le_pow_right hn (Nat.pow_le_pow_right (by omega : 0 < K) hij)).trans hl)
  · intro j
    refine ht (A j) ?_ ?_
    · exact tendsto_atTop_mono (fun X => Nat.le_self_pow (by positivity : K^j ≠ 0) (L X)) hL
    · intro k
      simp only [A, ← pow_mul]
      exact hs _
end

           
section
open Filter Finset Topology

                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_G (D i X : ℕ) : ℕ := e396_L D X ^ (10^i)

                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_pool (D i X : ℕ) : Finset ℕ :=
  (Ico (e396_G D i X ^ 2) ((e396_G D i X ^ 2)^2)).filter Nat.Prime

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_pool_mem {D i X p : ℕ} (hp : p ∈ e396_pool D i X) :
    p.Prime ∧ e396_G D i X ^ 2 ≤ p ∧ p < (e396_G D i X ^ 2)^2 :=
  ⟨(mem_filter.mp hp).2, mem_Ico.mp (mem_filter.mp hp).1⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_pool_lt {D i X p : ℕ} (hp : p ∈ e396_pool D i X) :
    p < e396_G D i X ^ 4 := by
  simpa only [← pow_mul] using (e396_pool_mem hp).2.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_G_pos (D i X : ℕ) : 0 < e396_G D i X := by
  unfold e396_G e396_L
  positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_L_le_G (D i X : ℕ) : e396_L D X ≤ e396_G D i X :=
  Nat.le_self_pow (by positivity : 10^i ≠ 0) _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_tendsto_G {D : ℕ} (hD : 0 < D) (i : ℕ) : Tendsto (e396_G D i) atTop atTop :=
  tendsto_atTop_mono (e396_L_le_G D i) (e396_tendsto_L hD)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_tendsto_G_sq {D : ℕ} (hD : 0 < D) (i : ℕ) :
    Tendsto (fun X => e396_G D i X ^ 2) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_self_pow (by decide : 2 ≠ 0) _)
    (e396_tendsto_G hD i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_G_pow_step {i j m : ℕ} (hij : i < j) (hm : m ≤ 10) (D X : ℕ) :
    e396_G D i X ^ m ≤ e396_G D j X := by
  unfold e396_G
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by unfold e396_L; positivity)
  exact (Nat.mul_le_mul_left _ hm).trans (by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hij)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_pool_exp {J : ℕ} (i : Fin J) : 10^i.val * 4 < 10^J := by
  calc
    _ < 10^i.val * 10 := Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)
    _ = 10^(i.val+1) := (pow_succ 10 i.val).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) i.isLt

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_G_four_le_log {J : ℕ} (i : Fin J) :
    ∀ᶠ X in atTop, e396_G (10^J) i X ^ 4 ≤ Nat.log 2 X := by
  filter_upwards [e396_L_pow_le (by positivity : 0 < 10^J)] with X hX
  unfold e396_G
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by unfold e396_L; positivity) (e396_pool_exp i).le).trans hX

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_G_le_log {J : ℕ} (i : Fin J) :
    ∀ᶠ X in atTop, e396_G (10^J) i X ≤ Nat.log 2 X := by
  filter_upwards [e396_G_four_le_log i] with X hX
  exact (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans hX

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_log_G_div_harm {J : ℕ} (i : Fin J) :
    Tendsto (fun X => Real.log ((e396_G (10^J) i X:ℝ)+1) /
      lowDigitHarm X (e396_B X)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (e396_log_pow_div_harm 1)
  · exact Eventually.of_forall fun X =>
      div_nonneg (Real.log_nonneg (le_add_of_nonneg_left (by positivity))) (lowDigitHarm_nonneg _ _)
  filter_upwards [e396_G_le_log i] with X hX
  rw [pow_one]
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by positivity) (add_le_add_left (Nat.cast_le.mpr hX) _))
    (lowDigitHarm_nonneg _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_pool_mass_bounds {D : ℕ} (hD : 0 < D) (i : ℕ) :
    ∀ᶠ X in atTop,
      1/64 ≤ e396_pmass (e396_pool D i) X ∧ e396_pmass (e396_pool D i) X ≤ 4 :=
  (e396_tendsto_G_sq hD i).eventually e396_band_square

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_pool_mass (w : E396Window) {J : ℕ} (i : Fin J) :
    ∀ᶠ X in w.base, 1/64 ≤ e396_pmass (e396_pool (10^J) i) X :=
  w.cofinal ((e396_pool_mass_bounds (by positivity : 0 < 10^J) i).mono fun _ h => h.1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_pool_le_log (w : E396Window) {J : ℕ} (i : Fin J) :
    ∀ᶠ X in w.base, ∀ p ∈ e396_pool (10^J) i X, p ≤ Nat.log 2 X := by
  filter_upwards [w.cofinal (e396_G_four_le_log i)] with X hX
  exact fun _ hp => (e396_pool_lt hp).le.trans hX

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_pool_grow (w : E396Window) {J : ℕ} (i : Fin J) (c : ℕ) :
    ∀ᶠ X in w.base, ∀ p ∈ e396_pool (10^J) i X, c * e396_L (10^J) X ≤ p := by
  filter_upwards [w.cofinal ((e396_tendsto_G (by positivity : 0 < 10^J) i).eventually_ge_atTop c)]
    with X hX
  intro p hp
  refine le_trans ?_ (e396_pool_mem hp).2.1
  rw [sq]
  exact Nat.mul_le_mul hX (e396_L_le_G _ _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_pool_band (w : E396Window) {J : ℕ} (i : Fin J) :
    w.PrimeBand (e396_pool (10^J) i) := by
  have hD : 0 < (10:ℕ)^J := by positivity
  refine ⟨Eventually.of_forall (fun _ _ hp => (e396_pool_mem hp).1), ?_, ?_, 4, ?_⟩
  · intro H
    filter_upwards [w.cofinal ((e396_tendsto_G_sq hD i).eventually_gt_atTop H)] with X hX
    exact fun _ hp => hX.trans_le (e396_pool_mem hp).2.1
  · intro k
    filter_upwards [e396_pool_le_log w i,w.cofinal (e396_log_pow_le 1 k)] with X hX hk
    rw [one_mul] at hk
    exact fun p hp => (Nat.pow_le_pow_left (hX p hp) k).trans hk
  · exact w.cofinal ((e396_pool_mass_bounds hD i).mono fun _ h => h.2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_pool_admissible (w : E396Window) {J : ℕ} (i : Fin J) :
    w.AdmissibleP (e396_pool (10^J) i) :=
  E396Window.AdmissibleP.power_band (K := 2)
    ((e396_tendsto_G_sq (by positivity : 0 < 10^J) i).mono_left w.cofinal)
    (Eventually.of_forall fun _ _ hp => e396_pool_mem hp) (by norm_num) (e396_pool_mass w i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_pool_entropy (w : E396Window) {J : ℕ} (i : Fin J) {Q : ℕ → Finset ℕ} {k : ℕ}
    (hq : ∀ᶠ X in w.base, ∀ q ∈ Q X, q.Prime)
    (hd : ∀ᶠ X in w.base, Disjoint (e396_pool (10^J) i X) (Q X))
    (hQ : ∀ᶠ X in w.base, ∀ q ∈ Q X, q ≤ (Nat.log 2 X)^k) :
    w.entropyScales (e396_pool (10^J) i) Q (e396_G (10^J) i) := by
  have hg := (e396_tendsto_G (by positivity : 0 < 10^J) i).mono_left w.cofinal
  refine E396Window.entropyScales.polylog hg (e396_pool_band w i).prime
    ⟨1/64, by norm_num, e396_pool_mass w i⟩ hq hd (e396_pool_exp i) ?_ hQ
  filter_upwards [hg.eventually_ge_atTop 2] with X hX
  intro p hp
  constructor
  · refine le_trans ?_ (e396_pool_mem hp).2.1
    rw [sq]
    exact Nat.mul_le_mul_right _ hX
  · rw [pow_mul]
    exact (e396_pool_lt hp).le

                                                                    
                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_pool_sep_nat {D i j X q : ℕ} (hij : i < j) (hq : q ∈ e396_pool D i X) :
    0 < q ∧ q ≤ e396_G D j X ∧ e396_L D X * q ≤ e396_G D j X := by
  have hu := (e396_pool_lt hq).le
  refine ⟨(e396_pool_mem hq).1.pos, hu.trans (e396_G_pow_step hij (by decide) D X), ?_⟩
  refine (Nat.mul_le_mul (e396_L_le_G D i X) hu).trans ?_
  rw [← pow_succ']
  exact e396_G_pow_step hij (by decide) D X

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_pool_separation (w : E396Window) {J : ℕ} {i j : Fin J} (hij : i < j) :
    ∀ᶠ X in w.base, ∀ q ∈ e396_pool (10^J) i X,
      0 < q ∧ q ≤ e396_G (10^J) j X ∧ e396_L (10^J) X * q ≤ e396_G (10^J) j X :=
  Eventually.of_forall fun _ _ hq => e396_pool_sep_nat (show i.val < j.val from hij) hq

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_pool_disjoint {J : ℕ} {i j : Fin J} (hij : i < j) (X : ℕ) :
    Disjoint (e396_pool (10^J) i X) (e396_pool (10^J) j X) := by
  refine Finset.disjoint_left.mpr ?_
  intro p hi hj
  have hu := (e396_pool_lt hi).trans_le
    (e396_G_pow_step (show i.val < j.val from hij) (by decide) (10^J) X)
  exact hu.not_ge ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (e396_pool_mem hj).2.1)

                                                                    
                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_pool_log_bound (D i X : ℕ) :
    (∑ q ∈ e396_pool D i X, Real.log (q : ℝ)) ≤ (e396_G D i X : ℝ)^8 := by
  have hc : Finset.card (e396_pool D i X) ≤ e396_G D i X ^ 4 := by
    refine le_trans (card_le_card ?_) (card_range _).le
    exact fun _ hq => mem_range.mpr (e396_pool_lt hq)
  calc
    _ ≤ ∑ _q ∈ e396_pool D i X, (e396_G D i X : ℝ)^4 := by
      refine sum_le_sum fun q hq => ?_
      have hq0 : (0:ℝ) < q := by exact_mod_cast (e396_pool_mem hq).1.pos
      exact ((Real.log_le_sub_one_of_pos hq0).trans (sub_le_self _ zero_le_one)).trans
        (by exact_mod_cast (e396_pool_lt hq).le)
    _ ≤ (e396_G D i X : ℝ)^4 * (e396_G D i X : ℝ)^4 := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = _ := (pow_add _ 4 4).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_pool_log_small (w : E396Window) {J : ℕ} {i j : Fin J} (hij : i < j) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X in w.base,
      (∑ q ∈ e396_pool (10^J) i X, Real.log (q : ℝ)) ≤ ε * e396_G (10^J) j X := by
  intro ε hε
  have ht : Tendsto (fun X => (e396_G (10^J) i X : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (e396_tendsto_G (by positivity) i)
  filter_upwards [w.cofinal ((ht.const_mul_atTop hε).eventually_ge_atTop 1)] with X hX
  refine (e396_pool_log_bound _ _ _).trans ?_
  calc
    _ ≤ ε * (e396_G (10^J) i X : ℝ) ^ 9 := by
      rw [pow_succ' _ 8, ← mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hX
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      exact_mod_cast e396_G_pow_step (show i.val < j.val from hij) (by decide : 9 ≤ 10) (10^J) X)
        hε.le
end

                     
section
open Filter Finset Topology

                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_geoT (J d X : ℕ) := e396_L ((10^J)*(40*2^d)) X

                                                                        
                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_A (J d X : ℕ) :=
  (Ico (e396_geoT J d X ^ 2) ((e396_geoT J d X ^ 2)^2)).filter Nat.Prime

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_Hi (J d i X : ℕ) := e396_L (10^J) X * e396_geoT J d X ^ i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_geoT_pos (J d X : ℕ) : 0 < e396_geoT J d X := by
  unfold e396_geoT e396_L
  positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_tendsto_geoT (J d : ℕ) : Tendsto (e396_geoT J d) atTop atTop :=
  e396_tendsto_L (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_geoT_pow_le (J d X : ℕ) :
    e396_geoT J d X ^ (40 * 2^d) ≤ e396_L (10^J) X := by
  unfold e396_geoT e396_L
  rw [← pow_mul, ← Nat.div_div_eq_div_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_geoT_le_L (J d X : ℕ) : e396_geoT J d X ≤ e396_L (10^J) X :=
  (Nat.le_self_pow (by positivity : 40 * 2^d ≠ 0) _).trans (e396_geoT_pow_le J d X)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_L_le_Hi (J d i X : ℕ) : e396_L (10^J) X ≤ e396_Hi J d i X :=
  Nat.le_mul_of_pos_right _ (pow_pos (e396_geoT_pos J d X) i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_Hi_pos (J d i X : ℕ) : 0 < e396_Hi J d i X :=
  (e396_geoT_pos J d X).trans_le ((e396_geoT_le_L J d X).trans (e396_L_le_Hi J d i X))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_Hi_zero (J d : ℕ) : e396_Hi J d 0 = e396_L (10^J) := by
  funext X
  simp [e396_Hi]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_Hi_succ (J d i X : ℕ) :
    e396_Hi J d (i+1) X = e396_Hi J d i X * e396_geoT J d X := by
  rw [e396_Hi,e396_Hi,pow_succ,mul_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_Hi_mono (J d i X : ℕ) : e396_Hi J d i X ≤ e396_Hi J d (i+1) X := by
  rw [e396_Hi_succ]
  exact Nat.le_mul_of_pos_right _ (e396_geoT_pos J d X)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_tendsto_Hi (J d i : ℕ) : Tendsto (e396_Hi J d i) atTop atTop :=
  tendsto_atTop_mono (e396_L_le_Hi J d i) (e396_tendsto_L (by positivity))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_A_mem {J d X p : ℕ} (hp : p ∈ e396_A J d X) :
    p.Prime ∧ e396_geoT J d X ^ 2 ≤ p ∧ p < (e396_geoT J d X ^ 2)^2 :=
  ⟨(mem_filter.mp hp).2, mem_Ico.mp (mem_filter.mp hp).1⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_A_pow_le_L {J d X p : ℕ} (hp : p ∈ e396_A J d X) :
    p ^ (10*2^d) ≤ e396_L (10^J) X := by
  refine (Nat.pow_le_pow_left (e396_A_mem hp).2.2.le _).trans (le_trans ?_ (e396_geoT_pow_le J d X))
  rw [← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right (e396_geoT_pos _ _ _) (le_of_eq (by ring))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_A_le_L {J d X p : ℕ} (hp : p ∈ e396_A J d X) :
    p ≤ e396_L (10^J) X :=
  (Nat.le_self_pow (by positivity : 10 * 2^d ≠ 0) _).trans (e396_A_pow_le_L hp)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_A_pow_le_Hi {J d X p : ℕ} (i : ℕ) (hp : p ∈ e396_A J d X) :
    p ^ (10*2^d) ≤ e396_Hi J d i X :=
  (e396_A_pow_le_L hp).trans (e396_L_le_Hi J d i X)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_Hi_step {J d X p : ℕ} (i : ℕ) (hp : p ∈ e396_A J d X) :
    e396_Hi J d (i+1) X ≤ p * e396_Hi J d i X := by
  rw [e396_Hi_succ, mul_comm]
  exact Nat.mul_le_mul_right _ ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (e396_A_mem hp).2.1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_Hi_le_mul {J d X p : ℕ} (i : ℕ) (hp : p ∈ e396_A J d X) :
    e396_Hi J d i X ≤ p * e396_Hi J d i X :=
  (e396_Hi_mono J d i X).trans (e396_Hi_step i hp)

                                                                       
                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_A_disjoint_pool {J : ℕ} (d : ℕ) (j : Fin J) (X : ℕ) :
    Disjoint (e396_A J d X) (e396_pool (10^J) j X) := by
  refine Finset.disjoint_left.mpr ?_
  intro p ha hp
  have hlt : p < e396_geoT J d X ^ (40 * 2^d) := by
    refine (e396_A_mem ha).2.2.trans_le ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (e396_geoT_pos _ _ _)
      (le_trans (by decide : 2 * 2 ≤ 40) (Nat.le_mul_of_pos_right _ (by positivity)))
  have hlo := (e396_L_le_G (10^J) j X).trans
    ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (e396_pool_mem hp).2.1)
  exact hlt.not_ge ((e396_geoT_pow_le J d X).trans hlo)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_A_le_log (w : E396Window) (J d : ℕ) :
    ∀ᶠ X in w.base, ∀ p ∈ e396_A J d X, p ≤ Nat.log 2 X := by
  filter_upwards [w.cofinal (e396_L_le_log (by positivity : 0 < 10^J))] with X hX
  exact fun _ hp => (e396_A_le_L hp).trans hX

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_A_size (w : E396Window) :
    Tendsto (fun X => Real.log ((Nat.log 2 X:ℝ)+1) /
      lowDigitHarm X (e396_B X)) w.base (𝓝 0) := by
  simpa only [pow_one] using (e396_log_pow_div_harm 1).mono_left w.cofinal

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_tendsto_geoT_sq (J d : ℕ) :
    Tendsto (fun X => e396_geoT J d X ^ 2) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_self_pow (by decide : 2 ≠ 0) _) (e396_tendsto_geoT J d)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_A_mass_bounds (J d : ℕ) :
    ∀ᶠ X in atTop, 1/64 ≤ e396_pmass (e396_A J d) X ∧ e396_pmass (e396_A J d) X ≤ 4 :=
  (e396_tendsto_geoT_sq J d).eventually e396_band_square

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_A_mass (w : E396Window) (J d : ℕ) :
    ∀ᶠ X in w.base, 1/64 ≤ e396_pmass (e396_A J d) X :=
  w.cofinal ((e396_A_mass_bounds J d).mono fun _ h => h.1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_A_band (w : E396Window) (J d : ℕ) : w.PrimeBand (e396_A J d) := by
  refine ⟨Eventually.of_forall (fun _ _ hp => (e396_A_mem hp).1), ?_, ?_, 4, ?_⟩
  · intro H
    filter_upwards [w.cofinal ((e396_tendsto_geoT_sq J d).eventually_gt_atTop H)] with X hX
    exact fun _ hp => hX.trans_le (e396_A_mem hp).2.1
  · intro k
    filter_upwards [e396_A_le_log w J d,w.cofinal (e396_log_pow_le 1 k)] with X hX hk
    rw [one_mul] at hk
    exact fun p hp => (Nat.pow_le_pow_left (hX p hp) k).trans hk
  · exact w.cofinal ((e396_A_mass_bounds J d).mono fun _ h => h.2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_A_admissible (w : E396Window) (J d : ℕ) : w.AdmissibleP (e396_A J d) :=
  E396Window.AdmissibleP.power_band (K := 2)
    ((e396_tendsto_geoT_sq J d).mono_left w.cofinal)
    (Eventually.of_forall fun _ _ hp => e396_A_mem hp) (by norm_num) (e396_A_mass w J d)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_A_array_lower {w : E396Window} {B : ℕ → ℕ} (hw : w.harmonic B)
    (h : lowDigitLong id B) (J d : ℕ) : 1/64 ≤ w.E ((e396_A_band w J d).array hw h) :=
  ge_of_tendsto ((e396_A_band w J d).mass_tendsto hw h) (e396_A_mass w J d)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_A_array_pos {w : E396Window} {B : ℕ → ℕ} (hw : w.harmonic B)
    (h : lowDigitLong id B) (J d : ℕ) : 0 < w.E ((e396_A_band w J d).array hw h) :=
  lt_of_lt_of_le (by norm_num) (e396_A_array_lower hw h J d)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_Hi_le_log_pow (J d i : ℕ) :
    ∀ᶠ X in atTop, e396_Hi J d i X ≤ (Nat.log 2 X)^(1+i) := by
  filter_upwards [e396_L_le_log (by positivity : 0 < 10^J)] with X hX
  rw [pow_add, pow_one]
  exact Nat.mul_le_mul hX (Nat.pow_le_pow_left ((e396_geoT_le_L J d X).trans hX) i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_Hi_small (J d i c : ℕ) : ∀ᶠ X in atTop, c * e396_Hi J d i X ≤ X := by
  filter_upwards [e396_Hi_le_log_pow J d i, e396_log_pow_le c (1+i)] with X hX h
  exact (Nat.mul_le_mul_left c hX).trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_Hi_pow_small (J d i k : ℕ) : ∀ᶠ X in atTop, e396_Hi J d i X ^ k ≤ X := by
  filter_upwards [e396_Hi_le_log_pow J d i, e396_log_pow_le 1 ((1+i)*k)] with X hX h
  rw [one_mul, pow_mul] at h
  exact (Nat.pow_le_pow_left hX _).trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_Hi_four_le (J d i : ℕ) : ∀ᶠ X in atTop, e396_Hi J d i X ^ 4 ≤ X :=
  e396_Hi_pow_small J d i 4

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_log_Hi_div_harm (J d i : ℕ) :
    Tendsto (fun X => Real.log ((e396_Hi J d i X:ℝ)+1) /
      lowDigitHarm X (e396_B X)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (e396_log_pow_div_harm (1+i))
  · exact Eventually.of_forall fun X =>
      div_nonneg (Real.log_nonneg (le_add_of_nonneg_left (by positivity))) (lowDigitHarm_nonneg _ _)
  filter_upwards [e396_Hi_le_log_pow J d i] with X hX
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by positivity) (add_le_add_left (Nat.cast_le.mpr hX) _))
    (lowDigitHarm_nonneg _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_geo_round {T H p c : ℕ} (ht : 0 < T) (hp : T^2 ≤ p) (hH : T ≤ H)
    (hc : 2*c ≤ T) : c * (((H*T-1)/p)+1) ≤ H := by
  let k := (H*T-1)/p
  have hk : T*k ≤ H := by
    apply le_of_mul_le_mul_right _ ht
    rw [mul_right_comm, ← sq, mul_comm _ k]
    exact (Nat.mul_le_mul_left k hp).trans
      ((Nat.div_mul_le_self (H*T-1) p).trans (Nat.sub_le _ _))
  have hk' := (Nat.mul_le_mul_right k hc).trans hk
  rw [Nat.mul_assoc] at hk'
  change c * (k+1) ≤ H
  rw [Nat.mul_add, Nat.mul_one]
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_Hi_step_small (w : E396Window) (J d i c : ℕ) :
    ∀ᶠ X in w.base, ∀ p ∈ e396_A J d X,
      c * (((e396_Hi J d (i+1) X - 1)/p) + 1) ≤ e396_Hi J d i X := by
  filter_upwards [w.cofinal ((e396_tendsto_geoT J d).eventually_ge_atTop (2*c))] with X hX
  intro p hp
  rw [e396_Hi_succ]
  exact e396_geo_round (e396_geoT_pos _ _ _) (e396_A_mem hp).2.1
    ((e396_geoT_le_L J d X).trans (e396_L_le_Hi J d i X)) hX

                                                                      
                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_Hi_large (J d k : ℕ) :
    ∀ᶠ X in atTop, e396_L (10^J) X * (Nat.log 2 X)^k ≤
      e396_Hi J d ((10^J*(40*2^d)+1)*k) X := by
  filter_upwards [e396_log_le_L_pow (by positivity : 0 < 10^J*(40*2^d))] with X hX
  rw [e396_Hi, pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX k)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_Hi_cofinal (J d k : ℕ) :
    ∃ i : ℕ, ∀ᶠ X in atTop, (Nat.log 2 X)^k ≤ e396_Hi J d i X := by
  refine ⟨(10^J*(40*2^d)+1)*k, ?_⟩
  filter_upwards [e396_Hi_large J d k] with X hX
  exact (Nat.le_mul_of_pos_left _ (by unfold e396_L; positivity)).trans hX

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_Hi_div_log_tendsto (J d k : ℕ) :
    ∃ i : ℕ, Tendsto (fun X => (e396_Hi J d i X : ℝ) / (Nat.log 2 X : ℝ)^k) atTop atTop := by
  have ht : Tendsto (fun X => (e396_L (10^J) X:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (e396_tendsto_L (by positivity))
  refine ⟨(10^J*(40*2^d)+1)*k, tendsto_atTop_mono' atTop ?_ ht⟩
  filter_upwards [e396_Hi_large J d k, e396_tendsto_log.eventually_gt_atTop 0] with X hX hpos
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast hX
end

            
section
open Filter Topology Finset

noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_reserved (J : ℕ) (i : Fin J) := e396_pool (10^J) i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_height (J : ℕ) := e396_L (10^J)

variable {w : E396Window} {J d s u : ℕ} {S : w.A} {μ : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.harmonic.fits (hw : w.harmonic e396_B) (u s J : ℕ) (μ : ℝ) : Prop :=
  ∀ T : Fin J → w.A, (∀ i, T i ∈ w.tests s (fun a => a = e396_height J)) →
    (∀ i, 0 ≤ T i ∧ T i ≤ 1) → ∀ ε : ℝ, 0 < ε →
    ∃ ν, hw.weight e396_B_long (e396_reserved J) ν ∧
      ∀ i, |w.E (ν * (w.Y u * T i)) - μ * w.E (T i)| ≤ ε

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_height_top (J : ℕ) : Tendsto (e396_height J) atTop atTop :=
  e396_tendsto_L (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_height_le (J : ℕ) : ∀ᶠ X in atTop, e396_height J X ≤ X := by
  simpa only [one_mul,pow_one,e396_height] using e396_L_pow_le_X (by positivity : 0 < 10^J) 1 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_log_size :
    Tendsto (fun X => Real.log (((Nat.log 2 X):ℝ)+1) / lowDigitHarm X (e396_B X))
      atTop (𝓝 0) := by
  simpa only [pow_one] using e396_log_pow_div_harm 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.bottom_compress (hw : w.harmonic e396_B) (J : ℕ)
    (hz : S ∈ w.tests d (w.bottom e396_H)) :
    w.approx (w.books (e396_height J)) S := by
  refine E396Window.tests_compress ?_ hz
  rintro T ⟨ht,_,c,hc⟩
  have he : ∀ᶠ X in w.base, T X ≤ e396_height J X := by
    filter_upwards [hc,w.cofinal (e396_H_pow_le_L (by positivity : 0 < 10^J) c 1)]
      with X hX hX'
    rw [pow_one] at hX'
    exact hX.trans hX'
  exact ⟨ht,hw.shortStable e396_B_long _
    ((he.and (w.cofinal (e396_height_le J))).mono fun _ hh => hh.1.trans hh.2),he⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.test_read (hw : w.harmonic e396_B) (j : Fin J)
    (Q : ℕ → Finset ℕ) {z : w.A}
    (hz : z ∈ w.tests s (fun a => a = e396_height J)) :
    w.readable (e396_G (10^J) j) (e396_letters Q) z := by
  refine E396Window.tests_readable ?_ hz
  rintro _ rfl
  exact ⟨(e396_height_top J).mono_left w.cofinal,
    hw.shortStable e396_B_long _ (w.cofinal (e396_height_le J)),
    Eventually.of_forall (e396_L_le_G _ _)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.weight.pool_read {hw : w.harmonic e396_B} {ν : w.A}
    (hν : hw.weight e396_B_long (e396_reserved J) ν) (j : Fin J) :
    ∃ Q : ℕ → Finset ℕ, w.entropyScales (e396_reserved J j) Q (e396_G (10^J) j) ∧
      w.readable (e396_G (10^J) j) (e396_letters Q) ν :=
  hν.readable j (fun _ _ hq hd hu => e396_pool_entropy w j hq hd hu)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.bands (hw : w.harmonic e396_B)
    [Nontrivial (Fin d)] [Nontrivial (Fin s)] [NeZero s]
    (hs : 2^d+1 ≤ s) (hS : 0 ≤ S ∧ S ≤ 1) (hz : S ∈ w.tests d (w.bottom e396_H))
    (hfit : hw.fits u s J μ) :
    Nonempty (Erdos389EntropyBands w.E (w.Y u) S μ (1/64) J) := by
  let L := e396_height J
  let P := e396_reserved J
  let G (j : Fin J) := e396_G (10^J) j
  let Z := w.tests s (fun a => a = L)
  let hp (i : Fin J) : w.PrimeBand (P i) := e396_pool_band w i
  have ht : Tendsto L w.base atTop := (e396_height_top J).mono_left w.cofinal
  have ht₀ := ht.eventually (eventually_gt_atTop 0)
  let ω (i : Fin J) := (hp i).array hw e396_B_long
  let V (i : Fin J) := (hp i).sample hw e396_B_long S hS
  have hmass (i : Fin J) : 1/64 ≤ w.E (ω i) :=
    ge_of_tendsto ((hp i).mass_tendsto hw e396_B_long) (e396_pool_mass w i)
  have hpos (i : Fin J) : 0 < w.E (ω i) := lt_of_lt_of_le (by norm_num) (hmass i)
  choose T hT hproj using fun i : Fin J =>
    (hp i).sample_project hw e396_B_long (hpos i) S hS s L ht
  have hsize := e396_log_size.mono_left w.cofinal
  have hpr (i : Fin J) : w.APscales (P i) (fun a => a = L) :=
    E396Window.APscales.band L rfl ht₀ (e396_pool_grow w i)
  refine ⟨{
    Z := Z
    admissible := hw.weight e396_B_long P
    Compress := fun i => w.reader (P i) (G i)
    L := fun i => w.E (ω i)
    ω := ω
    V := V
    B := T
    mass := hmass
    majorant := fun i => (hp i).sample_bounds hw e396_B_long S hS
    mean := fun i => (hp i).E_sample hw e396_B_long S hS (hpos i) hsize (e396_pool_le_log w i)
    structured := fun i => (hT i).1
    bounded := fun i => (hT i).2
    projection := hproj
    first := fun _ hν i => (hν.moments i (hp i)).1
    second := fun _ hν i => (hν.moments i (hp i)).2.le
    transport := fun i => (hp i).E_Y_sample hw e396_B_long S hS (hpos i) hsize
      (e396_pool_le_log w i) u
    nonnegative := fun _ hν => hν.1
    marginal := fun _ hν => hν.marginal s L ht
    compress₁ := ?_
    compress₂ := ?_
    sample := fun i _ hx ho => (hp i).reader_orth hw e396_B_long (e396_pool_admissible w i)
      (hpr i) hsize (e396_pool_le_log w i) hs (fun _ hl => hl.1) hS hz hx ho
    starter := hfit
  }⟩
  · intro ν hν i z hz'
    obtain ⟨Q,hQ,hνQ⟩ := hν.pool_read i
    exact ⟨Q,hQ,(hνQ.sub (E396Window.readable.one _ _ _)).mul (hw.test_read i Q hz')⟩
  · intro ν hν i j hij
    obtain ⟨Q,hQ,hνQ⟩ := hν.pool_read j
    refine ⟨Q,hQ,hνQ.mul (E396Window.readable.sub ?_ (hw.test_read j Q (hT i).1))⟩
    exact (hp i).sample_readable hw e396_B_long hS (hw.bottom_compress J hz)
      (e396_pool_separation w hij) (e396_pool_log_small w hij) (hpos i)
      ((e396_log_G_div_harm j).mono_left w.cofinal)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.harmonic.cubes (hw : w.harmonic e396_B) (u s J : ℕ) (μ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ν, hw.weight e396_B_long (e396_reserved J) ν ∧
    ∀ᶠ X in w.base, w.avg X (fun n =>
      e396_interval_cube (Fin s) (Ico (0:ℤ) (e396_height J X))
        (fun _ z => ν.val X (n+z) * (w.Y u).val X (n+z) - μ)) ≤ δ

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.fits_of_cubes (hw : w.harmonic e396_B)
    [Nontrivial (Fin s)] [NeZero s] (hc : hw.cubes u s J μ) : hw.fits u s J μ := by
  have ht := (e396_height_top J).mono_left w.cofinal
  exact hw.starter e396_B_long s (e396_height J)
    (ht.eventually (eventually_gt_atTop 0)) (w.cofinal (e396_height_le J))
    (w.Y u) (w.Y_unit u) μ (hw.weight e396_B_long (e396_reserved J))
    (fun _ hν => hν.1) (fun _ hν => hν.marginal _ _ ht) hc

                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_finite_input : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ u₀ : ℕ, ∃ u ≥ u₀, ∀ (w : E396Window) (hw : w.harmonic e396_B),
    ∃ μ : ℝ, 0 < μ ∧ ∀ N : ℕ, ∃ J > N, hw.fits u (2^d+2) J μ

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carryInput_of_finite (hf : e396_finite_input) : carryInput := by
  refine carryInput_of_entropy e396_B_long e396_B_short e396_tendsto_H ?_
  intro d hd u₀
  obtain ⟨u,hu,hw'⟩ := hf d hd u₀
  refine ⟨u,hu,?_⟩
  intro w hw
  obtain ⟨μ,hμ,hfit⟩ := hw' w hw
  refine ⟨μ,1/64,hμ,by norm_num,?_⟩
  intro S hz hS N
  obtain ⟨J,hJ,hfitJ⟩ := hfit N
  have hft : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  exact ⟨J,hJ,hw.bands (Nat.le_succ (2^d+1)) hS hz hfitJ⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_cube_input : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ u₀ : ℕ, ∃ u ≥ u₀, ∀ (w : E396Window) (hw : w.harmonic e396_B),
    ∃ μ : ℝ, 0 < μ ∧ ∀ N : ℕ, ∃ J > N, hw.cubes u (2^d+2) J μ

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carryInput_of_cubes (hc : e396_cube_input) : carryInput := by
  apply carryInput_of_finite
  intro d hd u₀
  obtain ⟨u,hu,hw'⟩ := hc d hd u₀
  refine ⟨u,hu,?_⟩
  intro w hw
  obtain ⟨μ,hμ,hcube⟩ := hw' w hw
  refine ⟨μ,hμ,fun N => ?_⟩
  obtain ⟨J,hJ,hcJ⟩ := hcube N
  exact ⟨J,hJ,hw.fits_of_cubes hcJ⟩


end
end

                   
section
open Filter Topology Finset

variable {w : E396Window} {B H M : ℕ → ℕ} {P : ℕ → Finset ℕ}
    {d u : ℕ} {x y G : w.A} {μ : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.zero_fejer [NeZero d] [Nontrivial (Fin d)]
    (hH : Tendsto H w.base atTop)
    (hs : w.shortStable (fun i => d * H i))
    (x : w.A) (hx : ∀ i n, |x.val i n| ≤ 1) (h : w.fejerEnergy d H x hx ≤ 0) :
    ∀ z ∈ w.tests d (fun L => L=H), w.E (x*z) = 0 := by
  let δ (m : ℕ) := 1/((m:ℝ)+1)
  have ht := E396Window.fejerEnergy_limit x hx (hH.eventually_gt_atTop 0) hs
  have hc (m : ℕ) : ∀ᶠ i in w.base, w.avg i (e396_fejer (Fin d) (H i)
      (fun _ => x.val i)) ≤ δ m :=
    ht.eventually (ge_mem_nhds (h.trans_lt (by unfold δ; positivity)))
  apply w.orth d _ x
  intro κ _ z hz
  have hz' : (∏ j, z j) ∈ w.duals d (fun L => L=H) :=
    Subalgebra.prod_mem _ (fun j _ => Algebra.subset_adjoin (hz j))
  exact tendsto_nhds_unique tendsto_const_nhds (E396Window.fejer_duals_tendsto
    hH hs (fun _ => x) (fun _ => hx) δ tendsto_one_div_add_atTop_nhds_zero_nat hc _ hz')

                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.diagonal_fejer (w : E396Window) (d : ℕ)
    (x : w.A) (hx : ∀ i n, |x.val i n| ≤ 1) (T : ℕ → ℕ → ℕ)
    (hsmall : ∀ i, ∀ᶠ X in w.base, T i X ^ 4 ≤ X)
    (hlarge : ∀ k : ℕ, ∃ i : ℕ, ∀ᶠ X in w.base, (Nat.log 2 X)^k ≤ T i X)
    (hmono : ∀ i, w.fejerEnergy d (T i) x hx ≤ w.fejerEnergy d (T (i+1)) x hx)
    (horth : ∀ H, w.superScale H → ∀ z ∈ w.tests d (fun L => L=H), w.E (x*z)=0) :
    w.fejerEnergy d (T 0) x hx ≤ 0 := by
  by_contra! h
  let c := w.fejerEnergy d (T 0) x hx / 2
  have hc : 0 < c := half_pos h
  have hinc (i : ℕ) : c < w.fejerEnergy d (T i) x hx :=
    (half_lt_self h).trans_le ((monotone_nat_of_le_succ hmono) (Nat.zero_le i))
  choose j hj using hlarge
  let R (k X : ℕ) := (Nat.log 2 X)^k ≤ T (j k) X ∧ T (j k) X ^ 4 ≤ X ∧
    c < w.avg X ((x * w.fejerDual d (T (j k)) x hx).val X)
  have hr (k : ℕ) : ∀ᶠ X in w.base, R k X :=
    (hj k).and ((hsmall _).and ((w.limit _).eventually (lt_mem_nhds (hinc (j k)))))
  obtain ⟨k,hk,hkR⟩ := w.diagonal R hr
  let L (X : ℕ) := T (j (k X)) X
  have hL : w.superScale L := by
    refine ⟨fun m => ?_,hkR.mono fun _ hX => hX.2.1⟩
    filter_upwards [hk.eventually_ge_atTop m, hkR,w.cofinal (e396_tendsto_log.eventually_gt_atTop 0)]
      with X hm hX hn
    exact (Nat.pow_le_pow_right hn hm).trans hX.1
  have hb : c ≤ w.E (x * w.fejerDual d L x hx) :=
    ge_of_tendsto (w.limit _) (hkR.mono fun _ hX => hX.2.2.le)
  rw [horth L hL _ (E396Window.fejerDual_mem x hx rfl (hL.tendsto.eventually_gt_atTop 0))] at hb
  exact hc.not_ge hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.superFlat (w : E396Window) (u d : ℕ) (μ : ℝ) :=
  ∀ H, w.superScale H → ∀ z ∈ w.tests d (fun L => L=H), w.E ((w.Y u - μ • (1:w.A))*z) = 0


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superFlat.transfer [Nontrivial (Fin d)]
    (hc : w.superFlat u d μ) (hw : w.harmonic B) (h : lowDigitLong id B)
    (hp : w.PrimeBand P) (hP : 0 < w.E (hp.array hw h))
    (hsize : Tendsto (fun X => Real.log ((Nat.log 2 X:ℝ)+1) /
      lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ Nat.log 2 X)
    (hH : Tendsto H w.base atTop) {k : ℕ}
    (hk : ∀ᶠ X in w.base, H X ≤ (Nat.log 2 X)^k)
    (hl : ∀ z ∈ w.tests d (fun L => L=H), Tendsto
        (fun n => w.E (w.Y u * w.nuAvg (hp.nu hw h) n * z)) w.base (𝓝 (w.E (G*z)))) :
    ∀ T, w.superScale T → ∀ z ∈ w.tests d (fun L => L=T),
      w.E ((G-μ • (1:w.A))*z)=0 := by
  intro T hT z hz
  have ht := hw.tests_nest h d T H hH
    ((hk.and (hT.1 k)).mono fun _ he => he.1.trans he.2)
    (by filter_upwards [hT.2] with X he
        exact (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans he)
  have he (m : ℕ) := hp.nu_Y_super hw h hsize hP hM d u μ hc m T hT z hz
  have he' (n : ℕ) : w.E (w.Y u * w.nuAvg (hp.nu hw h) n * z) = μ * w.E z := by
    rw [w.nuAvg_pair]
    simp only [he,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    rw [inv_mul_cancel_left₀ (by positivity)]
  have he'' := tendsto_nhds_unique (hl z (ht hz))
    (tendsto_const_nhds.congr (fun n => (he' n).symm))
  rw [sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,smul_eq_mul,he'',sub_self]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.fejer_constant [NeZero d] [Nontrivial (Fin d)]
    (hw : w.harmonic B) (h : lowDigitLong id B)
    (T : ℕ → ℕ → ℕ)
    (hstep : ∀ i, w.blockStep B d (T (i+1)) (T i) M P)
    (hsmall : ∀ i, ∀ᶠ X in w.base, T i X ^ 4 ≤ X)
    (hlarge : ∀ k : ℕ, ∃ i : ℕ, ∀ᶠ X in w.base, (Nat.log 2 X)^k ≤ T i X)
    (hμ : 0 ≤ μ ∧ μ ≤ 1) (hb : 0 ≤ G ∧ G ≤ 1)
    (hg : ∀ i, G ∈ w.tests d (fun L => L=T i))
    (hs : w.E (G * (hstep 0).band.sample hw h G hb) = w.E (G^2))
    (hu : ∀ H, w.superScale H → ∀ z ∈ w.tests d (fun L => L=H),
      w.E ((G-μ • (1:w.A))*z)=0) :
    ∀ z ∈ w.tests d (fun L => L=T 0), w.E (G*z)=μ*w.E z := by
  have h0 := (hstep 0).growth
  have he := w.diagonal_fejer d (G - μ • (1:w.A)) (E396Window.fejerCenter_bound hb hμ)
    T hsmall hlarge (fun i => (hstep i).grid_mono (hg _) hb hs hμ) hu
  have hst := hw.shortStable h _ (e389_short_length d h0 (hsmall 0))
  intro z hz
  have he' := E396Window.zero_fejer h0 hst _ _ he z hz
  rw [sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,smul_eq_mul] at he'
  exact sub_eq_zero.mp he'
end
