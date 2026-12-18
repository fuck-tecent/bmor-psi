import Conjectures.Erdos.P82.Part012

section SourcePostEnvelope
namespace Bounty.Regular82.Post
open Real Filter Scale Parity Selection
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Envelope (A L ξ ρ : ℝ) : Prop where
  pos : 0 < L
  num : numeric A L
  count : ∀ k : ℝ, |k - A * L| ≤ tol A L → k ≤ 2 * A * L
  width : 1 + tol A L ≤ 3 * tol A L
  tilt : ∀ h : ℝ, |h - (senders L : ℝ)/2| ≤ 3 * tol A L →
    |2 * (h / (senders L : ℝ)) - 1| ≤ ρ
  mass : exp (-√L) ≤ Condition.prior L
  norm : (Condition.wordCost ξ L)^2 ≤ exp (-(2 * (ξ/8) * L))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem envelope {A ρ : ℝ} (hA : 1 ≤ A) (hρ : 0 < ρ) (ξ : ℝ) :
    ∀ᶠ L : ℝ in atTop, Envelope A L ξ ρ := by
  have ha := zero_lt_one.trans_le hA
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_numeric hA,
    tendsto_log_atTop.eventually (eventually_gt_atTop 0),
    Scale.log_power_large 80 (by decide) 4,
    ((raw_tendsto 80).comp (tendsto_id.const_mul_atTop ha)).eventually (eventually_ge_atTop 1),
    CBS.tilt_window hA hρ,(raw_tendsto 2198).eventually (eventually_ge_atTop 1)]
      with L hL hu hl he hw ht hm
  refine ⟨hL,hu,fun k hk => (Scale.window hA hL hl he hk).2,?_,ht,?_,?_⟩
  · have hh : 1 ≤ tol A L := hw
    linarith
  · rw [Condition.prior, exp_le_exp, neg_le_neg_iff]
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt hL.le, ← pow_mul]
    exact (one_le_div (by positivity : 0 < log L ^ 2198)).mp hm
  · unfold Condition.wordCost
    rw [pow_two, ← exp_add, exp_le_exp]
    exact le_of_eq (by ring)
variable {V F I : Type} [Fintype V] [Fintype I] [Fintype F] [AddCommGroup F]
    {A L ξ ρ D : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem characters (F : Type) [Fintype F] [AddCommGroup F] :
    Fintype.card (AddChar F ℂ) = Fintype.card F := by
  simpa only [Nat.card_eq_fintype_card] using Ent.binary_card F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_order (h : log (Nat.card F) ≤ 2 * (D * L) * log 2) :
    (Fintype.card (AddChar F ℂ) : ℝ) ≤ exp ((2*D*log 2)*L) := by
  rw [characters]
  rw [Nat.card_eq_fintype_card] at h
  exact (log_le_iff_le_exp (by positivity)).mp (by linarith)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prior_scale {W : Type} {P : Finset V} {word : V → W} {p : V → F} {s : F}
    {w : I → W} {μ : Law (I → V)}
    (hp : Condition.Precount P word p w s μ (Condition.prior L / Fintype.card F)) :
    Condition.prior L ≤ (Fintype.card (AddChar F ℂ) : ℝ) *
      Fourier.mass (Spectrum.joint (Spectrum.fiberWeights P word w)) (Transform.total p) s := by
  obtain ⟨_,hr,_⟩ := Spectrum.fiber_prior hp
  rw [characters, mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < (Fintype.card F : ℝ))).mp hr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem chi_zero (z : AddChar F ℂ) : Ent.χ z 0 = 1 := by
  simp [Ent.χ, AddChar.map_zero_eq_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem zero_chi (v : F) : Ent.χ 0 v = 1 := by
  simp [Ent.χ, AddChar.zero_apply]
end
end Bounty.Regular82.Post
end SourcePostEnvelope
section SourceEntSupport
namespace Bounty.Regular82.Ent
noncomputable section
open Finset Real Selection
open scoped Classical
variable {Ω V I J F : Type} [Fintype Ω] [Fintype V] [Fintype I] [AddCommGroup F]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_support (μ : Law Ω) {f g : Ω → ℝ} (h : ∀ x, 0 < μ.wt x → f x = g x) :
    μ.mean f = μ.mean g := by
  apply sum_congr rfl
  intro x _
  rcases (μ.nonneg x).eq_or_lt with hx|hx
  · rw [← hx,zero_mul,zero_mul]
  · rw [h x hx]
omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem signs_support {μ : Law Ω} {B B' : Ω → I → J → ℝ} {δ σ : ℝ}
    (hs : Moment.Signs μ B δ) (hle : δ ≤ σ)
    (he : ∀ x, 0 < μ.wt x → ∀ i j, Moment.signOf (B' x i j) = Moment.signOf (B x i j)) :
    Moment.Signs μ B' σ := by
  constructor
  · intro i j
    rw [mean_support μ (g := fun x => Moment.signOf (B x i j)) (fun x hx => he x hx i j)]
    exact (hs.single i j).trans hle
  · intro i j l hjl
    rw [mean_support μ (g := fun x => Moment.signOf (B x i j) * Moment.signOf (B x i l))
      (fun x hx => congrArg₂ (· * ·) (he x hx i j) (he x hx i l))]
    exact (hs.pair i j l hjl).trans hle
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def modelBit (o : J → Bool) (x : J → V) (p : V → F) (b : Bool → V → ℝ)
    (v : J → AddChar F ℂ) (y : I → V) (i : I) (j : J) :=
  (1 - b (o j) (x j) * χ (v j) (p (y i))) / 2
omit [Fintype I] [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem model_sign (o : J → Bool) (x : J → V) (p : V → F) (b : Bool → V → ℝ)
    (v : J → AddChar F ℂ) (y : I → V) (i : I) (j : J) :
    Moment.signOf (modelBit o x p b v y i j) =
      -(-b (o j) (x j) * χ (v j) (p (y i))) := by
  unfold Moment.signOf modelBit
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bit_signs {W : Type} {Q : Bool → Finset V} {P : Finset V}
    {A : Bool → V → V → ZMod 2} {word : V → W} {w : I → W}
    {p : V → F} {b : Bool → V → ℝ} {k : Bool → V → F → ℝ} {s : F}
    {o : J → Bool} {x : J → V} {v : J → AddChar F ℂ}
    {μ : Law (I → V)} {r δ σ : ℝ}
    (hpre : Condition.Precount P word p w s μ r) (hs : Trace.Signs Q P A p b k)
    (hx : ∀ j, x j ∈ Q (o j)) (hv : ∀ j t, χ (v j) t = k (o j) (x j) t)
    (h : Moment.Signs μ (modelBit o x p b v) δ) (hle : δ ≤ σ) :
    Moment.Signs μ (Post.bit A o x) σ := by
  refine signs_support h hle ?_
  intro y hy i j
  rw [model_sign,hv,neg_mul,neg_neg,← hs.repr _ _ (hx j) _ ((hpre.support y hy).1 i).1]
  unfold Moment.signOf Post.bit Pool.sign
  split <;> norm_num
end
end Bounty.Regular82.Ent
end SourceEntSupport
section SourceEntFiber
namespace Bounty.Regular82.Ent
noncomputable section
open Finset Real Selection Spectrum
open scoped Classical
variable {V S I J F : Type} [Fintype V] [Fintype I] [AddCommGroup F] [Fintype F]
  {q : ℕ} {G : SimpleGraph V} {R : Set V} {bank : Bank.Design q S}
  {Q : Bool → Finset V} {P W T : Finset V} {A : Bool → V → V → ZMod 2}
  {Apm : V → V → ZMod 2} {a : Bank.Vertex S → V} {word : V → Bank.Word q}
  {ordEdit : Bool → V → Prop} {sendEdit : V → Prop}
  {p : V → F} {b : Bool → V → ℝ} {k : Bool → V → F → ℝ}
  {center size rank l K ε δ η γ : ℝ}
  {w : I → Bank.Word q} {s : F} {μ : Law (I → V)} {d z H α C : ℝ}
omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fiber_bound
    (hp : Trace.Prepared G R bank Q P W T A Apm a word ordEdit sendEdit p b k
      center size rank l K ε δ η γ) (hK : 0 < K) (w : I → Bank.Word q) (i : I) :
    Prob (fiberWeights P word w i) ∧ ∀ y, fiberWeights P word w i y ≤ K*Trace.uniform T y := by
  obtain ⟨hn, hx⟩ := hp.fibers (w i)
  rw [fiber_eq]
  exact ⟨Trace.uniform_prob _ hn, uniform_restrict (hp.posP.mono hp.sub) hn
    (Subset.trans (filter_subset _ _) hp.sub) hK.le hx⟩
omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fiber_moment (hg : GGMT 2 C) (hC : 1 ≤ C)
    (hp : Trace.Prepared G R bank Q P W T A Apm a word ordEdit sendEdit p b k
      center size rank l K ε δ η γ) (hl : 0 < l) (hl' : l ≤ 1) (hK : 0 < K)
    (w : I → Bank.Word q) (j : ℕ) (i : I) :
    ∑ z, |rowMoment p (fiberWeights P word w) i z| ^ (2^(j+1)) ≤
      momentCost C l (log (Nat.card F)) K j :=
  moment_labels (s := χ) hg hC hp.binary (Trace.uniform_prob T (hp.posP.mono hp.sub))
    (fiber_bound hp hK w i).1 p hp.cap hl hl' hK (fiber_bound hp hK w i).2
    (binary_bichar hp.binary) (binary_separates hp.binary) (binary_card F) j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fiber_signs [DecidableEq J] (hg : GGMT 2 C) (hC : 1 ≤ C)
    (hp : Trace.Prepared G R bank Q P W T A Apm a word ordEdit sendEdit p b k
      center size rank l K ε δ η γ)
    (hs : Condition.Selected G Q P A sendEdit word p k w s μ d (z/Fintype.card F) H α)
    (hl : 0 < l) (hl' : l ≤ 1) (hK : 0 < K)
    {o : J → Bool} {x : J → V} (hx : ∀ j, x j ∈ Q (o j))
    {τ σ : ℝ} (hτ : 0 ≤ τ) (j : ℕ) (ht : 2^(j+1)+2 ≤ Fintype.card I)
    (hcost : ∀ M : ℝ, z ≤ M → τ * momentCost C l (log (Nat.card F)) K j / M ≤ σ)
    (v : J → AddChar F ℂ) (hv : ∀ j t, χ (v j) t = k (o j) (x j) t)
    (D : Finset (Finset J))
    (hrel : ∀ U : Finset J, U.card ≤ 2 →
      ∀ z ∈ large (rowMoment p (fiberWeights P word w)) τ,
      ∀ t ∈ large (rowMoment p (fiberWeights P word w)) τ, ∑ j ∈ U, v j = z+t → U ∈ D)
    (hgap : ∀ U ∈ D, U ≠ ∅ → 3 ≤ U.card) :
    Moment.Signs μ (Post.bit A o x) σ := by
  have hu (j : J) : |-b (o j) (x j)| = 1 := by
    rcases hp.signs.unit (o j) (x j) with h|h <;> norm_num [h]
  obtain ⟨hm,hm',he⟩ := fiber_prior hs.pre
  have h := prior_signs hg hC hp.binary p s (Trace.uniform_prob T (hp.posP.mono hp.sub))
    hp.cap hl hl' (fiberWeights P word w) (fun i => (fiber_bound hp hK w i).1) hK
    (fun i => (fiber_bound hp hK w i).2) hm hτ j ht v D hrel hgap
    (fun j => -b (o j) (x j)) hu (modelBit o x p b v) (model_sign o x p b v)
  refine bit_signs hs.pre hp.signs hx hv (δ := τ * momentCost C l (log (Nat.card F)) K j /
    (Fintype.card (AddChar F ℂ) * Fourier.mass (Spectrum.joint (fiberWeights P word w))
      (Condition.sumLabel p) s)) ?_ (hcost _ ?_)
  · rw [he]
    exact h
  · rw [AddChar.card_eq,mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < (Fintype.card F : ℝ))).mp hm'
end
end Bounty.Regular82.Ent
end SourceEntFiber
section SourceCBSPrior
namespace Bounty.Regular82.CBS
open Filter Real Scale
noncomputable section
variable {C l D δ : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prior_scalar_pow (hδ : 0 < δ) (N : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ M P : ℝ, 0 ≤ M → M ≤ exp (δ*L/2) →
      exp (-(log L)^1099) ≤ P → exp (-(δ*L)) * M / P ≤ 1/L^N := by
  filter_upwards [log_power 1099 (4/δ), exp_linear (show 0 < δ/4 by positivity) N]
    with L h hN M P hM hM' hP
  rw [div_mul_eq_mul_div,div_le_iff₀ hδ] at h
  have h1 := mul_le_mul_of_nonneg_left hM' (exp_pos (-(δ * L))).le
  have hp := (exp_pos _).trans_le hP
  apply (div_le_div_of_nonneg_right h1 hp.le).trans
  apply (div_le_div_of_nonneg_left (by positivity) (exp_pos _) hP).trans
  rw [← exp_add, ← exp_sub]
  exact le_trans (exp_le_exp.mpr (by linarith only [h])) hN
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prior_scalar (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ M P : ℝ, 0 ≤ M → M ≤ exp (δ*L/2) →
      exp (-(log L)^1099) ≤ P → exp (-(δ*L)) * M / P ≤ 1/L^7 :=
  prior_scalar_pow hδ 7
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prior_density (hδ : 0 < δ) (d : ℕ) (a : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ K : ℝ, 0 < K → K ≤ exp (a*L/(log L)^4) →
      (2:ℝ)^(d+1)*log K ≤ δ*L/8 := by
  filter_upwards [log_power_large 4 (by decide) (8*(2:ℝ)^(d+1)*a/δ),
    eventually_gt_atTop (0:ℝ), tendsto_log_atTop.eventually (eventually_gt_atTop (0:ℝ))]
      with L h hL he K hK hK'
  have hx := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp h) hL.le
  have hk := (log_le_iff_le_exp hK).mpr hK'
  apply (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ (2:ℝ)^(d+1))).trans
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hx]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prior_depth (hC : 1 ≤ C) (hl : 0 < l) (hD : 0 < D) (hδ : 0 < δ) :
    ∃ d : ℕ, ∀ a : ℝ, ∀ᶠ L : ℝ in atTop, 2^(d+1)+2 ≤ senders L ∧
      ∀ R K : ℝ, R ≤ 2*D*L*log 2 → 0 < K → K ≤ exp (a*L/(log L)^4) →
        Ent.momentCost C l R K d ≤ exp (δ*L/4) := by
  have hD' := mul_pos (show 0 < 2*D by positivity) (log_pos (by norm_num : (1:ℝ)<2))
  obtain ⟨d,hd⟩ := Ent.choose_depth hD' (show 0 < δ/4 by positivity) hC hl
  refine ⟨d,fun a => ?_⟩
  filter_upwards [senders_tendsto.eventually (eventually_ge_atTop (2^(d+1)+2)),
    prior_density hδ d a, eventually_gt_atTop (0:ℝ)] with L ht hk hL
  refine ⟨ht,?_⟩
  intro R K hR hK hK'
  have h1 := mul_le_mul_of_nonneg_right hR (exp_pos (-(1/(100*C))*l*d)).le
  have h2 := mul_le_mul_of_nonneg_right hd hL.le
  rw [Ent.momentCost,exp_le_exp]
  linarith only [h1,h2,hk K hK hK']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prior_moment (hC : 1 ≤ C) (hl : 0 < l) (hD : 0 < D) (hδ : 0 < δ) (a : ℝ) :
    ∃ d : ℕ, ∀ᶠ L : ℝ in atTop, 2^(d+1)+2 ≤ senders L ∧
      ∀ R K : ℝ, R ≤ 2*D*L*log 2 → 0 < K → K ≤ exp (a*L/(log L)^4) →
        Ent.momentCost C l R K d ≤ exp (δ*L/4) := by
  obtain ⟨d,hd⟩ := prior_depth hC hl hD hδ
  exact ⟨d,hd a⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prior_cost (hC : 1 ≤ C) (hl : 0 < l) (hD : 0 < D) (hδ : 0 < δ) (a : ℝ) :
    ∃ d : ℕ, ∀ᶠ L : ℝ in atTop, 2^(d+1)+2 ≤ senders L ∧
      ∀ R K P : ℝ, R ≤ 2*D*L*log 2 → 0 < K → K ≤ exp (a*L/(log L)^4) →
        exp (-(log L)^1099) ≤ P →
        exp (-(δ*L)) * Ent.momentCost C l R K d / P ≤ 1/L^7 := by
  obtain ⟨d,hd⟩ := prior_moment hC hl hD hδ a
  refine ⟨d,?_⟩
  filter_upwards [hd,prior_scalar hδ,eventually_gt_atTop (0:ℝ)] with L h hs hL
  refine ⟨h.1,?_⟩
  intro R K P hR hK hK' hP
  apply hs _ P (exp_pos _).le _ hP
  apply (h.2 R K hR hK hK').trans
  exact exp_le_exp.mpr (by linarith only [mul_pos hδ hL])
end
end Bounty.Regular82.CBS
end SourceCBSPrior
section SourceSupport82Prior
namespace Bounty.Regular82.Support82
open Finset Spectrum MarkedQC
open scoped Classical
noncomputable section
variable {I J X Y Λ F : Type} [Fintype I] [Fintype J] [Fintype Y]
  [AddCommGroup F] [Fintype F] [Fintype Λ]
  {τ η ρ L : ℝ} {m h u : ℕ}
omit [Fintype F] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prior_score (hF : ∀ x : F, (2:ℕ) • x = 0) (p : Y → F) (ν : Y → ℝ)
    (U : X → Y → ℝ) (x : J → X) (r : J → AddChar F ℂ) (σ : J → ℝ)
    (hn : ∑ y, ν y = 1)
    (he : ∀ j y, ν y ≠ 0 → U (x j) y = σ j * Ent.χ (r j) (p y))
    (hσ : ∀ j, |σ j| = 1) (S : Finset J) (z w : AddChar F ℂ)
    (hz : ∑ j ∈ S, r j = z + w) :
    |∑ y, ν y * (Ent.χ (z + w) (p y) * ∏ j ∈ S, U (x j) y)| = 1 := by
  have hterm (y : Y) : ν y * (Ent.χ (z + w) (p y) * ∏ j ∈ S, U (x j) y) =
      ν y * ∏ j ∈ S, σ j := by
    by_cases h : ν y = 0
    · rw [h, zero_mul, zero_mul]
    have hp : ∏ j ∈ S, U (x j) y = (∏ j ∈ S, σ j) * Ent.χ (z + w) (p y) := by
      rw [← hz, Ent.χ_sum_left hF, ← prod_mul_distrib]
      exact prod_congr rfl fun j _ => he j y h
    rw [hp, mul_left_comm (Ent.χ _ _) _ _, ← sq, ← sq_abs, Ent.χ_abs hF, one_pow, mul_one]
  simp_rw [hterm]
  rw [← sum_mul, hn, one_mul]
  simp only [Finset.abs_prod, hσ, prod_const_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem suite_prior (hF : ∀ x : F, (2:ℕ) • x = 0)
    (p : Y → F) (ν : I → Y → ℝ) (U : X → Y → ℝ) (i₀ : I)
    (tests : Λ → Query J I X Y) (x : J → X)
    (r : J → AddChar F ℂ) (σ : J → ℝ)
    (hn : ∑ y, ν i₀ y = 1)
    (he : ∀ j y, ν i₀ y ≠ 0 → U (x j) y = σ j * Ent.χ (r j) (p y))
    (hσ : ∀ j, |σ j| = 1) (hτ : τ < 1) (hm : 2 ≤ m) (hh : 3 ≤ h)
    (hg : (suite (Ent.rowMoment p ν) Ent.χ p ν U i₀ tests τ m h u η ρ L).good x) :
    ∃ D : Finset (Finset J),
      (∀ S : Finset J, S.card ≤ 2 → ∀ z ∈ large (Ent.rowMoment p ν) τ,
        ∀ w ∈ large (Ent.rowMoment p ν) τ, ∑ j ∈ S, r j = z+w → S ∈ D) ∧
      ∀ A ∈ D, A ≠ ∅ → 3 ≤ A.card := by
  let a := Ent.rowMoment p ν
  let d := regData J a τ m Ent.χ p (ν i₀) U
  have hd : d.Good τ h u x := (suite_good.mp hg).1
  refine ⟨d.A τ x, ?_, fun A hA hne => hh.trans (hd.1 A hA (nonempty_iff_ne_empty.mpr hne))⟩
  intro S hs z hz w hw heq
  let q : AddChar F ℂ × AddChar F ℂ × Finset J := (z,w,S)
  have hq : q ∈ regularChoices J a τ m :=
    mem_product.mpr ⟨hz, mem_product.mpr ⟨hw, mem_filter.mpr ⟨mem_univ _, by
      change S.card ≤ 2 * m
      omega⟩⟩⟩
  unfold TestData.A family
  refine mem_image.mpr ⟨q, mem_filter.mpr ⟨hq, ?_⟩, ?_⟩
  · change τ < |score (fun _ => ν i₀) U (fun _ : Unit => q.2.2)
      (regularField Ent.χ p q) x|
    rw [regularScore]
    exact hτ.trans_eq (prior_score hF p (ν i₀) U x r σ hn he hσ S z w heq).symm
  · ext j
    simp [TestData.W, regData, outside, d, q]
end
end Bounty.Regular82.Support82
end SourceSupport82Prior
section SourceEntScale
namespace Bounty.Regular82.Ent
noncomputable section
open Finset Real Selection Spectrum MarkedQC Filter
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def RowBound (l D ξ a L : ℝ) (g : ℕ) : Prop :=
  ∀ {V S I F : Type} [Fintype V] [AddCommGroup F] [Fintype F]
    {q : ℕ} {G : SimpleGraph V} {R : Set V} {bank : Bank.Design q S}
    {Q : Bool → Finset V} {P W T : Finset V} {A : Bool → V → V → ZMod 2}
    {Apm : V → V → ZMod 2} {f : Bank.Vertex S → V} {word : V → Bank.Word q}
    {ordEdit : Bool → V → Prop} {sendEdit : V → Prop}
    {p : V → F} {b : Bool → V → ℝ} {k : Bool → V → F → ℝ}
    {center size ε δ η γ : ℝ},
    Trace.Prepared G R bank Q P W T A Apm f word ordEdit sendEdit p b k
      center size (D*L) l (exp (a*L/(log L)^4)) ε δ η γ →
    ∀ (w : I → Bank.Word q) (i : I),
      ∑ z, |rowMoment p (fiberWeights P word w) i z| ^ g ≤ exp (ξ*L/100)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def PriorBound (l D δ a L : ℝ) : Prop :=
  ∀ {V S I J Λ F : Type} [Fintype V] [Fintype I] [Fintype J] [Fintype Λ]
    [AddCommGroup F] [Fintype F]
    {q : ℕ} {G : SimpleGraph V} {R : Set V} {bank : Bank.Design q S}
    {Q : Bool → Finset V} {P W T : Finset V} {A : Bool → V → V → ZMod 2}
    {Apm : V → V → ZMod 2} {f : Bank.Vertex S → V} {word : V → Bank.Word q}
    {ordEdit : Bool → V → Prop} {sendEdit : V → Prop}
    {p : V → F} {b : Bool → V → ℝ} {k : Bool → V → F → ℝ}
    {center size ε δ' η γ : ℝ}
    {w : I → Bank.Word q} {s : F} {μ : Law (I → V)} {d H α : ℝ}
    {o : J → Bool} {x : J → V} {i₀ : I} {tests : Λ → Query J I V V}
    {m h u : ℕ} {β ρ : ℝ},
    Trace.Prepared G R bank Q P W T A Apm f word ordEdit sendEdit p b k
      center size (D*L) l (exp (a*L/(log L)^4)) ε δ' η γ →
    Condition.Selected G Q P A sendEdit word p k w s μ d
      (exp (-(log L)^1099)/Fintype.card F) H α →
    Fintype.card I = Scale.senders L → (∀ j, x j ∈ Q (o j)) → 2 ≤ m → 3 ≤ h →
    (suite (rowMoment p (fiberWeights P word w)) χ p (fiberWeights P word w)
      (reference Q A) i₀ tests (exp (-(δ*L))) m h u β ρ L).good x →
    Moment.Signs μ (Post.bit A o x) (1/L^7)
variable {C l D ξ δ : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_row_bound (hg : GGMT 2 C) (hC : 1 ≤ C) (hl : 0 < l) (hl' : l ≤ 1)
    (hD : 0 < D) (hξ : 0 < ξ) :
    ∃ g : ℕ, 0 < g ∧ Even g ∧ ∀ a : ℝ, ∀ᶠ L : ℝ in atTop,
      g+2 ≤ Scale.senders L ∧ RowBound l D ξ a L g := by
  obtain ⟨j,hj⟩ := CBS.prior_depth hC hl hD (show 0 < ξ/25 by positivity)
  refine ⟨2^(j+1),by positivity,Even.pow_of_ne_zero even_two (Nat.succ_ne_zero _),?_⟩
  intro a
  filter_upwards [hj a] with L hL
  refine ⟨hL.1,?_⟩
  intro V S I F _ _ _ q G R bank Q P W T A Apm f word oe se p b k c sz ε δ η γ hp w i
  have hR : log (Nat.card F) ≤ 2*D*L*log 2 := hp.order.trans_eq (by ring)
  refine (fiber_moment hg hC hp hl hl' (exp_pos _) w j i).trans ?_
  exact (hL.2 _ _ hR (exp_pos _) le_rfl).trans_eq (by congr 1; ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prior_bound (hg : GGMT 2 C) (hC : 1 ≤ C) (hl : 0 < l) (hl' : l ≤ 1)
    (hD : 0 < D) (hδ : 0 < δ) (a : ℝ) :
    ∀ᶠ L : ℝ in atTop, PriorBound l D δ a L := by
  obtain ⟨j,hj⟩ := CBS.prior_cost hC hl hD hδ a
  filter_upwards [hj,eventually_gt_atTop (0:ℝ)] with L hc hL
  intro V S I J Λ F _ _ _ _ _ _ q G R bank Q P W T A Apm f word oe se p b k c sz ε δ' η γ
    w s μ d H α o x i₀ tests m h u β ρ hp hs ht hx hm hh hgood
  have hR : log (Nat.card F) ≤ 2*D*L*log 2 := hp.order.trans_eq (by ring)
  have hτ : exp (-(δ*L)) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hδ hL))
  choose v hv using fun j => sign_is_char (hp.signs.char (o j) (x j)) (hp.signs.mul (o j) (x j))
  have hu (j : J) : |-b (o j) (x j)| = 1 := by
    rcases hp.signs.unit (o j) (x j) with he|he <;> norm_num [he]
  have he (j : J) (y : V) (hy : fiberWeights P word w i₀ y ≠ 0) :
      reference Q A (x j) y = -b (o j) (x j) * χ (v j) (p y) := by
    have hy' : y ∈ Condition.cell (P : Set V) word (w i₀) := unif_support hy
    rw [reference_mem A hp.disQ (hx j), hp.signs.repr _ _ (hx j) _ hy'.1,
      neg_mul,χ,hv]
  obtain ⟨D',hrel,hgap⟩ := Support82.suite_prior hp.binary p (fiberWeights P word w)
    (reference Q A) i₀ tests x v (fun j => -b (o j) (x j))
    (fiber_bound hp (exp_pos _) w i₀).1.2 he hu hτ hm hh hgood
  exact fiber_signs hg hC hp hs hl hl' (exp_pos _) hx (exp_pos (-(δ*L))).le j
    (hc.1.trans_eq ht.symm) (fun M => hc.2 _ _ M hR (exp_pos _) le_rfl)
    v hv D' hrel hgap
end
end Bounty.Regular82.Ent
end SourceEntScale
section SourceConditionCrop
namespace Bounty.Regular82.Condition
open Finset Selection Pool Real
open scoped Classical
noncomputable section
variable {V F I : Type} [Fintype V] [Fintype I] [AddCommGroup F]
  {G : SimpleGraph V} {P : Finset V} {Q : Bool → Finset V} {q N : ℕ}
  {A : Bool → V → V → ZMod 2} {Apm : V → V → ZMod 2}
  {ordEdit : Bool → V → Prop} {sendEdit : V → Prop}
  {word : V → Bank.Word q} {p : V → F} {b : Bool → V → ℝ} {χ : Bool → V → F → ℝ}
  {w : I → Bank.Word q} {s : F} {μ : Law (I → V)}
  {d r H α η θ : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordinary_data {R : Set V} {size m a ε δ v ξ E B L : ℝ}
    (hb : ClassBudget N size m a ε η θ v ξ E)
    (hq : ∀ u, (Q u).Nonempty) (hp : P.Nonempty)
    (hR : ∀ u, (Q u : Set V) ⊆ R) (hd : Disjoint (Q true) (Q false))
    (hsize : ∀ u, size ≤ ((Q u).card : ℝ))
    (hbal : Selected G Q P A sendEdit word p χ w s μ d r H α)
    (hχ : Trace.Signs Q P A p b χ)
    (he : Trace.Sparse G Q P A Apm ordEdit sendEdit η)
    (hflat : Trace.Flat P word δ) (hδ : δ < 1)
    (hop : NormLE ↑(Q true) ↑(Q false) (Pool.sign Apm) ε)
    (hn : ∀ u, NormLE ↑(Q u) ↑P (Pool.sign (A u)) ε)
    (hc : η + α / θ ≤ 1/8) (hL : L ≤ a / 8 * size) (hB : 0 ≤ B)
    (hcost : ε ≤ B * √((a / 8) * ((1 - δ) / Fintype.card (Bank.Word q))))
    (gp : ∀ X ⊆ R, m ≤ (X.ncard : ℝ) → Ordinary G X N (a * X.ncard) E) :
    ∃ C : Bool × Fin N → Set V, OrdinaryData G Q P A ordEdit word χ s μ C L θ E B := by
  let U := usable G Q A ordEdit χ s μ θ
  have hU (u) : U u ⊆ ↑(Q u) := fun _ hx => hx.1
  have hret := usable_size hq hbal hχ he hb.theta_pos hc
  obtain ⟨C,hC,hs,hdis,hact⟩ := paired_families hb hR hd hsize hU hret he.mixed hop gp
  have haa := hb.a_pos
  have hsub (i) := (hC i).trans (hU i.1)
  refine ⟨C,hsub,?_,hdis,fun i x hx => (hC i hx).2.1,
    fun i x hx => (hC i hx).2.2.1,fun i x hx => (hC i hx).2.2.2,hact,?_⟩
  · intro i
    exact hL.trans ((mul_le_mul_of_nonneg_left (hsize i.1) (by positivity)).trans (hs i))
  · intro i z
    refine norm_to_each_word (V := V) (W := Bank.Word q) (T := ↑P)
      (S := ↑(Q i.1)) (U := C i) (K := Pool.sign (A i.1)) (ε := ε) (η := B) (a := a/8)
      (by simpa using hp) word (δ := δ)
      (by simpa only [Finset.toFinset_coe] using hflat) hδ ?_ (hsub i)
      (by positivity) ?_ hB hcost z
    · exact hn i.1
    rw [Set.ncard_coe_finset]
    exact hs i
end
end Bounty.Regular82.Condition
end SourceConditionCrop
section SourceConditionApply
namespace Bounty.Regular82.Condition
open Finset Real Selection Scale Pool
open scoped Classical
noncomputable section
variable {V F S I : Type} [Fintype V] [Fintype I] [Fintype F] [AddCommGroup F]
  {G : SimpleGraph V} {R : Set V} {P W T : Finset V} {Q : Bool → Finset V} {N : ℕ}
  {A : Bool → V → V → ZMod 2} {Apm : V → V → ZMod 2}
  {ordEdit : Bool → V → Prop} {sendEdit : V → Prop}
  {p : V → F} {b : Bool → V → ℝ} {χ : Bool → V → F → ℝ}
  {d l K rank A₀ σ ξ L D : ℝ} {bank : Bank.Design (width L) S}
  {a : Bank.Vertex S → V} {word : V → Bank.Word (width L)}
omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trace_edge (G : SimpleGraph V) :
    (fun u v => (Assembly.edge G u v : ℝ)) = Trace.edge G := by
  funext u v
  by_cases h : G.Adj u v <;> simp [Trace.edge, Assembly.edge, h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem allowed_gp (hL : Allowed A₀ σ ξ L) {n : ℕ} (hn : 0 < n)
    (hlog : L = log n) (hR : R.ncard = n)
    (pool : Conclusion G R σ D ξ 1100 83 (gpFraction L))
    (hN : N ≤ ⌈(log L)^(83:ℝ)⌉₊) :
    ∀ U ⊆ R, gpSize σ L ≤ (U.ncard : ℝ) →
      Ordinary G U N (gpFraction L * U.ncard) (qeBound A₀ L) := by
  intro U hU ht
  have hm := pool.ordinary U hU
  rw [hR, ← hlog, Real.rpow_def_of_pos (by positivity : (0:ℝ) < n), ← hlog] at hm
  have ho := ordinary_crop (hm ht) hN
  obtain ⟨C,hs,hsize,hdis,hop⟩ := ho
  exact ⟨C,hs,hsize,hdis,fun i j hij => (hop i j hij).mono hL.gp_norm⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem from_prepared (hL : Allowed A₀ σ ξ L)
    (prep : Trace.Prepared G R bank Q P W T A Apm a word ordEdit sendEdit p b χ
      d (sideSize σ L) rank l K (opCost ξ L) (wordCost ξ L) (prior L) (gamma L))
    (hN : N ≤ ⌈(log L)^(83:ℝ)⌉₊)
    (gp : ∀ U ⊆ R, gpSize σ L ≤ (U.ncard : ℝ) →
      Ordinary G U N (gpFraction L * U.ncard) (qeBound A₀ L))
    (ht : Fintype.card I = senders L) (good : (I → Bank.Word (width L)) → Prop)
    (hgood : (Law.uniform (I → Bank.Word (width L))).prob (fun w => ¬good w) ≤ 1/16) :
    ∃ w s μ, ∃ C : Bool × Fin N → Set V, good w ∧
      Selected G Q P A sendEdit word p χ w s μ d (prior L / Fintype.card F)
        (momentLimit L) (alpha L) ∧
      OrdinaryData G Q P A ordEdit word χ s μ C (classSize A₀ L) (theta L)
        (qeBound A₀ L) (wordCost ξ L) := by
  have ht' : 0 < Fintype.card I := ht.symm ▸ hL.positive
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp ht'
  have hv := prep.variance
  rw [← trace_edge G] at hv
  have hc := hL.budget _ _ prep.sizeP hgood
  rw [← ht] at hc
  obtain ⟨w,s,μ,hw,hsel⟩ := select_data i good prep.posQ prep.posP prep.range
    prep.flat hL.flat prep.signs prep.normP prep.sparse hv (exp_pos _).le hL.moment
    (exp_pos _) hc
  obtain ⟨C,hC⟩ := ordinary_data (hL.classes N hN) prep.posQ prep.posP prep.subQ
    prep.disQ prep.sizeQ hsel prep.signs prep.sparse prep.flat hL.flat prep.normQ
    prep.normP hL.retained hL.class_bound (exp_pos _).le hL.word_bound gp
  exact ⟨w,s,μ,C,hw,hsel,hC⟩
end
end Bounty.Regular82.Condition
end SourceConditionApply
section SourceConditionFinal
namespace Bounty.Regular82.Condition
open Finset Real Filter Selection Scale
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_condition {A₀ σ ξ : ℝ} (hA : 1 ≤ A₀) (hs : 0 < σ)
    (hs' : σ < 1/4) (hξ : 0 < ξ) :
    ∀ᶠ n : ℕ in atTop, let L := log (n : ℝ);
      ∀ {V F S I : Type} [Fintype V] [Fintype I] [Fintype F] [AddCommGroup F]
        {G : SimpleGraph V} {R : Set V} {P W T : Finset V} {Q : Bool → Finset V} {N : ℕ}
        {A : Bool → V → V → ZMod 2} {Apm : V → V → ZMod 2}
        {ordEdit : Bool → V → Prop} {sendEdit : V → Prop}
        {p : V → F} {b : Bool → V → ℝ} {χ : Bool → V → F → ℝ}
        {d l K rank D : ℝ} {bank : Bank.Design (width L) S}
        {a : Bank.Vertex S → V} {word : V → Bank.Word (width L)},
        R.ncard = n →
        Pool.Conclusion G R σ D ξ 1100 83 (exp (-(L / log L))) →
        Trace.Prepared G R bank Q P W T A Apm a word ordEdit sendEdit p b χ
          d ((n:ℝ)^(1-σ/64)) rank l K (exp (-ξ*L/4)) (exp (-ξ*L/8))
          (exp (-((log L)^1099))) (8 * ((log L)^4 / L)) →
        N ≤ ⌈(log L)^(83:ℝ)⌉₊ → Fintype.card I = senders L →
        ∀ good : (I → Bank.Word (width L)) → Prop,
          (Law.uniform (I → Bank.Word (width L))).prob (fun w => ¬good w) ≤ 1/16 →
          ∃ w s μ, ∃ C : Bool × Fin N → Set V, good w ∧
            Selected G Q P A sendEdit word p χ w s μ d
              (exp (-(log L)^1099) / Fintype.card F)
              (((1/5000:ℝ) * width L)^2 / 128) (exp (-(log L)^1098)) ∧
            OrdinaryData G Q P A ordEdit word χ s μ C
              (exp ((1/(2*A₀)) * (A₀*L))) (exp (-(log L)^1098 / 2))
              (exp (-((log (A₀*L))^(10*(80:ℝ)+20)))) (exp (-ξ*L/8)) := by
  have hl : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (eventually_allowed hA hs hs' hξ),
    eventually_gt_atTop (0:ℕ)] with n hb hn
  intro L V F S I _ _ _ _ G R P W T Q N A Apm ordEdit sendEdit p b χ d l K rank
    D bank a word hr pool prep hN ht good hgood
  rw [Real.rpow_def_of_pos (by positivity : (0:ℝ) < n)] at prep
  exact from_prepared hb prep hN (allowed_gp hb hn rfl hr pool hN) ht good hgood
end
end Bounty.Regular82.Condition
end SourceConditionFinal
section SourceConditionFair
namespace Bounty.Regular82.Condition
open Selection
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fair_event {X : Type} [Nonempty X] {s t : Fintype X} {E : X → Prop} {r : ℝ}
    (h : @Law.prob X s (@Law.uniform X s _) E < r) :
    @Law.prob X t (@Law.uniform X t _) E ≤ r := by
  rw [Subsingleton.elim t s]
  exact h.le
end
end Bounty.Regular82.Condition
end SourceConditionFair
section SourceSupport82PriorPad
namespace Bounty.Regular82.Support82
open Finset
open scoped Classical
noncomputable section
variable {V F S : Type} [Fintype V] [Fintype F] [AddCommGroup F] {q : ℕ}
  {G : SimpleGraph V} {R : Set V} {D : Bank.Design q S}
  {Q : Bool → Finset V} {P W T : Finset V} {A : Bool → V → V → ZMod 2}
  {Apm : V → V → ZMod 2} {a : Bank.Vertex S → V} {word : V → Bank.Word q}
  {ordEdit : Bool → V → Prop} {sendEdit : V → Prop}
  {p : V → F} {b : Bool → V → ℝ} {k : Bool → V → F → ℝ}
  {center size rank l K ε δ η γ : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def padded (p : V → F) (b : Bool → V → ℝ) (k : Bool → V → F → ℝ)
    (u : Bool) (x y : V) : ZMod 2 :=
  if b u x * k u x (p y) = 1 then 0 else 1
omit [Fintype F] [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem padded_repr (hs : Trace.Signs Q P A p b k) (u : Bool) (x y : V) :
    Pool.sign (padded p b k u) x y = b u x * k u x (p y) := by
  rcases hs.unit u x with hb | hb <;> rcases hs.char u x (p y) with hk | hk <;>
    norm_num [Pool.sign, padded, hb, hk]
omit [Fintype F] [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem padded_eq (hs : Trace.Signs Q P A p b k)
    (u : Bool) (x : V) (hx : x ∈ Q u) (y : V) (hy : y ∈ P) :
    padded p b k u x y = A u x y := by
  rw [padded, ← hs.repr u x hx y hy]
  have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hz (A u x y) with h | h <;> norm_num [Pool.sign, h]
omit [Fintype F] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem padded_norm (hs : Trace.Signs Q P A p b k) (u : Bool)
    (hn : Pool.NormLE ↑(Q u) ↑P (Pool.sign (A u)) ε) :
    Pool.NormLE ↑(Q u) ↑P (Pool.sign (padded p b k u)) ε := by
  intro f g
  refine le_trans (le_of_eq (congrArg abs ?_)) (hn f g)
  simp only [Finset.toFinset_coe]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  rw [padded_repr hs, hs.repr u x hx y hy]
omit [Fintype F] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem padded_sparse (hs : Trace.Signs Q P A p b k)
    (he : Trace.Sparse G Q P A Apm ordEdit sendEdit η) :
    Trace.Sparse G Q P (padded p b k) Apm ordEdit sendEdit η := by
  refine ⟨he.ordinary, he.sender, ?_, he.mixed⟩
  intro u
  refine le_trans (le_of_eq ?_) (he.pair u)
  simp only [Finset.toFinset_coe]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  simp only [Pool.error, padded_eq hs u x hx y hy]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pad_prepared
    (hp : Trace.Prepared G R D Q P W T A Apm a word ordEdit sendEdit p b k
      center size rank l K ε δ η γ) :
    ∃ A' : Bool → V → V → ZMod 2,
      Trace.Prepared G R D Q P W T A' Apm a word ordEdit sendEdit p b k
        center size rank l K ε δ η γ ∧
      (∀ u x, x ∈ Q u → ∀ y, Pool.sign (A' u) x y = b u x * k u x (p y)) ∧
      (∀ u x, x ∈ Q u → ∀ y ∈ P, A' u x y = A u x y) := by
  refine ⟨padded p b k, ?_, fun u x _ => padded_repr hp.signs u x, padded_eq hp.signs⟩
  exact ⟨hp.subQ, hp.subP, hp.subW, hp.disQ, hp.disQP, hp.disQW, hp.disPW,
    hp.sizeQ, hp.sizeP, hp.posQ, hp.posP, hp.normQ,
    fun u => padded_norm hp.signs u (hp.normP u), hp.binary, hp.order,
    ⟨hp.signs.unit, hp.signs.char, hp.signs.mul, fun u x _ y _ => padded_repr hp.signs u x y⟩,
    hp.cap, hp.sub, hp.density, hp.fibers, hp.sites, padded_sparse hp.signs hp.sparse,
    hp.flat, hp.range, hp.variance⟩
end
end Bounty.Regular82.Support82
end SourceSupport82PriorPad
section SourceSupport82PriorRows
namespace Bounty.Regular82.Support82
open Finset
open scoped Classical
noncomputable section
variable {V F S I : Type} [Fintype V] [Fintype F] [AddCommGroup F] [Fintype I]
  {q N : ℕ} {G : SimpleGraph V} {R : Set V} {D : Bank.Design q S}
  {Q : Bool → Finset V} {P W T : Finset V} {A : Bool → V → V → ZMod 2}
  {Apm : V → V → ZMod 2} {a : Bank.Vertex S → V} {word : V → Bank.Word q}
  {ordEdit : Bool → V → Prop} {sendEdit : V → Prop}
  {p : V → F} {b : Bool → V → ℝ} {k : Bool → V → F → ℝ}
  {center size rank l K ε δ η γ : ℝ}
  {s : F} {μ : Selection.Law (I → V)} {C : Bool × Fin N → Set V}
  {size' θ E B : ℝ} {n : Bool × Fin N → ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordinary_chars
    (hp : Trace.Prepared G R D Q P W T A Apm a word ordEdit sendEdit p b k
      center size rank l K ε δ η γ)
    (hrep : ∀ u x, x ∈ Q u → ∀ y, Pool.sign (A u) x y = b u x * k u x (p y))
    (hclass : Condition.OrdinaryData G Q P A ordEdit word k s μ C size' θ E B)
    (x : Parity.Pos n → V) (hx : ∀ j, x j ∈ C j.1) :
    ∃ (v : Parity.Pos n → AddChar F ℂ) (σ : Parity.Pos n → ℝ),
      (∀ j y, Spectrum.reference Q A (x j) y = σ j * Ent.χ (v j) (p y)) ∧
      (∀ j, |σ j| = 1) ∧ (∀ j, Ent.χ (v j) s = 1) ∧
      ∀ j t, Ent.χ (v j) t = k j.1.1 (x j) t := by
  choose v hv using fun j : Parity.Pos n =>
    Ent.sign_is_char (hp.signs.char j.1.1 (x j)) (hp.signs.mul j.1.1 (x j))
  refine ⟨v, fun j => -b j.1.1 (x j), ?_, ?_, ?_, hv⟩
  · intro j y
    rw [Spectrum.reference_pos hclass hp.disQ hx,
      hrep _ _ (hclass.sub j.1 (hx j)), neg_mul, Ent.χ, hv]
  · intro j
    rcases hp.signs.unit j.1.1 (x j) with hb | hb <;> norm_num [hb]
  · intro j
    exact (hv j s).trans (hclass.sign j.1 (x j) (hx j))
end
end Bounty.Regular82.Support82
end SourceSupport82PriorRows
section SourceConvexTrial
namespace Bounty.Regular82.MarkedQC.Query
open Real Spectrum Transform
open scoped Classical
noncomputable section
variable {J I X Y F Z : Type} (d : Query J I X Y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Rest := { i : I // i ∉ d.idx }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev regLaw (ν : I → Y → ℝ) (i : d.Rest) := ν (d.split (.inl i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev markLaw (ν : I → Y → ℝ) (i : ↥d.idx) := ν (d.split (.inr i))
variable [Fintype I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem split_size : Fintype.card (d.Rest ⊕ ↥d.idx) = Fintype.card I :=
  Fintype.card_congr d.split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem split_sum : Fintype.card d.Rest + Fintype.card ↥d.idx = Fintype.card I := by
  rw [← Fintype.card_sum, d.split_size]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem split_range : Fintype.card d.Rest ≤ Fintype.card I ∧
    Fintype.card I ≤ Fintype.card d.Rest + 3 := by
  have := d.split_sum
  have := d.arity
  omega
variable [Fintype Y] [Fintype Z]
omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reg_moment (ν : I → Y → ℝ) (p : Y → F) (χ : Z → F → ℝ) {g : ℕ} {M : ℝ}
    (hm : ∀ i, ∑ z, |spectrum ν p χ i z| ^ g ≤ M) (i : d.Rest) :
    ∑ z, |spectrum (d.regLaw ν) p χ i z| ^ g ≤ M :=
  hm (d.split (.inl i))
variable [Fintype J] [Fintype X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reg_far (ν : I → Y → ℝ) (p : Y → F) (χ : Z → F → ℝ) (U : X → Y → ℝ)
    (x : J → X) (h : J → ℕ) {ρ S γ : ℝ}
    (hfar : ¬farBad ν χ p U (tiltChoices J (Fintype.card I) ρ) S (γ/2) x)
    (hh : ∀ j, h j ≤ Fintype.card I)
    (ht : ∀ j, |2 * (h j / (Fintype.card I:ℝ)) - 1| ≤ ρ)
    (θ : J → ℝ) (hθ : ∀ j, |θ j| ≤ π/2) (hS : S ≤ ∑ j, θ j ^ 2)
    (i : d.Rest) (z : Z) :
    ‖regular (d.regLaw ν) p χ (fun j => U (x j)) i z
      (fun j => Angle.b (h j / (Fintype.card I:ℝ)) (θ j))
      (fun j => Angle.c (h j / (Fintype.card I:ℝ)) (θ j))‖ ≤ γ := by
  have he := far_bound ν χ p U (tiltChoices J (Fintype.card I) ρ) S (γ/2) x hfar
    (d.split (.inl i)) z _ (tilt_mem _ _ h hh ht) θ hθ hS
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  exact he
end
end Bounty.Regular82.MarkedQC.Query
end SourceConvexTrial
section SourceSupport82Ready
namespace Bounty.Regular82.Support82
open Finset Real Spectrum MarkedQC
open scoped Classical
noncomputable section
variable {I I' J Z H Y X F : Type} [Fintype I] [Fintype J] [Fintype Z] [AddCommGroup Z]
  [Fintype H] [Fintype Y] [Fintype I']
  {A ξ δ L : ℝ} {g u r h : ℕ}
omit [AddCommGroup Z] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem large_reindex (a : I → Z → ℝ) (l : I' → I) (τ : ℝ) :
    large (a ∘ l) τ ⊆ large a τ := by
  intro w hw
  obtain ⟨i, hi⟩ := (mem_large _ _ _).mp hw
  exact (mem_large _ _ _).mpr ⟨l i, hi⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relations_reindex (a : I → Z → ℝ) (l : I' → I) (τ : ℝ)
    (v : Finset J → Z) (D : Finset (Finset J)) (hd : Fourier.Relations a τ r v D) :
    Fourier.Relations (a ∘ l) τ r v D :=
  fun U hU z hz w hw => hd U hU z (large_reindex a l τ hz) w (large_reindex a l τ hw)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_reindex (a : I → Z → ℝ) (l : I' → I) (τ : ℝ)
    (m : (H → Finset J) → Z → ℝ) (T : Finset J) (E : Finset (Finset J))
    (he : Fourier.MarkedRelations a τ r m T E) :
    Fourier.MarkedRelations (a ∘ l) τ r m T E :=
  fun B hB z hz => he B hB z (large_reindex a l τ hz)
namespace Budget
variable (b : Budget A ξ δ L g u r)
include b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reg_ready (a : I → Z → ℝ) (χ : Z → F → ℝ) (p : Y → F) (ν : Y → ℝ)
    (U : X → Y → ℝ) (x : J → X) (v : J → Z) (σ : J → ℝ)
    (hχ : ∀ w y, |χ w y| = 1) (hn : ∑ y, ν y = 1)
    (hzero : ∀ y, χ 0 y = 1) (hadd : ∀ z w y, χ (z+w) y = χ z y * χ w y)
    (hsign : ∀ j y, U (x j) y = σ j * χ (v j) (p y)) (hσ : ∀ j, |σ j| = 1)
    (hk : (Fintype.card J : ℝ) ≤ 2 * A * L)
    (hg : (regData J a (exp (-(δ * L))) r χ p ν U).Good (exp (-(δ * L))) h u x) :
    ∃ D : Finset (Finset J), Fourier.Relations a (exp (-(δ * L))) r (Transform.shift v) D ∧
      ∅ ∈ D ∧ (D.card : ℝ) ≤ L^(u+1) ∧ ∀ V ∈ D, V ≠ ∅ → h ≤ V.card := by
  let τ := exp (-(δ * L))
  let D := (regData J a τ r χ p ν U).A τ x
  have hv (V : Finset J) : ∃ c : ℝ, |c| = 1 ∧
      ∀ y, ∏ j ∈ V, U (x j) y = c * χ (Transform.shift v V) (p y) := by
    refine ⟨∏ j ∈ V, σ j, by simp [Finset.abs_prod, hσ], ?_⟩
    exact Transform.support_sign p χ (fun j => U (x j)) v σ hsign hzero hadd V
  have hd := reg_relations a τ r χ p ν U hχ hn b.threshold x (Transform.shift v) hv
  refine ⟨insert ∅ D, ?_, family_bound D h hg.2 hg.1 hk b.poly⟩
  exact fun V hV z hz w hw he => mem_insert_of_mem (hd V hV z hz w hw he)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mark_ready (a : I → Z → ℝ) (χ : Z → F → ℝ) (p : Y → F) (ν : H → Y → ℝ)
    (U : X → Y → ℝ) (f : (J → X) → (H → Y) → ℝ) (T : Finset J) (x : J → X)
    (hk : (Fintype.card J : ℝ) ≤ 2 * A * L)
    (hg : (markData a (exp (-(δ * L))) r χ p ν U f T).Good (exp (-(δ * L))) h u x) :
    ∃ E : Finset (Finset J), Fourier.MarkedRelations a (exp (-(δ * L))) r
      (Transform.mcoeff ν p χ (fun j => U (x j)) (f x)) T E ∧
      ∅ ∈ E ∧ (E.card : ℝ) ≤ L^(u+1) ∧ ∀ V ∈ E, V ≠ ∅ → h ≤ V.card := by
  let τ := exp (-(δ * L))
  let E := (markData a τ r χ p ν U f T).A τ x
  have he := mark_relations a τ r χ p ν U f T x
  refine ⟨insert ∅ E, ?_, family_bound E h hg.2 hg.1 hk b.poly⟩
  exact fun B hB z hz hm => mem_insert_of_mem (he B hB z hz hm)
end Budget
end
end Bounty.Regular82.Support82
end SourceSupport82Ready
section SourceConvexTrialSupport
namespace Bounty.Regular82.MarkedQC
open Real Transform Support82
open scoped Classical
noncomputable section
variable {I J Λ X Y Z F : Type} [Fintype I] [Fintype J] [Fintype Λ] [Fintype Z]
  [AddCommGroup Z] [Fintype Y]
  {A ξ δ L η ρ : ℝ} {m u r l : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mark_ready_dec {H : Type} [Fintype H] [e : DecidableEq H]
    (hb : Budget A ξ δ L m u r)
    (a : I → Z → ℝ) (χ : Z → F → ℝ) (p : Y → F) (ν : H → Y → ℝ)
    (U : X → Y → ℝ) (f : (J → X) → (H → Y) → ℝ) (T : Finset J) (x : J → X)
    (hk : (Fintype.card J : ℝ) ≤ 2 * A * L)
    (hg : (Spectrum.markData a (exp (-(δ * L))) r χ p ν U f T).Good (exp (-(δ * L))) l u x) :
    ∃ E : Finset (Finset J), Fourier.MarkedRelations a (exp (-(δ * L))) r
      (mcoeff ν p χ (fun j => U (x j)) (f x)) T E ∧
      ∅ ∈ E ∧ (E.card : ℝ) ≤ L^(u+1) ∧ ∀ V ∈ E, V ≠ ∅ → l ≤ V.card := by
  have he : e = Classical.typeDecidableEq H := Subsingleton.elim _ _
  subst e
  exact hb.mark_ready a χ p ν U f T x hk hg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem suite_regular (hb : Budget A ξ δ L m u r)
    (ν : I → Y → ℝ) (p : Y → F) (χ : Z → F → ℝ) (U : X → Y → ℝ)
    (i₀ : I) (tests : Λ → Query J I X Y) (x : J → X) (a : J → Z) (σ : J → ℝ)
    (hn : ∀ i, ∑ y, ν i y = 1) (hχ : ∀ w y, |χ w y| = 1)
    (hz : ∀ y, χ 0 y = 1) (hadd : ∀ z w y, χ (z+w) y = χ z y * χ w y)
    (he : ∀ j y, U (x j) y = σ j * χ (a j) (p y)) (hσ : ∀ j, |σ j| = 1)
    (hk : (Fintype.card J : ℝ) ≤ 2 * A * L)
    (hg : (suite (spectrum ν p χ) χ p ν U i₀ tests (exp (-(δ * L))) r l u η ρ L).good x)
    (k : Λ) :
    let d := tests k
    let b := spectrum (d.regLaw ν) p χ
    ∃ D : Finset (Finset J), Fourier.Relations b (exp (-(δ * L))) r (shift a) D ∧
      ∅ ∈ D ∧ (D.card : ℝ) ≤ L^(u+1) ∧ ∀ V ∈ D, V ≠ ∅ → l ≤ V.card := by
  let d := tests k
  let b := spectrum ν p χ
  let ι : d.Rest → I := fun i => d.split (.inl i)
  have hr := (suite_good.mp hg).1
  obtain ⟨D, hD, hD₀, hDc, hDg⟩ :=
    hb.reg_ready (h := l) b χ p (ν i₀) U x a σ hχ (hn i₀) hz hadd he hσ hk hr
  have hrd := relations_reindex (r := r) b ι (exp (-(δ*L))) (shift a) D hD
  have hbi : b ∘ ι = spectrum (d.regLaw ν) p χ := rfl
  rw [hbi] at hrd
  exact ⟨D, hrd, hD₀, hDc, hDg⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem suite_marked (hb : Budget A ξ δ L m u r)
    (ν : I → Y → ℝ) (p : Y → F) (χ : Z → F → ℝ) (U : X → Y → ℝ)
    (i₀ : I) (tests : Λ → Query J I X Y) (x : J → X)
    (hk : (Fintype.card J : ℝ) ≤ 2 * A * L)
    (hg : (suite (spectrum ν p χ) χ p ν U i₀ tests (exp (-(δ * L))) r l u η ρ L).good x)
    (k : Λ) :
    let d := tests k
    let b := spectrum (d.regLaw ν) p χ
    ∃ E : Finset (Finset J), Fourier.MarkedRelations b (exp (-(δ * L))) r
        (mcoeff (fun i : ↥d.idx => ν i.val) p χ (fun j => U (x j)) (d.f x)) d.T E ∧
      ∅ ∈ E ∧ (E.card : ℝ) ≤ L^(u+1) ∧ ∀ V ∈ E, V ≠ ∅ → l ≤ V.card := by
  let d := tests k
  let b := spectrum ν p χ
  let ι : d.Rest → I := fun i => d.split (.inl i)
  have hm := (suite_good.mp hg).2.1 k
  obtain ⟨E, hE, hE₀, hEc, hEg⟩ :=
    mark_ready_dec (l := l) hb b χ p (fun i : ↥d.idx => ν i.val) U d.f d.T x hk hm
  have hre := marked_reindex (r := r) b ι (exp (-(δ*L)))
    (mcoeff (fun i : ↥d.idx => ν i.val) p χ (fun j => U (x j)) (d.f x)) d.T E hE
  have hbi : b ∘ ι = spectrum (d.regLaw ν) p χ := rfl
  rw [hbi] at hre
  exact ⟨E, hre, hE₀, hEc, hEg⟩
end
end Bounty.Regular82.MarkedQC
end SourceConvexTrialSupport
section SourceConvexTrialFar
namespace Bounty.Regular82.MarkedQC
open Real Transform Scale
open scoped Classical
noncomputable section
variable {I J Λ X Y Z F : Type} [Fintype I] [Fintype J] [Fintype Λ] [Fintype Z]
  [AddCommGroup Z] [Fintype Y] [Fintype X]
  {A δ α B W L η ρ : ℝ} {g u v N r l : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem suite_far (hw : ScaleCB.Ready A δ α B W η L g v N)
    (ν : I → Y → ℝ) (p : Y → F) (χ : Z → F → ℝ) (U : X → Y → ℝ)
    (i₀ : I) (tests : Λ → Query J I X Y) (x : J → X)
    (ht : Fintype.card I = senders L)
    (hρ : ∀ y : ℝ, |y - (senders L:ℝ)/2| ≤ 3 * tol A L →
      |2 * (y / (senders L:ℝ)) - 1| ≤ ρ)
    (hg : (suite (spectrum ν p χ) χ p ν U i₀ tests (exp (-(δ * L))) r l u η ρ L).good x)
    (k : Λ) (h : J → ℕ) (hwnd : ∀ j, |(h j:ℝ) - (senders L:ℝ)/2| ≤ 3 * tol A L)
    (θ : J → ℝ) (hθ : ∀ j, |θ j| ≤ π/2) (hS : η*L ≤ ∑ j, θ j ^ 2)
    (i : (tests k).Rest) (z : Z) :
    ‖regular ((tests k).regLaw ν) p χ (fun j => U (x j)) i z
        (Arc.bf (ScaleCB.tilt L h) θ) (Arc.cf (ScaleCB.tilt L h) θ)‖ ≤
      exp (-(log L)^27) := by
  have hh (j : J) : h j ≤ Fintype.card I := by
    rw [ht]
    obtain ⟨_, hq, hc, _⟩ := hw.rows (h j) (hwnd j)
    have hm := mul_le_mul_of_nonneg_right (hq.trans (show (3:ℝ)/4 ≤ 1 by norm_num))
      (Nat.cast_nonneg (α := ℝ) (senders L))
    rw [hc, one_mul] at hm
    exact_mod_cast hm
  have ht' (j : J) : |2 * (h j / (Fintype.card I:ℝ)) - 1| ≤ ρ := by
    rw [ht]
    exact hρ _ (hwnd j)
  have hbound := (tests k).reg_far ν p χ U x h (suite_good.mp hg).2.2 hh ht' θ hθ hS i z
  rw [ht] at hbound
  exact hbound
end
end Bounty.Regular82.MarkedQC
end SourceConvexTrialFar
section SourceConvexApplied
namespace Bounty.Regular82.MarkedQC
open Real Transform Scale
open scoped Classical
noncomputable section
variable {I J Λ X Y Z F : Type} [Fintype I] [Fintype J] [Fintype Λ] [Fintype Z]
  [AddCommGroup Z] [Fintype Y] [Fintype X] [AddCommMonoid F]
  {A ξ δ α B W L η ρ : ℝ} {g m u N : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem suite_estimate
    (hw : ScaleCB.Ready A δ α B W η L g (u+1) N)
    (hb : Support82.Budget A ξ δ L m u ⌊α * L⌋₊)
    (ν : I → Y → ℝ) (p : Y → F) (χ : Z → F → ℝ) (U : X → Y → ℝ)
    (i₀ : I) (tests : Λ → Query J I X Y) (x : J → X) (a : J → Z) (σ : J → ℝ)
    (h : J → ℕ) (s : F) (Q : ℝ) (hQ : 0 < Q)
    (hP : exp (-√L) ≤ Q * Fourier.mass (Spectrum.joint ν) (total p) s)
    (horth : ∀ y, ∑ z, χ z s * χ z y = if y = s then Q else 0)
    (hν : ∀ i y, 0 ≤ ν i y) (hn : ∀ i, ∑ y, ν i y = 1)
    (hχ : ∀ z y, |χ z y| = 1)
    (hz : ∀ z, χ z 0 = 1) (hadd : ∀ z x y, χ z (x+y) = χ z x * χ z y)
    (hz' : ∀ y, χ 0 y = 1) (hadd' : ∀ z w y, χ (z+w) y = χ z y * χ w y)
    (hbin : ∀ z : Z, z + z = 0)
    (he : ∀ j y, U (x j) y = σ j * χ (a j) (p y)) (hσ : ∀ j, |σ j| = 1)
    (hvs : ∀ j, χ (a j) s = 1)
    (hsp : ∀ i, ∑ z, |spectrum ν p χ i z| ^ g ≤ exp (δ*L/100))
    (hk : (Fintype.card J:ℝ) ≤ 2*A*L) (hzs : (Fintype.card Z:ℝ) ≤ exp (B*L))
    (ht : Fintype.card I = senders L)
    (hh : ∀ j, Even (h j)) (hwnd : ∀ j, |(h j:ℝ) - (senders L:ℝ)/2| ≤ 3 * tol A L)
    (hρ : ∀ y : ℝ, |y - (senders L:ℝ)/2| ≤ 3 * tol A L →
      |2 * (y / (senders L:ℝ)) - 1| ≤ ρ)
    (hg : (suite (spectrum ν p χ) χ p ν U i₀ tests (exp (-(δ * L))) ⌊α * L⌋₊
      (CBS.cutoff A L) u η ρ L).good x)
    (μ : Selection.Law (I → Y)) (hμ : μ.wt = Fourier.prior (Spectrum.joint ν) (total p) s)
    (k : Λ) : Estimate μ x (fun j => U (x j)) h (1/L^N) (tests k) := by
  let d := tests k
  obtain ⟨D, hd, hD, hd', hgd⟩ :=
    suite_regular hb ν p χ U i₀ tests x a σ hn hχ hz' hadd' he hσ hk hg k
  obtain ⟨E, hm, hE, he', hge⟩ := suite_marked hb ν p χ U i₀ tests x hk hg k
  have hfar := suite_far hw ν p χ U i₀ tests x ht hρ hg k h hwnd
  have htot := ht.symm.trans d.split_size.symm
  rw [← mass_relabel d.split ν p s] at hP
  have hraw := hw.numerator hb (d.regLaw ν) (d.markLaw ν) p χ (fun j => U (x j)) (d.f x)
    a σ h s Q hQ hP horth (fun i => hν i.val) (fun i => hn i.val)
    (fun i => hν i.val) (fun i => hn i.val) hχ hz hadd hz' hadd' hbin he hσ hvs
    (d.hf x) (d.reg_moment ν p χ hsp) d.T d.hT D E hD hE hd hm hgd hge hd' he'
    hk hzs htot d.arity hh hwnd hfar
  rw [← ht] at hraw
  exact query_estimate μ x (fun j => U (x j)) h (1/L^N) d ν p s hμ hraw
end
end Bounty.Regular82.MarkedQC
end SourceConvexApplied
section SourceMomentGraph
namespace Bounty.Regular82
namespace Moment
open Finset Selection
open scoped Classical
noncomputable section
variable {V I J F : Type} [Fintype V] [Fintype I] [Fintype J] [AddCommMonoid F]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def reference (A : Bool → V → V → ZMod 2) (o : J → Bool) (x : J → V)
    (j : J) (v : V) : ℝ := -Pool.sign (A (o j)) (x j) v
omit [Fintype V] [Fintype J] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reference_one (A : Bool → V → V → ZMod 2) (o : J → Bool) (x : J → V)
    (j : J) (v : V) : reference A o x j v = 1 ↔ A (o j) (x j) v ≠ 0 := by
  by_cases h : A (o j) (x j) v = 0 <;> norm_num [reference, Pool.sign, h]
omit [Fintype V] [Fintype J] [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reference_sign (A : Bool → V → V → ZMod 2) (o : J → Bool) (x : J → V)
    (y : I → V) (i : I) (j : J) :
    signOf (Post.bit A o x y i j) = -reference A o x j (y i) := by
  by_cases h : A (o j) (x j) (y i) = 0 <;>
    norm_num [signOf,Post.bit,reference,Pool.sign,h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estimates_of_tests (G : SimpleGraph V) (A : Bool → V → V → ZMod 2)
    (o : J → Bool) (bank : V → Prop) (μ : Law (I → V)) (x : J → V) (e : J → V → ℝ)
    {δ ε σ : ℝ} (hx : Function.Injective x) (hev : Parity.ok G x)
    (ha : ∀ j, |(Parity.deg G x j : ℝ) - (Fintype.card J : ℝ)/2| ≤ δ)
    (hd : 1 + δ < (Fintype.card I : ℝ)/2)
    (he : ∀ j v, e j v = 1 ↔ A (o j) (x j) v ≠ 0)
    (hs : Signs μ (Post.bit A o x) σ)
    (hcb : ∀ τ : Test I J, Transform.Estimate μ x e (Post.req G x (Fintype.card I))
      ε (query G A o bank τ)) :
    Post.Estimates G A o x μ bank ε ε σ := by
  let a := fun j => degIn G (Set.range x) (x j)
  have ha' (j : J) : |(a j:ℝ) - (Fintype.card J : ℝ)/2| ≤ δ := by
    unfold a
    rw [Post.degree G hx]
    exact ha j
  have he' (j : J) : Even (a j) := by
    unfold a
    rw [Post.degree G hx]
    exact hev j
  have hh (j : J) : 0 < Post.req G x (Fintype.card I) j :=
    (demand_window (Fintype.card I) a he' ha' hd j).2.1
  obtain ⟨hm,hn⟩ := tests_to_inversion G A o bank μ x e _ he hh hcb
  exact ⟨hs,hm,hn⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem estimates_of_splits (G : SimpleGraph V) (A : Bool → V → V → ZMod 2)
    (o : J → Bool) (bank : V → Prop) (μ : Law (I → V)) (x : J → V)
    (ν : I → V → ℝ) (p : V → F) (s : F) {δ ε σ : ℝ}
    (hx : Function.Injective x) (hev : Parity.ok G x)
    (ha : ∀ j, |(Parity.deg G x j : ℝ) - (Fintype.card J : ℝ)/2| ≤ δ)
    (hd : 1 + δ < (Fintype.card I : ℝ)/2)
    (hs : Signs μ (Post.bit A o x) σ)
    (hμ : μ.wt = Fourier.prior (Spectrum.joint ν) (Transform.total p) s)
    (hraw : ∀ τ : Test I J, let q := query G A o bank τ
      let t := Fintype.card I
      let h := Post.req G x t
      Transform.RawBound q.split ν p s (reference A o x) t h q.T (q.f x) (scale t h) ε) :
    Post.Estimates G A o x μ bank ε ε σ := by
  apply estimates_of_tests G A o bank μ x (reference A o x) hx hev ha hd
    (reference_one A o x) hs
  intro τ
  exact Transform.query_estimate μ x _ _ _ (query G A o bank τ) ν p s hμ (hraw τ)
end
end Moment
end Bounty.Regular82
end SourceMomentGraph
section SourceTraceTune
namespace Bounty.Regular82.Trace
noncomputable section
open Real
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Room (n u w : ℕ) (ρ σ ε δ : ℝ) : Prop :=
  (n : ℝ) ^ (1 - σ) ≤ ρ ^ u * w ∧
    (u : ℝ) + 2 ^ u * (n : ℝ) ^ (1 / 8 : ℝ) +
      2 ^ u * (5 * ((ε/δ)^2 * w)) < ρ ^ u * w
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cost (u : ℕ) : ℝ := 2 * 2 ^ u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure TuningA (size₀ rank ε₀ η₀ l γ thin₀ op₀ err₀ : ℝ) : Prop where
  size : 0 < size₀
  norm : 0 ≤ ε₀
  edit : 0 ≤ η₀
  cap : 0 ≤ l
  tolerance : 0 < γ
  thin : 1 ≤ thin₀
  op : 0 ≤ op₀
  err : 0 < err₀
  trim : 2 * η₀ ≤ err₀
  fraction : exp (l * (2 * rank * log 2)) * exp (1 / γ) ≤ thin₀
  variance : thin₀ ≤ γ * size₀
  reference : ε₀ * √(2 * thin₀) ≤ op₀
  monotone : ε₀ ≤ op₀
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure TuningB (n u : ℕ) (ρ σ size₀ γ thin op err d size K ε δ η : ℝ) : Prop where
  rho : 0 ≤ ρ
  rho' : ρ ≤ 1
  positive : 0 < d
  cells : ∀ w : ℕ, size₀ ≤ 2 * (w : ℝ) → Room n u w ρ σ op d
  flat : 2 ^ u * d ≤ 1/2
  first : (2 ^ u * d) * cost u ≤ γ
  second : (2 ^ u * d)^2 * (cost u)^3 ≤ γ
  retained : size * (thin * cost u) ≤ size₀
  density : exp (1 / γ) * cost u ≤ K
  reference : op * cost u ≤ ε
  words : 4 * (2 ^ u * d) ≤ δ
  edits : 100 * (((u:ℝ) + 1) * err) ≤ η
end
end Bounty.Regular82.Trace
end SourceTraceTune
section SourceTraceNumbers
namespace Bounty.Regular82.Trace
noncomputable section
open Real
open scoped Classical
variable {n u : ℕ} {ρ σ size₀ γ thin op err d size K ε δ η : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_pos (u : ℕ) : 0 < cost u := by unfold cost; positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem TuningB.size_bound (h : TuningB n u ρ σ size₀ γ thin op err d size K ε δ η)
    (ht : 1 ≤ thin) {b c : ℝ} (hab : size₀ ≤ thin * b)
    (hbc : b ≤ cost u * c) : size ≤ c := by
  have hthin : 0 < thin := by linarith
  apply le_of_mul_le_mul_right _ (mul_pos hthin (cost_pos u))
  refine h.retained.trans (hab.trans ?_)
  exact (mul_le_mul_of_nonneg_left hbc hthin.le).trans_eq (by ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem TuningB.density_bound (h : TuningB n u ρ σ size₀ γ thin op err d size K ε δ η)
    {a b c : ℝ} (hc : 0 ≤ c) (hab : a ≤ b * exp (1/γ))
    (hbc : b ≤ cost u * c) : a ≤ K * c := by
  exact hab.trans ((mul_le_mul_of_nonneg_right hbc (exp_pos _).le).trans
    ((le_of_eq (by ring : cost u * c * exp (1/γ) = exp (1/γ) * cost u * c)).trans
      (mul_le_mul_of_nonneg_right h.density hc)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trace_card (I W R : Type) [Fintype I] [DecidableEq I] [Fintype W] [Fintype R]
    [Nonempty W] (e : (I → Bool) ≃ W × R) :
    2 * (Fintype.card (W × R) : ℝ) = cost (Fintype.card I) ∧
    2 * (Fintype.card R : ℝ) ≤ cost (Fintype.card I) := by
  have h₁ : 2 * (Fintype.card (W × R) : ℝ) = cost (Fintype.card I) := by
    rw [← Fintype.card_congr e]
    simp [cost]
  refine ⟨h₁,?_⟩
  rw [← h₁, Fintype.card_prod, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast Fintype.card_pos))
    (by norm_num)
end
end Bounty.Regular82.Trace
end SourceTraceNumbers
section SourceTracePosterior
namespace Bounty.Regular82.Trace
noncomputable section
open Finset
open scoped Classical
variable {X Y Z W R : Type} [Fintype R] [DecidableEq R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem select_fiber [Nonempty R] (s : Finset X) (f : X → R) (u : Finset R)
    (loss : X → ℝ) (h₀ : ∀ x ∈ s, 0 ≤ loss x) {α η : ℝ} (hη : 0 ≤ η)
    (hl : ∀ r, α * s.card ≤ ((s.filter fun x => f x = r).card : ℝ) * Fintype.card R)
    (h : (∑ x ∈ s, loss x) * (Fintype.card R : ℝ) < η * (u.card * (α * s.card))) :
    ∃ r ∈ u, (∑ x ∈ s with f x = r, loss x) <
      η * (s.filter fun x => f x = r).card := by
  by_contra! hn
  apply h.not_ge
  calc
    _ = ∑ _r ∈ u, η * (α * s.card) := by simp; ring
    _ ≤ ∑ r ∈ u, ((∑ x ∈ s with f x = r, loss x) * Fintype.card R) := by
      apply sum_le_sum
      intro r hr
      refine (mul_le_mul_of_nonneg_left (hl r) hη).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hn r hr) (Nat.cast_nonneg _)
    _ ≤ ∑ r, ((∑ x ∈ s with f x = r, loss x) * Fintype.card R) := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro r _ _
      exact mul_nonneg (sum_nonneg fun x hx => h₀ x (mem_filter.mp hx).1) (Nat.cast_nonneg _)
    _ = _ := by rw [← sum_mul, sum_fiberwise]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def triple (f : X → R) (g : Y → R) (h : Z → R) (p : X × Y × Z) : R × R × R :=
  (f p.1, g p.2.1, h p.2.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem triple_filter (s : Finset X) (t : Finset Y) (u : Finset Z)
    (f : X → R) (g : Y → R) (h : Z → R) (r : R × R × R) :
    (s ×ˢ t ×ˢ u).filter (fun x => triple f g h x = r) =
      (s.filter fun x => f x = r.1) ×ˢ (t.filter fun y => g y = r.2.1) ×ˢ
        (u.filter fun z => h z = r.2.2) := by
  ext p
  simp only [mem_filter, mem_product, triple, Prod.ext_iff]
  tauto
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem triple_lower {s : Finset X} {t : Finset Y} {u : Finset Z}
    {f : X → R} {g : Y → R} {h : Z → R} {δ : ℝ} (hd : δ ≤ 1)
    (hf : Flat s f δ) (hg : Flat t g δ) (hh : Flat u h δ) (r : R × R × R) :
    (1 - δ) ^ 3 * (s ×ˢ t ×ˢ u).card ≤
      (((s ×ˢ t ×ˢ u).filter (fun x => triple f g h x = r)).card : ℝ) *
        Fintype.card (R × R × R) := by
  have hp := sub_nonneg.mpr hd
  have H := mul_le_mul (hf.lower r.1)
    (mul_le_mul (hg.lower r.2.1) (hh.lower r.2.2) (by positivity) (by positivity))
    (by positivity) (by positivity)
  rw [triple_filter]
  simp only [card_product, Fintype.card_prod, Nat.cast_mul]
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem uniform_triple (s : Finset X) (t : Finset Y) (u : Finset Z)
    (f : X → R) (g : Y → R) (h : Z → R) (r : R × R × R) (p : X × Y × Z) :
    uniform ((s ×ˢ t ×ˢ u).filter fun x => triple f g h x = r) p =
      uniform (s.filter fun x => f x = r.1) p.1 *
      uniform (t.filter fun y => g y = r.2.1) p.2.1 *
      uniform (u.filter fun z => h z = r.2.2) p.2.2 := by
  rw [triple_filter]
  simp only [uniform, card_product, mem_product, Nat.cast_mul, mul_inv]
  split_ifs <;> try ring
  all_goals tauto
variable [Fintype W] [DecidableEq W] [Nonempty W]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose [Nonempty R] (s : Finset X) (t : Finset Y) (u : Finset Z)
    (f : X → W × R) (g : Y → W × R) (h : Z → W × R)
    {δ η : ℝ} (hd : 0 ≤ δ) (he : δ ≤ 1/2) (hη : 0 ≤ η)
    (hf : Flat s f δ) (hg : Flat t g δ) (hh : Flat u h δ)
    (good : Finset (R × R × R)) (loss : X × Y × Z → ℝ)
    (h₀ : ∀ x ∈ s ×ˢ t ×ˢ u, 0 ≤ loss x)
    (h₁ : (∑ x ∈ s ×ˢ t ×ˢ u, loss x) * (Fintype.card (R × R × R) : ℝ) <
      η * (good.card * ((1 - δ) ^ 3 * (s ×ˢ t ×ˢ u).card))) :
    ∃ r ∈ good,
      Flat (fiber u h r.2.2) (fun z => (h z).1) (4 * δ) ∧
      (∑ p ∈ fiber s f r.1 ×ˢ fiber t g r.2.1 ×ˢ fiber u h r.2.2, loss p) <
        η * (fiber s f r.1 ×ˢ fiber t g r.2.1 ×ˢ fiber u h r.2.2).card := by
  obtain ⟨r,hr,hm⟩ := select_fiber _ _ good loss h₀ hη
    (triple_lower (by linarith : δ ≤ 1) hf.marginal hg.marginal hh.marginal) h₁
  rw [triple_filter] at hm
  exact ⟨r,hr,hh.conditional hd he r.2.2,hm⟩
end
end Bounty.Regular82.Trace
end SourceTracePosterior
section SourceTraceQuant
namespace Bounty.Regular82.Trace
noncomputable section
open Finset
open scoped Classical
variable {X R W : Type} [Fintype R] [Fintype W] [Nonempty W]
    [DecidableEq W] [DecidableEq R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fiber_bounds {s : Finset X} {f : X → W × R} {δ : ℝ}
    (hs : s.Nonempty) (h : Flat s f δ) (hd : δ ≤ 1/2) (r : R) :
    fiber s f r ⊆ s ∧ (fiber s f r).Nonempty ∧
      (s.card : ℝ) ≤ (2 * Fintype.card R) * (fiber s f r).card := by
  refine ⟨filter_subset _ _, h.marginal.nonempty hs (by linarith) r, ?_⟩
  have h₁ : (1 - δ) * s.card ≤ ((fiber s f r).card : ℝ) * Fintype.card R :=
    h.marginal.lower r
  linarith [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) s.card)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem word_fiber_bounds {s : Finset X} {f : X → W × R} {δ : ℝ}
    (hs : s.Nonempty) (h : Flat s f δ) (hd : δ ≤ 1/2) (r : R) (w : W) :
    ((fiber s f r).filter (fun x => (f x).1 = w)).Nonempty ∧
      (s.card : ℝ) ≤ (2 * Fintype.card (W × R)) *
        ((fiber s f r).filter (fun x => (f x).1 = w)).card := by
  rw [fiber_pair]
  refine ⟨h.nonempty hs (by linarith) (w,r),?_⟩
  linarith [h.lower (w,r),mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) s.card)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem select_budget {ε D δ M A L : ℝ} (he : 0 < ε) (hd : δ ≤ 1/2)
    (hm : 0 < M) (ho : 0 < D) (ha : D / 2 ≤ A) (hl : L ≤ 6 * ε * M) :
    L * D < (100 * ε) * (A * ((1 - δ) ^ 3 * M)) := by
  have h₁ : (1/2 : ℝ)^3 ≤ (1-δ)^3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) _
  calc
    _ ≤ 6 * ε * M * D := mul_le_mul_of_nonneg_right hl ho.le
    _ < 100 * ε * (D / 2 * ((1/2)^3 * M)) := by
      linarith only [mul_pos (mul_pos he hm) ho]
    _ ≤ _ := by gcongr <;> linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem variance_budget {s t u δ p v d γ : ℝ} (ht : 0 < t) (hs : 0 ≤ s)
    (hu : 0 ≤ u) (hδ : 0 ≤ δ) (hd : 0 ≤ d) (hc : s ≤ d * t)
    (hv : v ≤ 2 * γ) (h₁ : (u * δ) * d ≤ γ) (h₂ : (u * δ)^2 * d^3 ≤ γ)
    (hp : p ≤ 2 * (t * v + u * (δ * s)) + 2 * (u^2 * ((δ * s)^2 * s) / t^2)) :
    p ≤ 8 * γ * t := by
  have h₃ : u * (δ * s) ≤ γ * t := calc
    _ ≤ u * (δ * (d * t)) := by gcongr
    _ = (u * δ) * d * t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₁ ht.le
  have h₄ : u^2 * ((δ * s)^2 * s) / t^2 ≤ γ * t := by
    rw [div_le_iff₀ (by positivity : 0 < t^2)]
    calc
      _ ≤ u^2 * ((δ * (d*t))^2 * (d*t)) := by gcongr
      _ = (u * δ)^2 * d^3 * (t * t^2) := by ring
      _ ≤ γ * (t * t^2) := mul_le_mul_of_nonneg_right h₂ (by positivity)
      _ = _ := by ring
  linarith only [hp,h₃,h₄,mul_le_mul_of_nonneg_left hv ht.le]
end
end Bounty.Regular82.Trace
end SourceTraceQuant
section SourceTraceRetained
namespace Bounty.Regular82.Trace
noncomputable section
open Finset
open scoped Classical
variable {V I W R : Type} [Fintype I] [DecidableEq I] [Fintype W] [Fintype R]
  [Nonempty W] [DecidableEq W] [DecidableEq R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Retained (s t : Finset V) (u : ℕ) : Prop where
  sub : t ⊆ s
  pos : t.Nonempty
  bound : (s.card : ℝ) ≤ cost u * t.card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem retained {s : Finset V} {f : V → W × R} {δ : ℝ}
    (e : (I → Bool) ≃ W × R) (hs : s.Nonempty) (h : Flat s f δ) (hd : δ ≤ 1/2) (r : R) :
    Retained s (fiber s f r) (Fintype.card I) := by
  obtain ⟨ht,hp,hc⟩ := fiber_bounds hs h hd r
  exact ⟨ht,hp,hc.trans (mul_le_mul_of_nonneg_right
    (trace_card I W R e).2 (Nat.cast_nonneg _))⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem retained_word {s : Finset V} {f : V → W × R} {δ : ℝ}
    (e : (I → Bool) ≃ W × R) (hs : s.Nonempty) (h : Flat s f δ) (hd : δ ≤ 1/2)
    (r : R) (w : W) :
    Retained s ((fiber s f r).filter fun x => (f x).1 = w) (Fintype.card I) := by
  obtain ⟨hp,hc⟩ := word_fiber_bounds hs h hd r w
  rw [(trace_card I W R e).1] at hc
  exact ⟨(filter_subset _ _).trans (filter_subset _ _),hp,hc⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Flat.mono {s : Finset V} {f : V → W} {δ η : ℝ} (h : Flat s f δ) (he : δ ≤ η) :
    Flat s f η := fun w => (h w).trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conditional_error {s : Finset V} {g : V → I → Bool} {G : SimpleGraph V}
    (e : (I → Bool) ≃ W × R) (r : R) {δ p v γ : ℝ} (hd : 0 < δ)
    (hv : ∑ x ∈ s, squareError (edge G) s p x = s.card * v)
    (hb : v ≤ 2 * γ)
    (h₁ : ∀ J : Finset I, J.Nonempty →
      |corr s g (fun x => squareError (edge G) s p x - v) J| ≤ δ * s.card)
    (h₂ : ∀ J : Finset I, J.Nonempty →
      ∑ x ∈ s, (corr s g (centered (edge G) s x) J)^2 ≤ (δ * s.card)^2 * s.card)
    (ha : (2 ^ Fintype.card I * δ) * cost (Fintype.card I) ≤ γ)
    (hc : (2 ^ Fintype.card I * δ)^2 * (cost (Fintype.card I))^3 ≤ γ)
    (ht : Retained s (fiber s (fun x => e (g x)) r) (Fintype.card I)) :
    let t := fiber s (fun x => e (g x)) r
    (∑ x ∈ t, squareError (edge G) t p x) ≤ 8 * γ * t.card := by
  have hp : (0 : ℝ) < (fiber s (fun x => e (g x)) r).card := by
    exact_mod_cast ht.pos.card_pos
  apply variance_budget hp (Nat.cast_nonneg _) (by positivity) hd.le
    (cost_pos _).le ht.bound hb ha hc
  exact degree_restriction (by positivity) (by positivity) hv h₁ h₂
    (fun a => (e a).2 = r) ht.pos
end
end Bounty.Regular82.Trace
end SourceTraceRetained
section SourceTraceOperator
namespace Bounty.Regular82.Trace
noncomputable section
open Finset Real Function
open scoped Classical
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem operator_bound {s W : Finset V} {K : V → V → ℝ} {ε : ℝ}
    (h : Pool.NormLE s W K ε) {g : V → ℝ} (hg : ∀ y ∈ s, |g y| ≤ 1) :
    ∑ x ∈ W, (∑ y ∈ s, g y * K y x)^2 ≤ ε^2 * (s.card : ℝ)^2 * W.card := by
  let d (x : V) := ∑ y ∈ s, g y * K y x
  let a := ∑ x ∈ W, (d x)^2
  have ha : 0 ≤ a := sum_nonneg fun _ _ => sq_nonneg _
  have hh := h g d
  rw [Set.ncard_coe_finset,Set.ncard_coe_finset,Finset.toFinset_coe,Finset.toFinset_coe,
    sum_comm] at hh
  have he : (∑ x ∈ W, ∑ y ∈ s, g y * K y x * d x) = a := by
    unfold a
    exact sum_congr rfl fun x _ => by rw [← sum_mul, sq]
  rw [he] at hh
  have hs : (∑ y ∈ s, g y^2) ≤ (s.card : ℝ) := by
    calc
      _ ≤ ∑ _y ∈ s, (1:ℝ) := sum_le_sum fun y hy => by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hg y hy) 2
      _ = _ := by simp
  rcases ha.eq_or_lt with hz|hp
  · change a ≤ _
    rw [← hz]
    positivity
  have hh' := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Real.sq_sqrt ha] at hh'
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = a^2 := (sq a).symm
    _ ≤ _ := hh'
    _ ≤ ε ^ 2 * ((s.card : ℝ) * W.card) * s.card * a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) ha
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def word (B : V → V → Bool) (e : I → V) (y : V) (i : I) : Bool := B y (e i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem corr_congr (s : Finset V) (B : V → V → Bool) (g : V → ℝ) (J : Finset I)
    {e e' : I → V} (he : ∀ i ∈ J, e i = e' i) :
    corr s (word B e) g J = corr s (word B e') g J := by
  apply sum_congr rfl
  intro y _
  congr 1
  exact prod_congr rfl fun i hi => by simp only [word, he i hi]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem corr_insert (s : Finset V) (B : V → V → Bool) (g : V → ℝ) (e : I → V)
    {a : I} {J : Finset I} (ha : a ∉ J) (x : V) :
    corr s (word B (update e a x)) g (insert a J) =
      ∑ y ∈ s, (g y * walsh J (word B e y)) * pm (B y x) := by
  have he (y : V) : walsh J (word B (update e a x) y) = walsh J (word B e y) := by
    apply prod_congr rfl
    intro i hi
    have h : i ≠ a := by rintro rfl; contradiction
    simp [word,h]
  apply sum_congr rfl
  intro y _
  have hw : walsh (insert a J) (word B (update e a x) y) =
      pm (B y x) * walsh J (word B e y) := by
    rw [← he y]
    simp [walsh,prod_insert ha,word]
  rw [hw]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem correlation_budget {Z : Type} {s W : Finset V} {B : V → V → Bool}
    {ε : ℝ} (h : Pool.NormLE s W (fun y x => pm (B y x)) ε)
    (t : Finset Z) {g : Z → V → ℝ} (hg : ∀ z ∈ t, ∀ y ∈ s, |g z y| ≤ 1)
    (e : I → V) {a : I} {J : Finset I} (ha : a ∉ J) :
    ∑ x ∈ W, ∑ z ∈ t, (corr s (word B (update e a x)) (g z) (insert a J)) ^ 2 ≤
      ε^2 * (s.card : ℝ)^2 * W.card * t.card := by
  rw [sum_comm]
  calc
    _ ≤ ∑ _z ∈ t, ε^2 * (s.card : ℝ)^2 * W.card := by
      apply sum_le_sum
      intro z hz
      simp_rw [corr_insert _ _ _ _ ha]
      apply operator_bound h
      intro y hy
      rw [abs_mul,walsh_abs,mul_one]
      exact hg z hz y hy
    _ = _ := by simp [mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bad_budget {X : Type} (s : Finset X) (g : X → ℝ) (hg : ∀ x, 0 ≤ g x)
    {α β : ℝ} (ha : 0 < α) (h : ∑ x ∈ s, g x ≤ α * β) :
    ((s.filter fun x => ¬g x ≤ α).card : ℝ) ≤ β := by
  apply le_of_mul_le_mul_left _ ha
  calc
    _ = ∑ _x ∈ s.filter (fun x => ¬g x ≤ α), α := by simp [mul_comm]
    _ ≤ ∑ x ∈ s.filter (fun x => ¬g x ≤ α), g x :=
      sum_le_sum fun x hx => le_of_not_ge (mem_filter.mp hx).2
    _ ≤ ∑ x ∈ s, g x := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => hg x)
    _ ≤ _ := h
end
end Bounty.Regular82.Trace
end SourceTraceOperator
section SourceTraceDesign
namespace Bounty.Regular82.Trace
noncomputable section
open Finset Bank
open scoped Classical
variable {V S T : Type} {q : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Stamp := State × Bool → Bool
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Index (q : ℕ) (S T : Type) := (Bool × Fin q) ⊕ (S × T × State × Bool)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Receipt (S T : Type) := Trials S T Stamp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pack (q : ℕ) (S T : Type) : (Index q S T → Bool) ≃ Bank.Word q × Receipt S T where
  toFun f := (fun b j => f (.inl (b,j)), fun s t u => f (.inr (s,t,u)))
  invFun p := Sum.elim (fun i => p.1 i.1 i.2) (fun i => p.2 i.1 i.2.1 i.2.2)
  left_inv f := by funext i; cases i <;> rfl
  right_inv p := by rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def atTrial (q : ℕ) (j : S → T) (r : Vertex S) : Index q S T := .inr (r.1,j r.1,r.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem atTrial_injective (q : ℕ) (j : S → T) : Function.Injective (atTrial q j) := by
  intro r s h
  simp only [atTrial,Sum.inr.injEq,Prod.mk.injEq] at h
  exact Prod.ext h.1 h.2.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def expandedAdj (D : Design q S) : Index q S T → Index q S T → Prop
  | .inr r, .inr s => D.edge (r.1,r.2.2) (s.1,s.2.2) = 1
  | _, _ => False
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def expanded (D : Design q S) (T : Type) : SimpleGraph (Index q S T) where
  Adj := expandedAdj D
  symm := by
    constructor
    intro r s h
    cases r <;> cases s <;> simp only [expandedAdj] at *
    all_goals first | contradiction | rwa [D.symm]
  loopless := by
    constructor
    intro r
    cases r <;> simp [expandedAdj,D.loopless]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pattern (z : ℤ) : Bool := decide (z = 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def target (q : ℕ) (S T : Type) (b : Bool) (_ : Bank.Word q) : Receipt S T :=
  fun _ _ u => pattern (side b u.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def sender (D : Design q S) (T : Type) (w : Bank.Word q) : Receipt S T :=
  fun s _ u => pattern (D.hit w (s,u))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def blank : Stamp := fun _ => false
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def encode (want : Bank.Word q → Receipt S T) :
    (Index q S T → Bool) ≃ Bank.Word q × Receipt S T :=
  (pack q S T).trans (recode blank want)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bits (A : V → V → ZMod 2) (y x : V) := decide (A y x ≠ 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def report (A : V → V → ZMod 2) (e : Index q S T → V)
    (want : Bank.Word q → Receipt S T) (y : V) : Bank.Word q × Receipt S T :=
  encode want (word (bits A) e y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def edited {I : Type} (G : SimpleGraph V) (A : V → V → ZMod 2) (e : I → V) (y : V) :=
  ∃ i, Pool.adj G y (e i) ≠ A y (e i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sign_bits (A : V → V → ZMod 2) (y x : V) : pm (bits A y x) = Pool.sign A y x := by
  by_cases h : A y x = 0 <;> simp [bits,pm,Pool.sign,h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem binary_edge (G : SimpleGraph V) (x y : V) {z : ℤ} (hz : Binary z)
    (h : G.Adj x y ↔ z = 1) : Assembly.edge G x y = z := by
  unfold Assembly.edge
  unfold Binary at hz
  by_cases hxy : G.Adj x y
  · simp [hxy,h.mp hxy]
  · rw [ite_eq_right hxy]; have := mt h.mpr hxy; omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem realization (G : SimpleGraph V) (A : V → V → ZMod 2) (e : Index q S T → V)
    (want : Bank.Word q → Receipt S T) (x : V) (h : ¬ edited G A e x)
    (s : S) (j : T) (hh : (report A e want x).2 s j = blank)
    (u : State × Bool) {z : ℤ} (hz : Binary z)
    (he : want (report A e want x).1 s j u = pattern z) :
    Assembly.edge G x (e (.inr (s,j,u))) = z := by
  have eq := (recode_hit blank want (pack q S T (word (bits A) e x)) s j).mp hh
  have hit : bits A x (e (.inr (s,j,u))) = pattern z := (congrFun eq u).trans he
  have hA : Pool.adj G x (e (.inr (s,j,u))) = A x (e (.inr (s,j,u))) :=
    Classical.byContradiction fun hn => h ⟨_,hn⟩
  apply binary_edge G _ _ hz
  unfold bits pattern at hit
  rw [← hA] at hit
  by_cases hxy : G.Adj x (e (.inr (s,j,u))) <;> simp_all [Pool.adj]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sites_of_hits (G : SimpleGraph V) (D : Design q S)
    (Q : Bool → Finset V) (P W : Finset V)
    (B : Bool → V → V → ZMod 2) (C : V → V → ZMod 2)
    (e : Index q S T ↪ V) (he : ∀ i, e i ∈ W)
    (hg : ∀ i j, (expanded D T).Adj i j ↔ G.Adj (e i) (e j))
    (r : Bool → Receipt S T) (v : Receipt S T)
    (hr : ∀ b x, x ∈ Q b → (report (B b) e (target q S T b) x).2 = r b)
    (hv : ∀ x ∈ P, (report C e (sender D T) x).2 = v)
    (h : Hits blank (r true,r false,v)) :
    ∃ a : Vertex S → V, Sites G D Q P W a (fun x => (report C e (sender D T) x).1)
      (fun b => edited G (B b) e) (edited G C e) := by
  unfold Hits at h
  choose j hj using h
  refine ⟨fun u => e (atTrial q j u), e.injective.comp (atTrial_injective q j),
    fun _ => he _,?_,?_,?_⟩
  · intro b x hx hn u
    have hb : r b u.1 (j u.1) = blank := by
      cases b
      · exact (hj u.1).2.1
      · exact (hj u.1).1
    exact realization G (B b) e (target q S T b) x hn u.1 (j u.1)
      (by rw [hr b x hx]; exact hb) u.2 (side_bounds b u.2.2) rfl
  · intro x hx hn u
    exact realization G C e (sender D T) x hn u.1 (j u.1)
      (by rw [hv x hx]; exact (hj u.1).2.2) u.2 (D.hit_binary _ u) rfl
  · intro u w
    exact binary_edge G _ _ (D.edge_binary u w) (hg _ _).symm
end
end Bounty.Regular82.Trace
end SourceTraceDesign
section SourceTraceEmbed
namespace Bounty.Regular82.Trace
noncomputable section
open Finset Function
open scoped Classical
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem avoid_many {L : Type} [Fintype L] (B : L → Finset V) {ε : ℝ}
    (hb : ∀ i, ((B i).card : ℝ) ≤ ε) :
    ((univ.biUnion B).card : ℝ) ≤ Fintype.card L * ε := by
  calc
    _ ≤ ∑ i, ((B i).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _i : L, ε := sum_le_sum fun i _ => hb i
    _ = _ := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def exceptions (G : SimpleGraph V) (R C : Finset V) (ρ : ℝ) : Finset V :=
  R.filter fun x => (degIn G C x : ℝ) < ρ * C.card ∨
    (C.card : ℝ) - degIn G C x < ρ * C.card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rich_exceptions {G : SimpleGraph V} {R C : Finset V} {ρ σ : ℝ}
    (h : Rich.IsRich G R ρ σ) (hC : C ⊆ R)
    (hc : (R.card : ℝ) ^ (1 - σ) ≤ C.card) :
    ((exceptions G R C ρ).card : ℝ) ≤ (R.card : ℝ) ^ (1 / 8 : ℝ) := by
  have he : ((exceptions G R C ρ : Finset V) : Set V) =
      {x | x ∈ (R : Set V) ∧ ((degIn G C x : ℝ) < ρ * C.card ∨
        (C.card : ℝ) - degIn G C x < ρ * C.card)} := by ext; simp [exceptions]
  have hr := h C (fun _ hx => hC hx) (by simpa using hc)
  rw [Set.ncard_coe_finset, Set.ncard_coe_finset, ← he, Set.ncard_coe_finset] at hr
  exact hr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem split_cell {G : SimpleGraph V} {R C : Finset V} {ρ : ℝ} {x : V}
    (hx : x ∈ R) (he : x ∉ exceptions G R C ρ) (b : Bool) :
    ρ * C.card ≤ ((C.filter fun y => (G.Adj x y ↔ b = true)).card : ℝ) := by
  have hd : degIn G C x = (C.filter (G.Adj x)).card := by
    rw [degIn, ← Set.ncard_coe_finset]
    congr 1
    ext y
    simp
  simp only [exceptions, mem_filter, hx, true_and, not_or, not_lt, hd] at he
  cases b with
  | true => simpa using he.1
  | false =>
    have hc : ((C.filter (G.Adj x)).card : ℝ) +
        (C.filter fun y => ¬ G.Adj x y).card = C.card := by
      exact_mod_cast card_filter_add_card_filter_not (s := C) (G.Adj x)
    simp only [Bool.false_eq_true, iff_false]
    linarith [he.2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cell (G : SimpleGraph V) (W : Finset V) (D : Finset I) (e : I → V) (p : I → Bool) :=
  W.filter fun y => ∀ i ∈ D, G.Adj (e i) y ↔ p i = true
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cell_update (G : SimpleGraph V) (W : Finset V) (D : Finset I)
    (e : I → V) (p : I → Bool) {a : I} (ha : a ∉ D) (x : V) :
    cell G W (insert a D) (update e a x) p =
      (cell G W D e p).filter (fun y => (G.Adj x y ↔ p a = true)) := by
  ext y
  have he : ∀ i ∈ D, update e a x i = e i := by
    intro i hi
    exact update_of_ne (by rintro rfl; contradiction) _ _
  simp only [cell,mem_filter,forall_mem_insert,update_self]
  constructor
  · rintro ⟨h,h₁,h₂⟩
    exact ⟨⟨h,fun i hi => by simpa [he i hi] using h₂ i hi⟩,h₁⟩
  · rintro ⟨⟨h,h₂⟩,h₁⟩
    exact ⟨h,h₁,fun i hi => by simpa [he i hi] using h₂ i hi⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Partial (G : SimpleGraph V) (H : SimpleGraph I) (W : Finset V) (D : Finset I)
    (e : I → V) : Prop :=
  (∀ i ∈ D, e i ∈ W) ∧ ∀ i ∈ D, ∀ j ∈ D, (e i = e j → i = j) ∧
    (H.Adj i j ↔ G.Adj (e i) (e j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem extend_partial {G : SimpleGraph V} {H : SimpleGraph I} {W : Finset V}
    {D : Finset I} {e : I → V} {a : I} {x : V} (he : Partial G H W D e)
    (ha : a ∉ D) (hx : x ∈ cell G W D e (fun i => decide (H.Adj i a)))
    (hf : x ∉ D.image e) :
    Partial G H W (insert a D) (update e a x) := by
  obtain ⟨hxW, hp⟩ := mem_filter.mp hx
  have hu : ∀ i ∈ D, update e a x i = e i :=
    fun i hi => update_of_ne (by rintro rfl; contradiction) _ _
  have hn : ∀ i ∈ D, e i ≠ x := fun i hi h => hf (mem_image.mpr ⟨i,hi,h⟩)
  simp only [decide_eq_true_eq] at hp
  constructor
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · simpa
    · rw [hu i hi]
      exact he.1 _ hi
  intro i hi j hj
  rcases mem_insert.mp hi with rfl|hiD <;> rcases mem_insert.mp hj with rfl|hjD
  · simp
  · rw [update_self, hu j hjD]
    exact ⟨fun h => ((hn j hjD) h.symm).elim, by rw [H.adj_comm, G.adj_comm, hp j hjD]⟩
  · rw [hu i hiD, update_self]
    exact ⟨fun h => ((hn i hiD) h).elim, (hp i hiD).symm⟩
  · rw [hu i hiD, hu j hjD]
    exact he.2 i hiD j hjD
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Tests (W : Finset V) (ok : (I → V) → Finset I → Prop) (ε : ℝ) : Prop where
  congr : ∀ e e' J, (∀ i ∈ J, e i = e' i) → ok e J → ok e' J
  cost : ∀ e a J, a ∉ J →
    ((W.filter fun x => ¬ok (update e a x) (insert a J)).card : ℝ) ≤ ε
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Tests.extend {W : Finset V} {ok : (I → V) → Finset I → Prop} {ε : ℝ}
    (ho : Tests W ok ε) (e : I → V) (a : I) (hε : 0 ≤ ε) :
    ∃ B : Finset V, (B.card : ℝ) ≤ 2 ^ Fintype.card I * ε ∧
      ∀ x ∈ W, x ∉ B → ∀ J : Finset I, a ∈ J → ok (update e a x) J := by
  let B (J : Finset I) := if a ∈ J then ∅ else
    W.filter fun x => ¬ok (update e a x) (insert a J)
  have hB : ∀ J : Finset I, ((B J).card : ℝ) ≤ ε := by
    intro J
    by_cases h : a ∈ J
    · simpa [B,h] using hε
    · simpa only [B, ite_eq_right h] using ho.cost e a J h
  refine ⟨univ.biUnion B, by simpa [Fintype.card_finset] using avoid_many B hB, ?_⟩
  intro x hx hxb J hJ
  by_contra hn
  apply hxb
  refine mem_biUnion.mpr ⟨J.erase a, mem_univ _, ?_⟩
  simpa [B, insert_erase hJ, hx] using hn
end
end Bounty.Regular82.Trace
end SourceTraceEmbed
section SourceTraceTests
namespace Bounty.Regular82.Trace
noncomputable section
open Finset Function
open scoped Classical
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I] [DecidableEq V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Tests.and {W : Finset V} {P Q : (I → V) → Finset I → Prop} {a b : ℝ}
    (hp : Tests W P a) (hq : Tests W Q b) :
    Tests W (fun e J => P e J ∧ Q e J) (a+b) := by
  refine ⟨fun e e' J h hs => ⟨hp.congr e e' J h hs.1,hq.congr e e' J h hs.2⟩,?_⟩
  intro e i J hi
  let A := W.filter fun x => ¬P (update e i x) (insert i J)
  let B := W.filter fun x => ¬Q (update e i x) (insert i J)
  apply le_trans _ (add_le_add (hp.cost e i J hi) (hq.cost e i J hi))
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  apply le_trans _ (card_union_le A B)
  apply card_le_card
  intro x hx
  simp only [A,B,mem_union,mem_filter] at *
  tauto
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Tests.sqrt {W : Finset V} {g : (I → V) → Finset I → ℝ} {a b : ℝ} (hb : 0 ≤ b)
    (hp : Tests W (fun e J => g e J ^ 2 ≤ b^2) a) :
    Tests W (fun e J => |g e J| ≤ b) a := by
  have he : (fun e J => g e J ^ 2 ≤ b^2) = (fun e J => |g e J| ≤ b) := by
    funext e J
    apply propext
    exact ⟨fun h => le_of_sq_le_sq (by rwa [sq_abs]) hb,
      fun h => by simpa using pow_le_pow_left₀ (abs_nonneg _) h 2⟩
  rw [← he]
  exact hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem square_tests {Z : Type} {s W : Finset V} {B : V → V → Bool}
    {ε δ : ℝ} (h : Pool.NormLE s W (fun y x => pm (B y x)) ε)
    (hs : s.Nonempty) (hd : 0 < δ)
    {t : Finset Z} (ht : t.Nonempty) {g : Z → V → ℝ}
    (hg : ∀ z ∈ t, ∀ y ∈ s, |g z y| ≤ 1) :
    Tests W (fun (e : I → V) J =>
      ∑ z ∈ t, (corr s (word B e) (g z) J)^2 ≤ (δ * s.card)^2 * t.card)
      ((ε/δ)^2 * W.card) := by
  constructor
  · intro e e' J he hh
    simp_rw [← corr_congr s B _ J he]
    exact hh
  intro e a J ha
  have h₁ : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  have h₂ : (0:ℝ) < t.card := by exact_mod_cast ht.card_pos
  apply bad_budget _ _ (fun _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  refine (correlation_budget h t hg e ha).trans_eq ?_
  field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scalar_tests {s W : Finset V} {B : V → V → Bool}
    {ε δ : ℝ} (h : Pool.NormLE s W (fun y x => pm (B y x)) ε)
    (hs : s.Nonempty) (hd : 0 < δ)
    {g : V → ℝ} (hg : ∀ y ∈ s, |g y| ≤ 1) :
    Tests W (fun (e : I → V) J => |corr s (word B e) g J| ≤ δ * s.card)
      ((ε/δ)^2 * W.card) := by
  apply Tests.sqrt (by positivity)
  have ht := square_tests (I := I) h hs hd (singleton_nonempty ())
    (g := fun _ => g) (fun _ _ => hg)
  simpa only [sum_singleton,card_singleton,Nat.cast_one,mul_one] using ht
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem flat_tests {s W : Finset V} {B : V → V → Bool}
    {ε δ : ℝ} (h : Pool.NormLE s W (fun y x => pm (B y x)) ε)
    (hs : s.Nonempty) (hd : 0 < δ) :
    Tests W (fun (e : I → V) J => |corr s (word B e) (fun _ => 1) J| ≤ δ * s.card)
      ((ε/δ)^2 * W.card) :=
  scalar_tests h hs hd (fun _ _ => by norm_num)
end
end Bounty.Regular82.Trace
end SourceTraceTests
section SourceTraceGreedy
namespace Bounty.Regular82.Trace
noncomputable section
open Finset Function
open scoped Classical
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem outside_three (C A B D : Finset V) (h : (A.card : ℝ) + B.card + D.card < C.card) :
    ∃ x ∈ C, x ∉ A ∧ x ∉ B ∧ x ∉ D := by
  by_contra! hn
  have hs : C ⊆ A ∪ B ∪ D := by
    intro x hx
    simp only [mem_union]
    by_cases ha : x ∈ A
    · exact Or.inl (Or.inl ha)
    by_cases hb : x ∈ B
    · exact Or.inl (Or.inr hb)
    exact Or.inr (hn x hx ha hb)
  have hc := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  exact h.not_ge (by exact_mod_cast hc)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem embed {G : SimpleGraph V} (H : SimpleGraph I) {R W : Finset V}
    {ρ σ ε : ℝ} (hr : Rich.IsRich G R ρ σ) (hw : W ⊆ R)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hε : 0 ≤ ε)
    {ok : (I → V) → Finset I → Prop} (ho : Tests W ok ε)
    (hsize : (R.card : ℝ) ^ (1 - σ) ≤ ρ ^ Fintype.card I * W.card)
    (hroom : (Fintype.card I : ℝ) + 2 ^ Fintype.card I * (R.card : ℝ) ^ (1 / 8 : ℝ)
      + 2 ^ Fintype.card I * ε < ρ ^ Fintype.card I * W.card) :
    ∃ e : I ↪ V, (∀ i, e i ∈ W) ∧ (∀ i j, H.Adj i j ↔ G.Adj (e i) (e j)) ∧
      ∀ J : Finset I, J.Nonempty → ok e J := by
  have hwpos : W.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero,mul_zero] at hroom
    exact hroom.not_ge (by positivity)
  have main : ∀ D : Finset I, ∃ e : I → V, Partial G H W D e ∧
      (∀ p, ρ ^ D.card * W.card ≤ ((cell G W D e p).card : ℝ)) ∧
      ∀ J : Finset I, J ⊆ D → J.Nonempty → ok e J := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      obtain ⟨x,hx⟩ := hwpos
      refine ⟨fun _ => x, ?_, ?_, ?_⟩
      · simp [Partial]
      · simp [cell]
      · simp
    | @insert a D ha ih =>
      obtain ⟨e,he,hs,ht⟩ := ih
      have hc (p : I → Bool) :
          ρ ^ Fintype.card I * W.card ≤ ((cell G W D e p).card : ℝ) :=
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hρ hρ' (card_le_univ D)) (Nat.cast_nonneg _)).trans (hs p)
      let bad (p : I → Bool) := exceptions G R (cell G W D e p) ρ
      have hbad (p : I → Bool) : ((bad p).card : ℝ) ≤ (R.card : ℝ) ^ (1 / 8 : ℝ) :=
        rich_exceptions hr ((filter_subset _ _).trans hw) (hsize.trans (hc p))
      have hbound : ((univ.biUnion bad).card : ℝ) ≤
          2 ^ Fintype.card I * (R.card : ℝ) ^ (1 / 8 : ℝ) := by
        simpa using avoid_many bad hbad
      have hused : ((D.image e).card : ℝ) ≤ Fintype.card I := by
        exact_mod_cast card_image_le.trans (card_le_univ D)
      obtain ⟨B,hB,hnew⟩ := ho.extend e a hε
      obtain ⟨x,hx,hf,hxB,hxT⟩ := outside_three
        (cell G W D e (fun i => decide (H.Adj i a))) (D.image e) (univ.biUnion bad) B
        ((add_le_add (add_le_add hused hbound) hB).trans_lt (hroom.trans_le (hc _)))
      have hxW : x ∈ W := (mem_filter.mp hx).1
      refine ⟨update e a x, extend_partial he ha hx hf, ?_, ?_⟩
      · intro p
        rw [cell_update _ _ _ _ _ ha,card_insert_of_notMem ha,pow_succ',mul_assoc]
        exact (mul_le_mul_of_nonneg_left (hs p) hρ).trans
          (split_cell (hw hxW) (fun h => hxB (mem_biUnion.mpr ⟨p,mem_univ _,h⟩)) (p a))
      · intro J hJ hne
        by_cases h : a ∈ J
        · exact hnew x hxW hxT J h
        · have hj : J ⊆ D := fun i hi => (mem_insert.mp (hJ hi)).resolve_left
            (by rintro rfl; contradiction)
          exact ho.congr e _ J (fun i hi => (update_of_ne
            (by rintro rfl; contradiction : i ≠ a) _ _).symm) (ht J hj hne)
  obtain ⟨e,he,_,h⟩ := main univ
  let emb : I ↪ V := ⟨e,fun i j => (he.2 i (mem_univ i) j (mem_univ j)).1⟩
  exact ⟨emb,fun i => he.1 i (mem_univ i), fun i j =>
    (he.2 i (mem_univ i) j (mem_univ j)).2,fun J => h J (subset_univ J)⟩
end
end Bounty.Regular82.Trace
end SourceTraceGreedy
section SourceTraceTested
namespace Bounty.Regular82.Trace
noncomputable section
open Finset
open scoped Classical
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Traced (G : SimpleGraph V) (Q : Bool → Finset V) (P : Finset V)
    (B : Bool → V → V → ZMod 2) (C : V → V → ZMod 2) (e : I → V)
    (δ p v : ℝ) : Prop where
  ordinary : ∀ b, Flat (Q b) (word (bits (B b)) e) (2 ^ Fintype.card I * δ)
  sender : Flat P (word (bits C) e) (2 ^ Fintype.card I * δ)
  row : ∀ J : Finset I, J.Nonempty →
    |corr P (word (bits C) e) (fun x => squareError (edge G) P p x - v) J| ≤ δ * P.card
  matrix : ∀ J : Finset I, J.Nonempty →
    ∑ x ∈ P, (corr P (word (bits C) e) (centered (edge G) P x) J)^2 ≤
      (δ * P.card)^2 * P.card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem embed_traced [DecidableEq V] {G : SimpleGraph V} (H : SimpleGraph I)
    {R W P : Finset V} {Q : Bool → Finset V}
    {B : Bool → V → V → ZMod 2} {C : V → V → ZMod 2}
    {ρ σ ε δ p v : ℝ} (hr : Rich.IsRich G R ρ σ) (hw : W ⊆ R)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hd : 0 < δ)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hP : P.Nonempty) (hQ : ∀ b, (Q b).Nonempty)
    (hB : ∀ b, Pool.NormLE ↑(Q b) ↑W (Pool.sign (B b)) ε)
    (hC : Pool.NormLE ↑P ↑W (Pool.sign C) ε)
    (hroom : Room R.card (Fintype.card I) W.card ρ σ ε δ) :
    ∃ e : I ↪ V, (∀ i, e i ∈ W) ∧ (∀ i j, H.Adj i j ↔ G.Adj (e i) (e j)) ∧
      Traced G Q P B C e δ p v := by
  have hB' (b : Bool) : Pool.NormLE ↑(Q b) ↑W (fun y x => pm (bits (B b) y x)) ε := by
    simpa only [sign_bits] using hB b
  have hC' : Pool.NormLE ↑P ↑W (fun y x => pm (bits C y x)) ε := by
    simpa only [sign_bits] using hC
  have h₁ := flat_tests (I:=I) (hB' true) (hQ true) hd
  have h₂ := flat_tests (I:=I) (hB' false) (hQ false) hd
  have h₃ := flat_tests (I:=I) hC' hP hd
  have h₄ := scalar_tests (I:=I) hC' hP hd (g := fun x => squareError (edge G) P p x - v)
    (fun x _ => unit_distance (square_error_bounds G P x hp) hv)
  have h₅ := square_tests (I:=I) hC' hP hd hP (g := centered (edge G) P)
    (fun x _ y _ => unit_distance (edge_bounds G x y) (degree_bounds G P x))
  have tests := h₁.and (h₂.and (h₃.and (h₄.and h₅)))
  have er (r : ℝ) : r + (r + (r + (r+r))) = 5*r := by ring
  rw [er] at tests
  obtain ⟨e,he,ha,h⟩ := embed H hr hw hρ hρ' (by positivity) tests hroom.1 hroom.2
  refine ⟨e,he,ha,?_,flat_of_corr hd.le (fun J hj => (h J hj).2.2.1),
    fun J hj => (h J hj).2.2.2.1,fun J hj => (h J hj).2.2.2.2⟩
  intro b
  cases b
  · exact flat_of_corr hd.le (fun J hj => (h J hj).2.1)
  · exact flat_of_corr hd.le (fun J hj => (h J hj).1)
end
end Bounty.Regular82.Trace
end SourceTraceTested
section SourceConditionLoss
namespace Bounty.Regular82.Condition
open Finset Pool
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : Bool → Finset V}
  {P : Finset V} {A : Bool → V → V → ZMod 2} {Apm : V → V → ZMod 2}
  {ordEdit : Bool → V → Prop} {sendEdit : V → Prop} {ε : ℝ}
omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem loss_nonneg (G : SimpleGraph V) (A : Bool → V → V → ZMod 2)
    (Apm : V → V → ZMod 2) (ordEdit : Bool → V → Prop)
    (sendEdit : V → Prop) (z : V × V × V) :
    0 ≤ Trace.loss G A Apm ordEdit sendEdit z := by
  unfold Trace.loss
  apply add_nonneg _ (error_nonneg _ _ _ _)
  apply add_nonneg _ (error_nonneg _ _ _ _)
  apply add_nonneg _ (error_nonneg _ _ _ _)
  split_ifs <;> norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_finset_iff (G : SimpleGraph V) (S T : Finset V) (B : V → V → ZMod 2) (e : ℝ) :
    MeanLE G ↑S ↑T B e ↔ (∑ x ∈ S, ∑ y ∈ T, error G B x y) ≤ e * S.card * T.card := by
  unfold MeanLE
  simp only [Set.ncard_coe_finset, Finset.toFinset_coe]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def charge (bad : V → Prop) (x : V) : ℝ := if bad x then 1 else 0
omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem loss_expand (G : SimpleGraph V) (Q : Bool → Finset V) (P : Finset V)
    (A : Bool → V → V → ZMod 2) (Apm : V → V → ZMod 2)
    (ordEdit : Bool → V → Prop) (sendEdit : V → Prop) :
    (∑ z ∈ Q true ×ˢ Q false ×ˢ P, Trace.loss G A Apm ordEdit sendEdit z) =
      (∑ x ∈ Q true, if ordEdit true x then (1:ℝ) else 0) * ((Q false).card * (P.card : ℝ)) +
      (∑ y ∈ Q false, if ordEdit false y then (1:ℝ) else 0) * ((Q true).card * (P.card : ℝ)) +
      (∑ z ∈ P, if sendEdit z then (1:ℝ) else 0) * ((Q true).card * ((Q false).card : ℝ)) +
      (∑ x ∈ Q true, ∑ y ∈ Q false, error G Apm x y) * P.card +
      (∑ x ∈ Q true, ∑ z ∈ P, error G (A true) x z) * (Q false).card +
      (∑ y ∈ Q false, ∑ z ∈ P, error G (A false) y z) * (Q true).card := by
  have eq (z : V × V × V) : Trace.loss G A Apm ordEdit sendEdit z =
      charge (ordEdit true) z.1 + charge (ordEdit false) z.2.1 + charge sendEdit z.2.2 +
      error G Apm z.1 z.2.1 + error G (A true) z.1 z.2.2 + error G (A false) z.2.1 z.2.2 :=
    rfl
  simp only [eq, sum_product, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    card_product, Nat.cast_mul]
  unfold charge
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem loss_upper (hs : Trace.Sparse G Q P A Apm ordEdit sendEdit ε) :
    (∑ z ∈ Q true ×ˢ Q false ×ˢ P, Trace.loss G A Apm ordEdit sendEdit z) ≤
      6 * ε * (Q true ×ˢ Q false ×ˢ P).card := by
  rw [loss_expand, card_product, card_product, Nat.cast_mul, Nat.cast_mul]
  have h₁ : 0 ≤ ((Q true).card : ℝ) := by positivity
  have h₂ : 0 ≤ ((Q false).card : ℝ) := by positivity
  have h₃ : 0 ≤ (P.card : ℝ) := by positivity
  linarith only [
    mul_le_mul_of_nonneg_right (hs.ordinary true) (mul_nonneg h₂ h₃),
    mul_le_mul_of_nonneg_right (hs.ordinary false) (mul_nonneg h₁ h₃),
    mul_le_mul_of_nonneg_right hs.sender (mul_nonneg h₁ h₂),
    mul_le_mul_of_nonneg_right ((mean_finset_iff _ _ _ _ _).mp hs.mixed) h₃,
    mul_le_mul_of_nonneg_right ((mean_finset_iff _ _ _ _ _).mp (hs.pair true)) h₂,
    mul_le_mul_of_nonneg_right ((mean_finset_iff _ _ _ _ _).mp (hs.pair false)) h₁]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem six_bounds {a b c d e f u v w t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h : a * (v*w) + b * (u*w) + c * (u*v) + d*w + e*v + f*u ≤ t * (u * (v*w))) :
    a ≤ t*u ∧ b ≤ t*v ∧ c ≤ t*w ∧ d ≤ t*u*v ∧ e ≤ t*u*w ∧ f ≤ t*v*w := by
  have ha' := mul_nonneg ha (mul_pos hv hw).le
  have hb' := mul_nonneg hb (mul_pos hu hw).le
  have hc' := mul_nonneg hc (mul_pos hu hv).le
  have hd' := mul_nonneg hd hw.le
  have he' := mul_nonneg he hv.le
  have hf' := mul_nonneg hf hu.le
  refine ⟨le_of_mul_le_mul_right ?_ (mul_pos hv hw),
    le_of_mul_le_mul_right ?_ (mul_pos hu hw),
    le_of_mul_le_mul_right ?_ (mul_pos hu hv), le_of_mul_le_mul_right ?_ hw,
    le_of_mul_le_mul_right ?_ hv, le_of_mul_le_mul_right ?_ hu⟩ <;> linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sparse_of_loss (hq : ∀ b, (Q b).Nonempty) (hp : P.Nonempty)
    (h : (∑ z ∈ Q true ×ˢ Q false ×ˢ P, Trace.loss G A Apm ordEdit sendEdit z) ≤
      ε * (Q true ×ˢ Q false ×ˢ P).card) :
    Trace.Sparse G Q P A Apm ordEdit sendEdit ε := by
  rw [loss_expand, card_product, card_product, Nat.cast_mul, Nat.cast_mul] at h
  have hq' (b) : 0 < ((Q b).card : ℝ) := by exact_mod_cast (hq b).card_pos
  have hp' : 0 < (P.card : ℝ) := by exact_mod_cast hp.card_pos
  have nonneg (S : Finset V) (bad : V → Prop) :
      0 ≤ ∑ x ∈ S, if bad x then (1:ℝ) else 0 := sum_nonneg fun x _ => by split <;> norm_num
  have pair (S T : Finset V) (B : V → V → ZMod 2) :
      0 ≤ ∑ x ∈ S, ∑ y ∈ T, error G B x y :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => error_nonneg _ _ _ _
  obtain ⟨a,b,c,d,e,f⟩ := six_bounds (nonneg _ _) (nonneg _ _) (nonneg _ _)
    (pair _ _ _) (pair _ _ _) (pair _ _ _) (hq' true) (hq' false) hp' h
  refine ⟨?_,c,?_,(mean_finset_iff _ _ _ _ _).mpr d⟩
  · intro u; cases u
    · exact b
    · exact a
  · intro u
    rw [mean_finset_iff]
    cases u
    · exact f
    · exact e
end
end Bounty.Regular82.Condition
end SourceConditionLoss
