import Conjectures.Tfc.UniversalUniqueness.NightInitial

-- Low orders for p above two through the transition q = 2p.
noncomputable section
open Spectral079.Chart Filter Topology
namespace ContactSample

variable {D : E} {T : E →L[ℝ] E} {c M C : ℝ}

lemma local_bound {d : ℕ} (p : Segment → Fin d) (r : Fin d → Segment)
    (H : E) (z : Fin d → ℝ) {δ : ℝ}
    (hc : 0 < c) (hD : ∀ s, c ≤ D s) (pr : ∀ j, p (r j) = j)
    (osc : ∀ s, |H s - H (r (p s))| ≤ δ*‖z‖)
    (oscD : ∀ s, |D s - D (r (p s))| ≤ δ) :
    let e := (‖fun j => D (r j)*z j - H (r j)‖ + 2*δ*‖z‖) / c
    0 ≤ e ∧ ∃ u : E, D*u = H ∧ (∀ s, |u s - z (p s)| ≤ e) ∧ ‖z‖ ≤ ‖u‖ + e := by
  let f := fun j => D (r j)*z j - H (r j)
  let e := (‖f‖+2*δ*‖z‖)/c
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (oscD 0)
  have he : 0 ≤ e := by unfold e; positivity
  have pos (s) := hc.trans_le (hD s)
  let u : E := ⟨fun s => H s / D s, H.continuous.div D.continuous (fun s => (pos s).ne')⟩
  have eq (s) : D s * u s = H s := mul_div_cancel₀ _ (pos s).ne'
  have close (s : Segment) : |u s - z (p s)| ≤ e := by
    have t : |(D s-D (r (p s)))*z (p s)| ≤ δ*‖z‖ := by
      rw [abs_mul]
      exact mul_le_mul (oscD s) (by simpa using norm_le_pi_norm z (p s)) (abs_nonneg _) hδ
    have v : |f (p s)| ≤ ‖f‖ := by simpa using norm_le_pi_norm f (p s)
    apply (le_div_iff₀' hc).mpr
    refine (mul_le_mul_of_nonneg_right (hD s) (abs_nonneg _)).trans ?_
    rw [← abs_of_pos (pos s), ← abs_mul, mul_sub, eq, abs_le]
    have a := abs_le.mp (osc s)
    have b := abs_le.mp t
    have d := abs_le.mp v
    dsimp only [f] at d
    constructor <;> linarith only [a.1,a.2,b.1,b.2,d.1,d.2]
  refine ⟨he,u,ContinuousMap.ext eq,close,?_⟩
  apply (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg u) he)).mpr
  intro j
  have h := close (r j)
  rw [pr j,← Real.norm_eq_abs] at h
  calc
    ‖z j‖ = ‖u (r j) - (u (r j) - z j)‖ := by rw [sub_sub_cancel]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (u.norm_coe_le_norm _) h)

lemma estimate {d : ℕ} (p : Segment → Fin d) (r : Fin d → Segment)
    (H : E) (z : Fin d → ℝ) {δ : ℝ}
    (hc : 0 < c) (hD : ∀ s, c ≤ D s) (hM : 0 ≤ M)
    (lower : ∀ v : E, ‖v‖ ≤ M * ‖D*v - T v‖)
    (pr : ∀ j, p (r j) = j)
    (osc : ∀ s, |H s - H (r (p s))| ≤ δ*‖z‖)
    (oscD : ∀ s, |D s - D (r (p s))| ≤ δ)
    (cons : ∀ (v : E) (e : ℝ), 0 ≤ e → (∀ s, |v s - z (p s)| ≤ e) →
      ‖T v - H‖ ≤ C*e + δ*‖z‖) :
    let B := (1+M*C)/c
    ‖z‖ ≤ B * ‖fun j => D (r j)*z j - H (r j)‖ + (2*B+M)*δ*‖z‖ := by
  let e := (‖fun j => D (r j)*z j - H (r j)‖ + 2*δ*‖z‖) / c
  obtain ⟨he,u,eq,close,hu⟩ := local_bound p r H z hc hD pr osc oscD
  have v := lower u
  rw [eq,norm_sub_rev] at v
  have b := v.trans (mul_le_mul_of_nonneg_left (cons u e he close) hM)
  exact (hu.trans (add_le_add_left b _)).trans_eq (by dsimp [e]; ring)

theorem stability {d : ℕ → ℕ} (p : ∀ i, Segment → Fin (d i))
    (r : ∀ i, Fin (d i) → Segment) (H : ∀ i, (Fin (d i) → ℝ) → E) {δ : ℕ → ℝ}
    (hc : 0 < c) (hD : ∀ s, c ≤ D s) (hM : 0 ≤ M)
    (lower : ∀ v : E, ‖v‖ ≤ M * ‖D*v - T v‖) (hC : 0 ≤ C)
    (pr : ∀ i j, p i (r i j) = j) (hd : Tendsto δ atTop (𝓝 0))
    (osc : ∀ i s z, |H i z s - H i z (r i (p i s))| ≤ δ i*‖z‖)
    (oscD : ∀ i s, |D s - D (r i (p i s))| ≤ δ i)
    (cons : ∀ i (v : E) (z : Fin (d i) → ℝ) (e : ℝ), 0 ≤ e →
      (∀ s, |v s - z (p i s)| ≤ e) → ‖T v - H i z‖ ≤ C*e + δ i*‖z‖) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ i in atTop, ∀ z : Fin (d i) → ℝ,
      ‖z‖ ≤ A * ‖fun j => D (r i j)*z j - H i z (r i j)‖ := by
  let B := (1+M*C)/c
  have hb : 0 < B := by unfold B; positivity
  have lim : Tendsto (fun i => (2*B+M)*δ i) atTop (𝓝 0) := by
    simpa using hd.const_mul (2*B+M)
  refine ⟨2*B,by positivity,?_⟩
  filter_upwards [lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hi z
  have a := estimate (p i) (r i) (H i z) z hc hD hM lower (pr i)
    (fun s => osc i s z) (oscD i) (fun v => cons i v z)
  dsimp only at a
  have b := mul_le_mul_of_nonneg_right hi.le (norm_nonneg z)
  dsimp [B] at b ⊢
  linarith only [a,b]

def shift {d : ℕ} (D : E) (r : Fin d → Segment) (H : (Fin d → ℝ) → E)
    (δ : ℝ) (z : Fin d → ℝ) (j : Fin d) :=
  (D (r j) + 2*δ)*z j - H z (r j)

private lemma perturb {d : ℕ} (r : Fin d → Segment) (H : (Fin d → ℝ) → E) (z : Fin d → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖fun j => D (r j)*z j - H z (r j)‖ ≤ ‖shift D r H δ z‖ + 2*δ*‖z‖ := by
  have eq : (fun j => D (r j)*z j - H z (r j)) = shift D r H δ z - (2*δ) • z := by
    funext j
    simp only [shift,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [eq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

private lemma samples_le {d : ℕ} (r : Fin d → Segment) (v : E) :
    ‖fun j => v (r j)‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => v.norm_coe_le_norm (r j)

private lemma sample_error {d : ℕ} (r : Fin d → Segment) (H : (Fin d → ℝ) → E)
    (v : E) {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖shift D r H δ (fun j => v (r j)) - (fun j => (D*v-T v) (r j))‖ ≤
      2*δ*‖v‖ + ‖H (fun j => v (r j)) - T v‖ := by
  let z := fun j => v (r j)
  have eq : shift D r H δ z - (fun j => (D*v-T v) (r j)) =
      (2*δ) • z - (fun j => (H z - T v) (r j)) := by
    funext j
    simp only [shift,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,z,ContinuousMap.sub_apply,
      ContinuousMap.mul_apply]
    ring
  rw [eq]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (samples_le _ _))
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (samples_le r v) (by positivity)

variable {d : ℕ → ℕ} {δ : ℕ → ℝ} (p : ∀ i, Segment → Fin (d i))
    (r : ∀ i, Fin (d i) → Segment) (H : ∀ i, (Fin (d i) → ℝ) → E)

lemma samples_limit (hC : 0 ≤ C) (hd : Tendsto δ atTop (𝓝 0))
    (cons : ∀ i (v : E) (z : Fin (d i) → ℝ) (e : ℝ), 0 ≤ e →
      (∀ s, |v s - z (p i s)| ≤ e) → ‖T v - H i z‖ ≤ C*e + δ i*‖z‖)
    (hδ : ∀ i, 0 ≤ δ i)
    (mesh : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ s, dist s (r i (p i s)) < ε)
    (v : E) : Tendsto (fun i => H i (fun j => v (r i j))) atTop (𝓝 (T v)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let e := ε/2/(C+1)
  have hc : 0 < C+1 := by positivity
  have he : 0 < e := div_pos (half_pos hε) hc
  have ce : C*e ≤ ε/2 := by
    have a := (le_div_iff₀' hc).mp (show e ≤ ε/2/(C+1) from le_rfl)
    linarith only [a,he]
  obtain ⟨ρ,hρ,hv⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous v.continuous) e he
  have lim : Tendsto (fun i => δ i * ‖v‖) atTop (𝓝 0) := by simpa using hd.mul_const ‖v‖
  filter_upwards [mesh ρ hρ,lim.eventually (gt_mem_nhds (half_pos hε))] with i h h'
  rw [dist_comm,dist_eq_norm]
  refine (cons i v _ e he.le ?_).trans_lt ?_
  · intro s
    simpa only [Real.dist_eq] using (hv (h s)).le
  have a := mul_le_mul_of_nonneg_left (samples_le (r i) v) (hδ i)
  linarith only [ce,h',a]

theorem corrected (hc : 0 < c) (hD : ∀ s, c ≤ D s) (hM : 0 ≤ M)
    (lower : ∀ v : E, ‖v‖ ≤ M * ‖D*v - T v‖) (hC : 0 ≤ C)
    (pr : ∀ i j, p i (r i j) = j) (hd : Tendsto δ atTop (𝓝 0))
    (osc : ∀ i s z, |H i z s - H i z (r i (p i s))| ≤ δ i*‖z‖)
    (oscD : ∀ i s, |D s - D (r i (p i s))| ≤ δ i)
    (cons : ∀ i (v : E) (z : Fin (d i) → ℝ) (e : ℝ), 0 ≤ e →
      (∀ s, |v s - z (p i s)| ≤ e) → ‖T v - H i z‖ ≤ C*e + δ i*‖z‖)
    (hδ : ∀ i, 0 ≤ δ i)
    (mesh : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ s, dist s (r i (p i s)) < ε) :
    ∃ A K : ℝ, 0 < A ∧ 0 ≤ K ∧
      (∀ᶠ i in atTop, ∀ z : Fin (d i) → ℝ,
        ‖z‖ ≤ A * ‖shift D (r i) (H i) (δ i) z‖ ∧ |H i z 1| ≤ K*‖z‖) ∧
      ∀ v : E, Tendsto (fun i =>
        ‖shift D (r i) (H i) (δ i) (fun j => v (r i j)) -
          (fun j => (D*v-T v) (r i j))‖) atTop (𝓝 0) ∧
        Tendsto (fun i => H i (fun j => v (r i j)) 1) atTop (𝓝 (T v 1)) := by
  obtain ⟨A,ha,st⟩ := stability p r H hc hD hM lower hC pr hd osc oscD cons
  have lim : Tendsto (fun i => 2*A*δ i) atTop (𝓝 0) := by simpa using hd.const_mul (2*A)
  refine ⟨2*A,C+1,by positivity,by positivity,?_,?_⟩
  · filter_upwards [st,lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
      hd.eventually (gt_mem_nhds zero_lt_one)] with i hi small one z
    constructor
    · have a := (hi z).trans (mul_le_mul_of_nonneg_left
        (perturb (r i) (H i) z (hδ i)) ha.le)
      linarith only [a,mul_le_mul_of_nonneg_right small.le (norm_nonneg z)]
    have b := cons i 0 z ‖z‖ (norm_nonneg _) (fun s => by
      simpa using norm_le_pi_norm z (p i s))
    rw [map_zero,zero_sub,norm_neg] at b
    rw [← Real.norm_eq_abs,add_mul,one_mul]
    exact ((H i z).norm_coe_le_norm 1).trans
      (b.trans (add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) one.le)))
  intro v
  have h := samples_limit p r H hC hd cons hδ mesh v
  constructor
  · have cv := (((hd.const_mul 2).mul_const ‖v‖).add (tendsto_iff_norm_sub_tendsto_zero.mp h))
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => sample_error _ _ v (hδ i)) ?_
    simpa using cv
  exact ((show Continuous (fun f : E => f 1) by fun_prop).tendsto (T v)).comp h

end ContactSample

noncomputable section
open Spectral079 Spectral079.Chart Filter Topology
open Spectral079.Gal.Mesh (step step_pos step_zero)
namespace Contact.Raw
variable {T : E →L[ℝ] E} {D h : E} {m C : ℝ}

structure Nice (T : E →L[ℝ] E) (D : E) (C δ : ℝ) extends Model D δ where
  p : Segment → Fin d
  pr : ∀ j, p (r j) = j
  osc : ∀ s z, |H z s - H z (r (p s))| ≤ δ*‖z‖
  oscD : ∀ s, |D s - D (r (p s))| ≤ δ
  cons : ∀ (v : E) (z : Fin d → ℝ) (e : ℝ), 0 ≤ e →
    (∀ s, |v s - z (p s)| ≤ e) → ‖T v - H z‖ ≤ C*e + δ*‖z‖
  fine : ∀ s, dist s (r (p s)) ≤ δ

theorem link (hC : 0 ≤ C) (supply : ∀ δ : ℝ, 0 < δ → Nonempty (Nice T D C δ))
    (pos : ∀ s, 0 < D s) (W : E ≃L[ℝ] E) (act : ∀ v, W v = D*v-T v)
    (hl : m < 1) (hf : ∀ r, 1 ≤ h r) (ha : StrictAnti h)
    (ht : ∀ r, (D*h-T h) r < 0) : Approximation T D h m := by
  let b (i : ℕ) := Classical.choice (supply (step i) (step_pos i))
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty D.continuous.continuousOn
  have lower (v : E) : ‖v‖ ≤ ‖W.symm.toContinuousLinearMap‖ * ‖D*v-T v‖ := by
    rw [← act v]
    simpa using W.symm.toContinuousLinearMap.le_opNorm (W v)
  have mesh (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ i in atTop, ∀ s, dist s ((b i).r ((b i).p s)) < ε := by
    filter_upwards [step_zero.eventually (gt_mem_nhds he)] with i hi s
    exact ((b i).fine s).trans_lt hi
  obtain ⟨A,K,_,hk,st,tests⟩ := ContactSample.corrected (d:=fun i => (b i).d)
    (fun i => (b i).p) (fun i => (b i).r) (fun i => (b i).H)
    (pos x) (fun y => hx (Set.mem_univ y)) (norm_nonneg W.symm.toContinuousLinearMap) lower hC
    (fun i => (b i).pr) step_zero (fun i => (b i).osc) (fun i => (b i).oscD)
    (fun i => (b i).cons) (fun i => (step_pos i).le) mesh
  apply result (A:=A) (δ:=step) (fun i => (b i).toModel) tests hk _ hl hf ha ht
  exact st.mono fun i h => ⟨fun z => (h z).1,fun z => (h z).2⟩

end Contact.Raw
end

noncomputable section
open Filter Set Metric Topology MeasureTheory TfcTf000
open Spectral079 (coreMeasure radial)
open Spectral079.Gal.Mesh (step step_pos size)
open Spectral079.Chart (Segment coord coord_cont E Samples)
namespace Rows.Geo

variable {N m M : ℕ} {d l ε : ℝ} {a : Parameters} {e : Space a.N} {c : ℕ → ℝ}

def approx (a : Parameters) (c : ℕ → ℝ) (m M : ℕ) (d : ℝ) (hd : 0 < d)
    (l : ℝ) (z : Fin (m+1) → ℝ) : E where
  toFun r := ∑ j, l * cut (beta a) c M (r:ℝ) (node hd m j) * weight a.N (pick d m) j * z j
  continuous_toFun := by
    apply continuous_finsetSum
    intro j _
    apply Continuous.mul _ continuous_const
    apply Continuous.mul _ continuous_const
    apply Continuous.mul continuous_const
    apply continuous_iff_continuousAt.mpr
    intro r
    exact cut_lim _ _ _ (continuous_subtype_val.tendsto r) tendsto_const_nhds (node_pos hd m j)

theorem approx_apply (a : Parameters) (c : ℕ → ℝ) (m M : ℕ) (d : ℝ) (hd : 0 < d)
    (l : ℝ) (z : Fin (m+1) → ℝ) (r : Segment) :
    approx a c m M d hd l z r =
      ∑ j, l * cut (beta a) c M (r:ℝ) (node hd m j) * weight a.N (pick d m) j * z j := rfl

theorem weighted (N : ℕ) {p : Segment → Fin (m+1)} (hp : Measurable p)
    (z : Fin (m+1) → ℝ) :
    Integrable (fun y => z (p (coord y))) (coreMeasure N 1) ∧
    (∫ y, z (p (coord y)) ∂coreMeasure N 1) = ∑ j, weight N p j * z j := by
  let A := fun j => {x : Space N | p (coord x) = j}
  let F := fun j => (A j).indicator (fun _ => z j)
  have H (j) : MeasurableSet (A j) :=
    (hp.comp coord_cont.measurable) (measurableSet_singleton j)
  have G (j) : Integrable (F j) (coreMeasure N 1) :=
    (integrable_const _).indicator (H j)
  have Q : (fun y : Space N => z (p (coord y))) = fun y => ∑ j, F j y := by
    funext x
    rw [Finset.sum_eq_single (p (coord x))]
    · simp [F,A]
    · exact fun j _ h => indicator_of_notMem (show x ∉ A j from Ne.symm h) _
    · simp
  rw [Q]
  refine ⟨integrable_finsetSum _ fun j _ => G j,?_⟩
  rw [integral_finsetSum _ (fun j _ => G j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold F
  rw [integral_indicator (H j),setIntegral_const,smul_eq_mul]
  rfl

theorem approx_integral (a : Parameters) (c : ℕ → ℝ) (m M : ℕ) (d : ℝ) (hd : 0 < d)
    (l : ℝ) (z : Fin (m+1) → ℝ) (r : Segment) :
    approx a c m M d hd l z r = ∫ y, l * cut (beta a) c M r (node hd m (pick d m (coord y))) *
        z (pick d m (coord y)) ∂coreMeasure a.N 1 := by
  rw [(weighted a.N (measurable_pick d m) (fun j => l * cut (beta a) c M r (node hd m j)*z j)).2,
    approx_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem radial_row (ha : a.IsAdmissible) {U : E →L[ℝ] E} (S : Samples a e U)
    (v : E) (t : Segment) :
    Integrable (fun y => K a e t y * v (coord y)) (coreMeasure a.N 1) ∧
    (∫ y, K a e t y * v (coord y) ∂coreMeasure a.N 1) = U v t := by
  let g : Space a.N → ℝ := fun x => v (coord x)
  have hg : MemLp g 2 (coreMeasure a.N 1) :=
    (memLp_const ‖v‖).mono' (v.continuous.comp coord_cont).aestronglyMeasurable
      (Eventually.of_forall fun _ => v.norm_coe_le_norm _)
  have hr : hg.toLp g ∈ radial (coreMeasure a.N 1) := by
    let G : ℝ → ℝ := fun t => v ⟨min |t| 1,le_min (abs_nonneg _) zero_le_one,min_le_right _ _⟩
    refine ⟨G,?_⟩
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
    unfold G g coord
    congr 2
    simp only [abs_norm]
  let f : Spectral079.Gal.H a.N 1 := ⟨hg.toLp _,hr⟩
  have E : ∀ᵐ y ∂coreMeasure a.N 1, f.val y = v (coord y) := hg.coeFn_toLp
  let k := fun y => rieszKernel a.N a.alpha ((t:ℝ) • e - y)
  have D : ∀ᵐ y ∂coreMeasure a.N 1, k y * f.val y = k y * v (coord y) :=
    E.mono fun _ i => congrArg (_ * ·) i
  have K' : ∀ᵐ y ∂coreMeasure a.N 1, K a e t y * f.val y = K a e t y * v (coord y) :=
    E.mono fun _ i => congrArg (_ * ·) i
  have J : Integrable (fun y => k y * f.val y) (coreMeasure a.N 1) :=
    (Spectral079.Chart.Vint ha _ v).congr (EventuallyEq.symm D)
  obtain ⟨L,Q⟩ := Spectral079.Gal.mean_row (α:=a.alpha) (z:=(t:ℝ) • e) ha.1 f J
  refine ⟨L.congr K',?_⟩
  rw [← integral_congr_ae K',S]
  exact Q.trans (integral_congr_ae D)

def accurate (a : Parameters) (c : ℕ → ℝ) (m M : ℕ) (d : ℝ) (hd : 0 < d)
    (e : Space a.N) (ε : ℝ) : Prop :=
  (∀ t : Segment, (∫ y, |K a e t y - cut (beta a) c M (node hd m (pick d m t))
    (node hd m (pick d m (coord y)))| ∂coreMeasure a.N 1) < ε) ∧
  (∀ t : Segment, (∫ y, |K a e t y - cut (beta a) c M t
    (node hd m (pick d m (coord y)))| ∂coreMeasure a.N 1) < ε)

theorem eventually_accurate (ha : a.IsAdmissible) (h : Channels a c) (he : ‖e‖ = 1)
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ M in atTop, ∀ᶠ n in atTop, accurate a c (size n) M (step n) (step_pos n) e ε :=
  geometric_rows ha h he pos

variable {hd : 0 < d} {U : E →L[ℝ] E}

def exactStep (a : Parameters) (e : Space a.N) (d l : ℝ)
    (z : Fin (m+1) → ℝ) (s : Segment) :=
  ∫ y, l * K a e s y * z (pick d m (coord y)) ∂coreMeasure a.N 1

lemma step_int (ha : a.IsAdmissible) (e : Space a.N) (d l : ℝ)
    (z : Fin (m+1) → ℝ) (s : Segment) :
    Integrable (fun y => l * K a e s y * z (pick d m (coord y))) (coreMeasure a.N 1) := by
  have H := (mean_integral ha e s).1.const_mul l
  have Z := (weighted a.N (measurable_pick d m) z).1
  apply (H.norm.mul_const ‖z‖).mono' (H.aestronglyMeasurable.mul Z.aestronglyMeasurable)
  filter_upwards with y
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z (pick d m (coord y))) (norm_nonneg (l*K a e s y))

lemma approx_gap (ha : a.IsAdmissible) (he : Space a.N) (hl : 0 ≤ l)
    (z : Fin (m+1) → ℝ) {s r : Segment}
    (D : (∫ y, |K a he s y - cut (beta a) c M r (node hd m (pick d m (coord y)))|
      ∂coreMeasure a.N 1) < ε) :
    |exactStep a he d l z s - approx a c m M d hd l z r| ≤ l*ε*‖z‖ := by
  let g := fun j => cut (beta a) c M r (node hd m j)
  let p := fun y : Space a.N => pick d m (coord y)
  have I := (mean_integral ha he s).1
  have H : Integrable (fun y => g (p y)) (coreMeasure a.N 1) :=
    (weighted a.N (measurable_pick d m) g).1
  have W : Integrable (fun y => l*g (p y)*z (p y)) (coreMeasure a.N 1) :=
    (weighted a.N (measurable_pick d m) (fun j => l*g j*z j)).1
  have B : Integrable (fun y => l * |K a he s y - g (p y)| * ‖z‖) (coreMeasure a.N 1) :=
    ((I.sub H).abs.const_mul l).mul_const _
  rw [exactStep,approx_integral,← integral_sub (step_int ha he d l z s) W,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le B ?_).trans ?_
  · filter_upwards with y
    change ‖l * K a he s y * z (p y) - l * g (p y) * z (p y)‖ ≤ _
    rw [← sub_mul,← mul_sub,norm_mul,norm_mul,Real.norm_eq_abs l,abs_of_nonneg hl,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z _) (mul_nonneg hl (abs_nonneg _))
  rw [integral_mul_const,integral_const_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left D.le hl) (norm_nonneg _)

theorem approx_oscillation (ha : a.IsAdmissible)
    (H : accurate a c m M d hd e ε) (hl : 0 ≤ l)
    (z : Fin (m+1) → ℝ) (s : Segment) :
    |approx a c m M d hd l z s - approx a c m M d hd l z (node hd m (pick d m s))|
      ≤ 2*l*ε*‖z‖ := by
  apply (abs_sub_le _ (exactStep a e d l z s) _).trans
  rw [abs_sub_comm _ (exactStep a e d l z s)]
  exact (add_le_add (approx_gap ha e hl z (H.2 s)) (approx_gap ha e hl z (H.1 s))).trans_eq
    (by ring)

lemma exact_gap (ha : a.IsAdmissible) (h : Channels a c) (he : ‖e‖ = 1)
    (S : Samples a e U) (hl : 0 ≤ l) (v : E) (z : Fin (m+1) → ℝ) {b : ℝ}
    (hb : 0 ≤ b) (B : ∀ s, |v s-z (pick d m s)| ≤ b) (s : Segment) :
    |l * U v s - exactStep a e d l z s| ≤ l*‖U 1‖*b := by
  obtain ⟨I,J⟩ := radial_row ha S v s
  obtain ⟨W,Q⟩ := mean_integral ha e s
  have L : Integrable (fun y => l * K a e s y * v (coord y)) (coreMeasure a.N 1) := by
    simp_rw [mul_assoc]
    exact I.const_mul _
  have P : l * U v s = ∫ y, l * K a e s y * v (coord y) ∂coreMeasure a.N 1 := by
    simp_rw [mul_assoc,integral_const_mul,J]
  rw [P,exactStep,← integral_sub L (step_int ha e d l z s),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((W.const_mul l).mul_const b) ?_).trans ?_
  · filter_upwards [below ha h he s.property.1] with y i
    have k := (i.1 0).1.trans (i.1 0).2
    rw [← mul_sub,norm_mul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hl k),
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (B (coord y)) (mul_nonneg hl k)
  rw [integral_mul_const,integral_const_mul,Q]
  apply mul_le_mul_of_nonneg_right _ hb
  apply mul_le_mul_of_nonneg_left _ hl
  have R : Spectral079.Chart.V a 1 ((s:ℝ) • e) = U 1 s := (S _ _).symm
  rw [R]
  exact (le_abs_self _).trans ((U 1).norm_coe_le_norm _)

theorem approx_error (ha : a.IsAdmissible) (h : Channels a c) (he : ‖e‖ = 1)
    (S : Samples a e U) (H : accurate a c m M d hd e ε)
    (hl : 0 ≤ l) (v : E) (z : Fin (m+1) → ℝ) {b : ℝ}
    (hb : 0 ≤ b) (B : ∀ s, |v s-z (pick d m s)| ≤ b) :
    ‖l • U v - approx a c m M d hd l z‖ ≤ l*‖U 1‖*b + l*ε*‖z‖ := by
  have ep : 0 ≤ ε := (integral_nonneg (fun _ => abs_nonneg _)).trans (H.2 0).le
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro s
  rw [ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,Real.norm_eq_abs]
  exact (abs_sub_le _ (exactStep a e d l z s) _).trans (add_le_add
    (exact_gap ha h he S hl v z hb B s) (approx_gap ha e hl z (H.2 s)))

end Rows.Geo
end

noncomputable section
open TfcTf000 TF079Planar
namespace Rows.Geo.Rates

variable {a : Parameters} {c : ℕ → ℝ} {d t : ℝ}

def q (a : Parameters) (d : ℝ) (M : ℕ) : Vals M :=
  fun j => Spectral079.Gal.Mesh.q (beta a) d j.val

def amp (c : ℕ → ℝ) (a : Parameters) (d : ℝ) (m M : ℕ) (t : ℝ) : Vals M :=
  fun j => t * coefficient (beta a) d m c j.val

lemma hq (a : Parameters) (d : ℝ) (M : ℕ) : ∀ j, 0 ≤ q a d M j :=
  fun _ => (Real.exp_pos _).le

lemma hp (a : Parameters) (d : ℝ) (M : ℕ) : 0 < q a d M 0 := Real.exp_pos _

lemma hl (ha : a.IsAdmissible) (hd : 0 < d) (M : ℕ) : ∀ j, q a d M j < 1 := by
  intro j
  have H := bp ha
  rw [q,Spectral079.Gal.Mesh.q,Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hd

lemma hs (a : Parameters) (hd : 0 < d) (M : ℕ) : ∀ j, j ≠ 0 → q a d M j < q a d M 0 := by
  intro j h
  rw [q,q,Spectral079.Gal.Mesh.q,Spectral079.Gal.Mesh.q,Real.exp_lt_exp]
  apply mul_lt_mul_of_pos_right _ hd
  simp only [Fin.val_zero,Nat.cast_zero,mul_zero,add_zero,neg_lt_neg_iff]
  exact lt_add_of_pos_right _ (mul_pos zero_lt_two (Nat.cast_pos.mpr (Fin.pos_of_ne_zero h)))

lemma ha (h : Channels a c) (d : ℝ) (m M : ℕ) (ht : 0 < t) :
    ∀ j, 0 ≤ amp c a d m M t j :=
  fun _ => mul_nonneg ht.le (mul_nonneg (h.nn _) (Real.exp_pos _).le)

lemma h0 (h : Channels a c) (d : ℝ) (m M : ℕ) (ht : 0 < t) :
    0 < amp c a d m M t 0 :=
  mul_pos ht (mul_pos h.first (Real.exp_pos _))

lemma matrix_entry (a : Parameters) (c : ℕ → ℝ) (m M : ℕ) (hd : 0 < d) (t : ℝ)
    (i j : Fin (m+2)) :
    t * cut (beta a) c M (Spectral079.Gal.Mesh.rad 1 d m i.val)
      (Spectral079.Gal.Mesh.rad 1 d m j.val) =
    ContactShell.coef (q a d M) (amp c a d m M t) i j := by
  rw [entry hd,← Fin.sum_univ_eq_sum_range,mul_left_comm t,ContactShell.coef]
  apply congrArg ((q a d M 0 ^ i.val * q a d M 0 ^ j.val) * ·)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => (mul_assoc t _ _).symm

theorem interior (a : Parameters) (c : ℕ → ℝ) (m M : ℕ) (hd : 0 < d) (t : ℝ)
    (z : Fin (m+1) → ℝ) (i : Fin (m+1)) :
    approx a c m M d hd t z (node hd m i) =
    ∑ j, ContactShell.coef (q a d M) (amp c a d m M t) i.castSucc j.castSucc *
      weight a.N (pick d m) j * z j := by
  rw [approx_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← matrix_entry a c m M hd t i.castSucc j.castSucc]
  rfl

theorem edge (a : Parameters) (c : ℕ → ℝ) (m M : ℕ) (hd : 0 < d) (t : ℝ)
    (z : Fin (m+1) → ℝ) :
    approx a c m M d hd t z 1 =
    ∑ i : Fin (m+1), ContactShell.coef (q a d M) (amp c a d m M t)
      i.castSucc (Fin.last (m+1)) * weight a.N (pick d m) i * z i := by
  rw [approx_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← matrix_entry a c m M hd t i.castSucc (Fin.last (m+1)),Fin.val_last,
    Spectral079.Gal.Mesh.last]
  have S : ∀ x : ℝ, cut (beta a) c M x 1 = cut (beta a) c M 1 x := by
    intro x
    unfold cut
    rw [min_comm,max_comm]
  rw [S]
  rfl

end Rows.Geo.Rates
end

noncomputable section
open MeasureTheory Filter Topology Set Metric Spectral079 Spectral079.Chart
namespace ContactPatch

section Error
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {δ : ℝ}

lemma two_mul (c k u v : ℝ) :
    2*c*(u*v-k*v) ≤ |k-u| *c^2 + |k-u| *v^2 := by
  have hh : 2 * |c| * |v| ≤ c^2 + v^2 := by
    nlinarith only [sq_nonneg (|c|-|v|),sq_abs c,sq_abs v]
  apply (le_abs_self _).trans
  rw [← sub_mul,abs_mul,abs_mul,abs_mul,abs_sub_comm,abs_of_pos two_pos]
  linarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg (k-u))]

lemma row_error {k u f : X → ℝ} (c : ℝ) (hk : Integrable k μ)
    (hu : Integrable u μ) (hf : AEStronglyMeasurable f μ)
    {C : ℝ} (hb : ∀ y, ‖f y‖ ≤ C) (hr : (∫ y, |k y-u y| ∂μ) ≤ δ) :
    2*c*((∫ y, u y*f y ∂μ) - ∫ y, k y*f y ∂μ) ≤
      δ*c^2 + ∫ y, |k y-u y| * (f y)^2 ∂μ := by
  have hf' := Eventually.of_forall (f:=ae μ) hb
  have hi : Integrable (fun y => |k y-u y|) μ := (hk.sub hu).abs
  have hs : Integrable (fun y => u y*f y - k y*f y) μ :=
    (hu.mul_bdd hf hf').sub (hk.mul_bdd hf hf')
  have ht : Integrable (fun y => |k y-u y| * (f y)^2) μ := by
    apply hi.mul_bdd (hf.pow 2) (c:=C^2)
    filter_upwards with y
    rw [Pi.pow_apply,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb y) 2
  have hh : (∫ y, 2*c*(u y*f y-k y*f y) ∂μ) ≤
      ∫ y, |k y-u y| *c^2 + |k y-u y| *(f y)^2 ∂μ :=
    integral_mono_ae (hs.const_mul _) ((hi.mul_const _).add ht)
      (Eventually.of_forall fun y => two_mul c _ _ _)
  rw [integral_const_mul, integral_sub (hu.mul_bdd hf hf') (hk.mul_bdd hf hf'),
    integral_add (hi.mul_const _) ht, integral_mul_const] at hh
  exact hh.trans (add_le_add_left (mul_le_mul_of_nonneg_right hr (sq_nonneg _)) _)

variable [IsFiniteMeasure μ]

lemma column_error {k u : X → X → ℝ} {f : X → ℝ}
    (hm : Measurable (fun z : X × X => k z.1 z.2))
    (hm' : Measurable (fun z : X × X => u z.1 z.2))
    (hs : ∀ x y, k x y = k y x) (hs' : ∀ x y, u x y = u y x)
    (hk : ∀ᵐ x ∂μ, Integrable (k x) μ) (hu : ∀ x, Integrable (u x) μ)
    (hr : ∀ᵐ x ∂μ, (∫ y, |k x y-u x y| ∂μ) ≤ δ)
    (hf : Integrable (fun y => (f y)^2) μ) :
    Integrable (fun x => ∫ y, |k x y-u x y| * (f y)^2 ∂μ) μ ∧
      (∫ x, ∫ y, |k x y-u x y| * (f y)^2 ∂μ ∂μ) ≤ (∫ x, δ * (f x)^2 ∂μ) := by
  let R (x y : X) := |k x y-u x y|
  have sym (x y) : R x y = R y x := by unfold R; rw [hs x y,hs' x y]
  have hR : RowData μ R (|δ|+1) := by
    refine ⟨(hm.sub hm').abs,fun _ _ => abs_nonneg _,sym,by positivity,?_⟩
    filter_upwards [hk,hr] with x hi h
    exact ⟨(hi.sub (hu x)).abs,h.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))⟩
  have hi := hR.pair hf
  refine ⟨hi.integral_prod_left,?_⟩
  change (∫ x, ∫ y, R x y * (f y)^2 ∂μ ∂μ) ≤ _
  rw [integral_integral_swap hi]
  apply integral_mono_ae hi.integral_prod_right (hf.const_mul δ)
  filter_upwards [hr] with y hy
  rw [integral_mul_const, show (fun x => R x y) = R y from funext (fun x => sym x y)]
  exact mul_le_mul_of_nonneg_right hy (sq_nonneg _)

lemma comparison {k u : X → X → ℝ} {f b a q w : X → ℝ} {C : ℝ}
    (hm : Measurable (fun z : X × X => k z.1 z.2))
    (hm' : Measurable (fun z : X × X => u z.1 z.2))
    (hs : ∀ x y, k x y = k y x) (hs' : ∀ x y, u x y = u y x)
    (hk : ∀ᵐ x ∂μ, Integrable (k x) μ) (hu : ∀ x, Integrable (u x) μ)
    (hr : ∀ᵐ x ∂μ, (∫ y, |k x y-u x y| ∂μ) ≤ δ)
    (hd : ∀ᵐ x ∂μ, a x - b x ≤ δ)
    (hf : MemLp f 2 μ) (hb : ∀ x, ‖f x‖ ≤ C)
    (hq : Integrable q μ) (hw : Integrable w μ)
    (hq' : ∀ᵐ x ∂μ, q x = f x * (a x * f x - ∫ y, k x y * f y ∂μ))
    (hw' : ∀ᵐ x ∂μ, w x = f x * ((b x + 2*δ) * f x - ∫ y, u x y * f y ∂μ)) :
    (∫ x, q x ∂μ) ≤ ∫ x, w x ∂μ := by
  have hf2 : Integrable (fun x => (f x)^2) μ := hf.integrable_sq
  obtain ⟨hi,hc⟩ := column_error hm hm' hs hs' hk hu hr hf2
  have hh : (∫ x, 2 * q x + δ * (f x)^2 ∂μ) ≤
      ∫ x, 2 * w x + (∫ y, |k x y-u x y| * (f y)^2 ∂μ) ∂μ := by
    apply integral_mono_ae ((hq.const_mul _).add (hf2.const_mul _)) ((hw.const_mul _).add hi)
    filter_upwards [hk,hr,hd,hq',hw'] with x hx hy hz hx' hy'
    simp only [Pi.add_apply,hx',hy']
    linarith only [mul_le_mul_of_nonneg_right hz (sq_nonneg (f x)),
      row_error (f x) hx (hu x) hf.aestronglyMeasurable hb hy]
  rw [integral_add (hq.const_mul _) (hf2.const_mul _),
    integral_add (hw.const_mul _) hi,integral_const_mul 2, integral_const_mul 2] at hh
  linarith only [hh,hc]

end Error

variable {N d : ℕ} {i : Space N → Fin d}
variable {D : E} {b : Fin d → ℝ} {δ : ℝ}
variable {K : Space N → Space N → ℝ} {L : Fin d → Fin d → ℝ}
variable {T : Gal.H N 1 →L[ℝ] Gal.H N 1}

def weight (i : Space N → Fin d) (j : Fin d) :=
  (coreMeasure N 1).real {x | i x = j}

lemma mem (hi : Measurable i) (z : Fin d → ℝ) :
    MemLp (fun x => z (i x)) 2 (coreMeasure N 1) := by
  obtain ⟨B,hB⟩ := Finite.exists_le (fun j => ‖z j‖)
  exact MemLp.of_bound ((measurable_of_finite z).comp hi).aestronglyMeasurable B
    (Eventually.of_forall fun x => hB (i x))

def vector (hi : Measurable i) (hr : ∃ j : ℝ → Fin d, ∀ x, i x = j ‖x‖)
    (z : Fin d → ℝ) : Gal.H N 1 := by
  refine ⟨(mem hi z).toLp _,?_⟩
  obtain ⟨j,hj⟩ := hr
  refine ⟨fun r => z (j r),?_⟩
  filter_upwards [(mem hi z).coeFn_toLp] with x hx
  exact hx.trans (congrArg z (hj x))

lemma vector_ae (hi : Measurable i) (hr : ∃ j : ℝ → Fin d, ∀ x, i x = j ‖x‖)
    (z : Fin d → ℝ) :
    ∀ᵐ x ∂coreMeasure N 1, (vector hi hr z).val x = z (i x) :=
  (mem hi z).coeFn_toLp

def step (hi : Measurable i) (hr : ∃ j : ℝ → Fin d, ∀ x, i x = j ‖x‖) :
    (Fin d → ℝ) →ₗ[ℝ] Gal.H N 1 where
  toFun := vector hi hr
  map_add' z w := by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [vector_ae hi hr z,vector_ae hi hr w,vector_ae hi hr (z+w),
      Lp.coeFn_add (vector hi hr z).val (vector hi hr w).val] with x hz hw ha hs
    rw [ha,Submodule.coe_add,hs, Pi.add_apply,Pi.add_apply,hz,hw]
  map_smul' c z := by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [vector_ae hi hr z,vector_ae hi hr (c • z),
      Lp.coeFn_smul c (vector hi hr z).val] with x hz hc hs
    change (vector hi hr (c • z)).val x = (c • (vector hi hr z).val) x
    rw [hc,hs,Pi.smul_apply,Pi.smul_apply,hz]

lemma cells (hi : Measurable i) (z : Fin d → ℝ) :
    (∫ x, z (i x) ∂coreMeasure N 1) = ∑ j, weight i j * z j := by
  let μ := coreMeasure N 1
  let s (j) := {x | i x = j}
  have hs (j) : MeasurableSet (s j) := measurableSet_eq_fun hi measurable_const
  let v (j) := (s j).indicator (fun _ => z j)
  have hv (j) : Integrable (v j) μ := (integrable_const _).indicator (hs j)
  have he (x) : z (i x) = ∑ j, v j x := by
    rw [Finset.sum_eq_single (i x)]
    · exact (indicator_of_mem (show x ∈ s (i x) from rfl) (fun _ => z (i x))).symm
    · intro j _ hj
      exact indicator_of_notMem (show x ∉ s j from Ne.symm hj) (fun _ => z j)
    · simp
  calc
    _ = ∫ x, ∑ j, v j x ∂μ := integral_congr_ae (Eventually.of_forall he)
    _ = _ := by
      rw [integral_finsetSum _ (fun j _ => hv j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold v
      rw [integral_indicator (hs j),setIntegral_const,smul_eq_mul]
      rfl

def image (i : Space N → Fin d) (L : Fin d → Fin d → ℝ) (z : Fin d → ℝ) (j : Fin d) :=
  ∑ k, L j k * weight i k * z k

lemma row_sum (hi : Measurable i) (L : Fin d → Fin d → ℝ) (z : Fin d → ℝ) (j : Fin d) :
    (∫ y, L j (i y)*z (i y) ∂coreMeasure N 1) = image i L z j := by
  have h := cells hi (fun k => L j k * z k)
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma eval_step (hi : Measurable i) (hr : ∃ j : ℝ → Fin d, ∀ x, i x = j ‖x‖)
    (z : Fin d → ℝ) :
    ∀ᵐ x ∂coreMeasure N 1, (step hi hr z).val x = z (i x) :=
  vector_ae hi hr z

theorem test (hi : Measurable i) (hr : ∃ j : ℝ → Fin d, ∀ x, i x = j ‖x‖)
    (hK : Measurable (fun z : Space N × Space N => K z.1 z.2))
    (hKs : ∀ x y, K x y = K y x) (hLs : ∀ j k, L j k = L k j)
    (hint : ∀ᵐ x ∂coreMeasure N 1, Integrable (K x) (coreMeasure N 1))
    (hrow : ∀ᵐ x ∂coreMeasure N 1,
      (∫ y, |K x y - L (i x) (i y)| ∂coreMeasure N 1) ≤ δ)
    (hD : ∀ᵐ x ∂coreMeasure N 1, D (coord x) - b (i x) ≤ δ)
    (hT : ∀ f, ∀ᵐ x ∂coreMeasure N 1, (T f).val x =
        ∫ y, K x y * f.val y ∂coreMeasure N 1) (z : Fin d → ℝ) :
    inner ℝ (step hi hr z) ((ContactQuadratic.mult N D - T) (step hi hr z)) ≤
      ∑ j, weight i j * z j * ((b j+2*δ)*z j - ∑ k, L j k * weight i k * z k) := by
  let μ := coreMeasure N 1
  let v := step hi hr z
  let A := ContactQuadratic.mult N D - T
  let q (x : Space N) := v.val x * (A v).val x
  let B (j : Fin d) := z j * ((b j+2*δ)*z j - image i L z j)
  let U (x y : Space N) := L (i x) (i y)
  have hiU (x) : Integrable (U x) μ := (mem hi (L (i x))).integrable (by norm_num)
  have hm : Measurable (fun z : Space N × Space N => U z.1 z.2) :=
    (measurable_of_finite (fun z : Fin d × Fin d => L z.1 z.2)).comp
      ((hi.comp measurable_fst).prodMk (hi.comp measurable_snd))
  have hs : ∀ x y, U x y = U y x := fun _ _ => hLs _ _
  have hq : Integrable q μ := (Lp.memLp v.val).integrable_mul (Lp.memLp (A v).val)
  have hw : Integrable (fun x => B (i x)) μ := (mem hi B).integrable (by norm_num)
  have hv : ∀ᵐ x ∂μ, v.val x = z (i x) := eval_step hi hr z
  have hv' : ∀ᵐ x ∂μ, q x = z (i x) *
      (D (coord x) * z (i x) - ∫ y, K x y * z (i y) ∂μ) := by
    filter_upwards [hv,hT v,ContactQuadratic.mult_ae N D v,
      Lp.coeFn_sub (ContactQuadratic.mult N D v).val (T v).val] with x hx hk hd ha
    have he : (∫ y, K x y * v.val y ∂μ) = ∫ y, K x y * z (i y) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hv] with y hy
      rw [hy]
    change v.val x * ((ContactQuadratic.mult N D v).val - (T v).val) x = _
    rw [ha,Pi.sub_apply,hd,hk,hx,he]
  have hw' : ∀ᵐ x ∂μ, B (i x) = z (i x) *
      ((b (i x) + 2*δ) * z (i x) - ∫ y, U x y * z (i y) ∂μ) := by
    filter_upwards with x
    unfold B U
    rw [row_sum hi L z (i x)]
  obtain ⟨C,hC⟩ := Finite.exists_le (fun j => ‖z j‖)
  have hh := comparison (a:=fun x => D (coord x)) (b:=fun x => b (i x))
    hK hm hKs hs hint hiU hrow hD (mem hi z) (fun x => hC (i x)) hq hw hv' hw'
  change inner ℝ v.val (A v).val ≤ _
  rw [MeasureTheory.L2.inner_def]
  simp only [Real.inner_apply]
  refine hh.trans_eq ((cells hi B).trans ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold B image
  rw [mul_assoc]

theorem transfer (hi : Measurable i) (hr : ∃ j : ℝ → Fin d, ∀ x, i x = j ‖x‖)
    (hK : Measurable (fun z : Space N × Space N => K z.1 z.2))
    (hKs : ∀ x y, K x y = K y x) (hLs : ∀ j k, L j k = L k j)
    (hint : ∀ᵐ x ∂coreMeasure N 1, Integrable (K x) (coreMeasure N 1))
    (hrow : ∀ᵐ x ∂coreMeasure N 1,
      (∫ y, |K x y - L (i x) (i y)| ∂coreMeasure N 1) ≤ δ)
    (hD : ∀ᵐ x ∂coreMeasure N 1, D (coord x) - b (i x) ≤ δ)
    (hT : ∀ f, ∀ᵐ x ∂coreMeasure N 1, (T f).val x =
        ∫ y, K x y * f.val y ∂coreMeasure N 1)
    (φ : Gal.H N 1 →ₗ[ℝ] ℝ)
    (hφ : ∀ x, φ x = 0 → 0 ≤ inner ℝ x ((ContactQuadratic.mult N D - T) x)) :
    ∃ ψ : (Fin d → ℝ) →ₗ[ℝ] ℝ, ∀ z, ψ z = 0 →
      0 ≤ ∑ j, weight i j * z j * ((b j+2*δ)*z j - ∑ k, L j k * weight i k * z k) :=
  ⟨φ.comp (step hi hr),fun z hz =>
    (hφ _ hz).trans (test hi hr hK hKs hLs hint hrow hD hT z)⟩

end ContactPatch
end

noncomputable section
open MeasureTheory Filter Topology Set Metric Spectral079 Spectral079.Chart
open TfcTf000 (Parameters rieszKernel)
namespace ContactPatch

variable {a : Parameters} {c : ℕ → ℝ} {e : Space a.N} {t δ : ℝ}
variable {T : Gal.H a.N 1 →L[ℝ] Gal.H a.N 1}

def kernel (a : Parameters) (c : ℕ → ℝ) (t : ℝ) (x y : Space a.N) : ℝ :=
  t * ∑' j, Gal.term (Rows.beta a) c (min ‖x‖ ‖y‖) (max ‖x‖ ‖y‖) j

theorem kernel_symmetric (a : Parameters) (c : ℕ → ℝ) (t : ℝ) (x y : Space a.N) :
    kernel a c t x y = kernel a c t y x := by
  unfold kernel
  rw [min_comm ‖x‖ ‖y‖,max_comm ‖x‖ ‖y‖]

theorem kernel_meas (a : Parameters) (c : ℕ → ℝ) (t : ℝ) :
    Measurable (fun z : Space a.N × Space a.N => kernel a c t z.1 z.2) := by
  unfold kernel
  apply measurable_const.mul
  apply Measurable.tsum
  intro j
  unfold Gal.term
  fun_prop

theorem kernel_row (ha : a.IsAdmissible) (hc : Rows.Channels a c)
    (he : ‖e‖ = 1) (t : ℝ) (x : Space a.N) :
    ∀ᵐ y ∂coreMeasure a.N 1, kernel a c t x y = t * Rows.K a e ‖x‖ y := by
  filter_upwards [Gal.norm_ne ha.1 1 0, Gal.norm_ne ha.1 1 ‖x‖] with y hy hy'
  have hp := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
  exact congrArg (t * ·) (hc.sums e he ‖x‖ (norm_nonneg _) y hp hy').tsum_eq

theorem kernel_integrable (ha : a.IsAdmissible) (hc : Rows.Channels a c)
    (he : ‖e‖ = 1) (t : ℝ) (x : Space a.N) :
    Integrable (kernel a c t x) (coreMeasure a.N 1) :=
  ((Rows.mean_integral ha e ‖x‖).1.const_mul t).congr
    (EventuallyEq.symm (kernel_row ha hc he t x))

theorem kernel_act (ha : a.IsAdmissible) (hc : Rows.Channels a c) (t : ℝ)
    (hT : Acts 1 (rieszKernel a.N a.alpha) T) (f : Gal.H a.N 1) :
    ∀ᵐ x ∂coreMeasure a.N 1, ((t • T) f).val x =
      ∫ y, kernel a c t x y * f.val y ∂coreMeasure a.N 1 := by
  filter_upwards [Gal.mean_rows ha.1 ha.alpha_pos ha.alpha_lt_N f, hT f,
    Lp.coeFn_smul t (T f).val,Gal.norm_ne ha.1 1 0] with x hmean htx hs hn
  let u := ‖x‖⁻¹ • x
  have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
  have hu : ‖u‖ = 1 := by
    rw [show u = ‖x‖⁻¹ • x from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hpos).le,
      inv_mul_cancel₀ hn]
  have he : ‖x‖ • u = x := smul_inv_smul₀ hn x
  change (T f).val x = Osc.field a.alpha 1 f.val x at htx
  change (t • (T f).val) x = _
  rw [hs,Pi.smul_apply,smul_eq_mul,htx,← hmean.2,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [kernel_row ha hc hu t x] with y hy
  rw [hy,Rows.K,he,mul_assoc]

variable {d : ℕ} {p : Segment → Fin d} {L : Fin d → Fin d → ℝ} {D : E} {b : Fin d → ℝ}

theorem transfer_real (ha : a.IsAdmissible) (hc : Rows.Channels a c) (he : ‖e‖ = 1)
    (hp : Measurable p) (hs : ∀ j k, L j k = L k j)
    (hrow : ∀ r : Segment, (∫ y, |t * Rows.K a e r y - L (p r) (p (coord y))|
      ∂coreMeasure a.N 1) ≤ δ)
    (hD : ∀ r : Segment, D r - b (p r) ≤ δ)
    (hT : Acts 1 (rieszKernel a.N a.alpha) T)
    (φ : Gal.H a.N 1 →ₗ[ℝ] ℝ)
    (hφ : ∀ x, φ x = 0 → 0 ≤ inner ℝ x ((ContactQuadratic.mult a.N D - t • T) x)) :
    let w := weight (fun x : Space a.N => p (coord x))
    ∃ ψ : (Fin d → ℝ) →ₗ[ℝ] ℝ, ∀ z, ψ z = 0 →
      0 ≤ ∑ j, w j * z j * ((b j+2*δ)*z j - ∑ k, L j k * w k * z k) := by
  let i := fun x : Space a.N => p (coord x)
  have hi : Measurable i := hp.comp coord_cont.measurable
  have hr : ∃ j : ℝ → Fin d, ∀ x, i x = j ‖x‖ :=
    ⟨fun r => p (ContactBody.clamp r),fun x => congrArg p (ContactBody.clamp_norm x).symm⟩
  have hrows : ∀ᵐ x ∂coreMeasure a.N 1,
      (∫ y, |kernel a c t x y - L (i x) (i y)| ∂coreMeasure a.N 1) ≤ δ := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hx' : (coord x : ℝ) = ‖x‖ := min_eq_left (mem_ball_zero_iff.mp hx).le
    refine le_trans (integral_congr_ae ?_).le (hrow (coord x))
    filter_upwards [kernel_row ha hc he t x] with y hy
    rw [hy,hx']
  exact transfer hi hr (kernel_meas a c t) (kernel_symmetric a c t) hs
    (Eventually.of_forall (kernel_integrable ha hc he t)) hrows
    (Eventually.of_forall fun x => hD (coord x)) (kernel_act ha hc t hT) φ hφ

end ContactPatch
end

noncomputable section
open Spectral079 Spectral079.Chart Filter Topology MeasureTheory
open Spectral079.Gal.Mesh (step step_pos size)
open Rows Rows.Geo
open ContactSecant (makeL makeF makeF_law makeL_jet)
namespace Contact.View
variable {a : TfcTf000.Parameters} (v : View a) {p : Continue.T} {f : E}
variable {m M : ℕ} {c : ℕ → ℝ} {d t δ ε : ℝ} {hd : 0 < d}

lemma plane0 (hg : v.good p f) :
    ∃ φ : Gal.H a.N 1 →ₗ[ℝ] ℝ, ∀ x, φ x = 0 →
      0 ≤ inner ℝ x ((ContactQuadratic.mult a.N (v.weight (p,f)) - v.lam p f • v.T) x) := by
  let u := ContactBody.lift a.N (v.force (p,f))
  refine ⟨(innerSL ℝ u).toLinearMap,fun x h => ?_⟩
  change inner ℝ (ContactBody.lift a.N (v.force (p,f))) x = 0 at h
  have q := (v.good_iff.mp hg).2.2.2.2 x
  unfold action ContactQuadratic.operator at q
  rw [ContactQuadratic.rank_form,h,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at q
  exact q

lemma row_error (H : accurate a c m M d hd v.e ε) (ht : 0 < t) (h : t*ε ≤ δ) (r : Segment) :
    (∫ y, |t * Rows.K a v.e r y - t * cut (beta a) c M (node hd m (pick d m r))
      (node hd m (pick d m (coord y)))| ∂coreMeasure a.N 1) ≤ δ := by
  simp only [← mul_sub,abs_mul,abs_of_pos ht,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (H.1 r).le ht.le).trans h

lemma build (hg : v.good p f) (hc : Channels a c)
    (H : accurate a c m M d hd v.e ε) (he : v.lam p f*ε ≤ δ)
    (oscD : ∀ r, |v.weight (p,f) r - v.weight (p,f) (node hd m (pick d m r))| ≤ δ) :
    ∃ ψ : (Fin (m+1) → ℝ) →ₗ[ℝ] ℝ, ∀ z, ψ z = 0 →
      0 ≤ ∑ i, Rows.Geo.weight a.N (pick d m) i * z i *
        ((v.weight (p,f) (node hd m i)+2*δ)*z i - Rows.Geo.approx a c m M d hd
          (v.lam p f) z (node hd m i)) := by
  let L (j k : Fin (m+1)) :=
    v.lam p f * cut (beta a) c M (node hd m j) (node hd m k)
  have hs (j k) : L j k = L k j := by
    unfold L cut
    rw [min_comm,max_comm]
  obtain ⟨φ,hφ⟩ := v.plane0 hg
  exact ContactPatch.transfer_real (b:=fun i => v.weight (p,f) (node hd m i))
    v.ha hc v.he (measurable_pick d m) hs (v.row_error H ((v.state hg).pos v.ha) he)
    (fun r => (le_abs_self _).trans (oscD r)) v.acts φ hφ

lemma supply (hg : v.good p f) (δ : ℝ) (hδ : 0 < δ) :
    Nonempty (Raw.Nice (v.lam p f • v.U) (v.weight (p,f)) (v.lam p f * ‖v.U 1‖) δ) := by
  obtain ⟨c,hc⟩ := Rows.generate v.ha v.h2
  let t := v.lam p f
  have ht : 0 < t := (v.state hg).pos v.ha
  let D := v.weight (p,f)
  let ε := δ/(2*t)
  have he : 0 < ε := by unfold ε; positivity
  have e1 : 2*t*ε = δ := mul_div_cancel₀ _ (by positivity : 2*t ≠ 0)
  have e2 : t*ε ≤ δ := by linarith only [e1,mul_pos ht he]
  obtain ⟨b,hb,B⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous D.continuous) δ hδ
  obtain ⟨M,hM⟩ := (Rows.Geo.eventually_accurate v.ha hc v.he he).exists
  obtain ⟨n,H,h⟩ := (hM.and (sample_fine (lt_min hδ (half_pos hb)))).exists
  let m := size n
  let d := step n
  have hd : 0 < d := step_pos n
  have fine (s : Segment) : dist s (node hd m (pick d m s)) ≤ min δ (b/2) :=
    (dist_comm ..).trans_le (h s)
  have od (s : Segment) : |D s - D (node hd m (pick d m s))| ≤ δ := by
    rw [← Real.dist_eq]
    exact (B (((fine s).trans (min_le_right _ _)).trans_lt (half_lt_self hb))).le
  let raw : Raw.Model D δ := {
    d := m+1
    k := M
    q := Rates.q a d M
    a := Rates.amp c a d m M t
    hq := Rates.hq a d M
    hp := Rates.hp a d M
    hl := Rates.hl v.ha hd M
    hs := Rates.hs a hd M
    ha := Rates.ha hc d m M ht
    h0 := Rates.h0 hc d m M ht
    r := node hd m
    inc := strictMono_node hd m
    nonempty := inferInstance
    w := Rows.Geo.weight a.N (pick d m)
    pos := Rows.Geo.weight_pos v.ha.1 hd m
    H := Rows.Geo.approx a c m M d hd t
    interior := Rates.interior a c m M hd t
    edge := Rates.edge a c m M hd t
    plane := v.build hg hc H e2 od
  }
  refine ⟨⟨raw,pick d m,pick_node hd m,?_,od,?_,fun s => (fine s).trans (min_le_left _ _)⟩⟩
  · intro s z
    exact (approx_oscillation v.ha H ht.le z s).trans_eq (congrArg (· * ‖z‖) e1)
  intro g z e he h
  exact (approx_error v.ha hc v.he v.hU H ht.le g z he h).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right e2 (norm_nonneg z)))

lemma negative (hg : v.good p f) (hp : p ≠ 1) :
    ∀ r, (v.weight (p,f)*f - (v.lam p f • v.U) f) r < 0 := by
  have s := v.state hg
  have eq : makeF (low a p) (high a p) f = (v.lam p f • v.U) f := s.force
  intro r
  change makeL (low a p) (high a p) f r * f r - (v.lam p f • v.U) f r < 0
  rw [← eq,makeL_jet (v.lowL p) _ (s.floor r),makeF_law (v.lowL p) _ (s.floor r)]
  exact Raw.diff_neg (v.lowS hp) (v.lowL p) (v.highL p) (v.highU p)
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le (s.floor r)) _)

theorem sampled (hg : v.good p f) (hp : p ≠ 1) : v.approx p f := by
  obtain ⟨_,W,act,_⟩ := v.uncorrected hg hp
  have ht : 0 < v.lam p f := (v.state hg).pos v.ha
  exact Raw.link (mul_nonneg ht.le (norm_nonneg (v.U 1))) (v.supply hg) (v.weight_pos hg)
    W act (v.lowL p) (v.state hg).floor (v.strict hg) (v.negative hg hp)

end Contact.View
end

theorem Contact.nightSector_of_approx
    (app : ∀ {a : TfcTf000.Parameters} (v : Contact.View a),
      ∀ p f, v.good p f → p ≠ 1 → v.approx p f) : (by
    classical
    exact
    ∀ (N : ℕ) (α p q : ℝ),
      0 < N → 0 < α → α < (N : ℝ) → 1 + α / (N : ℝ) < p →
      2 * (N : ℝ) * p / ((N : ℝ) + α) < q →
      α < 2 → 2 < p → q ≤ 2*p →
    let X := EuclideanSpace ℝ (Fin N);
    let K : X → ℝ := fun z => if z = 0 then 0 else
      Real.Gamma (((N : ℝ) - α) / 2) /
        (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
    let potential : (X → ℝ) → X → ℝ := fun u x =>
      ∫ y : X, K (x-y) * |u y|^p;
    let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
    let C : (X → ℝ) → ℝ := fun u =>
      (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
    let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
    let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
    let admissible : (X → ℝ) → Prop := fun u =>
      MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
        ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
    let ground : (X → ℝ) → Prop := fun u =>
      admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
      (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
      (∀ w, admissible w → E u ≤ E w);
    ∀ u v : X → ℝ, ground u → ground v →
      ∃ a : X, ∀ᵐ x ∂MeasureTheory.volume, u x = v (x-a)) := by
  classical
  intro N α p q hN hα hαN hlow hl h2 hp hq X K potential D C E P admissible ground u v hu hv
  let a : TfcTf000.Parameters := ⟨N, α, p, q⟩
  have hlow' : ((N : ℝ) + α) / (N : ℝ) < p := by
    rw [add_div, div_self (hα.trans hαN).ne']
    exact hlow
  have ha : a.IsAdmissible := ⟨hN, hα, hαN, hlow', hl⟩
  have he (w : X → ℝ) : TfcTf000.pohozaev a w = P w :=
    TfcTf000.pohozaev_eq_localEnergy a w
  have ofGround (w : X → ℝ) (hw : ground w) : TfcTf000.IsGroundState a w := by
    obtain ⟨⟨hm, hlq, hn, hP⟩, hpos, heq, hmin⟩ := hw
    exact ⟨ha, ⟨⟨hm, hlq⟩, hpos, hn, heq⟩, ⟨⟨hm, hlq⟩, hn, (he w).trans hP⟩,
      fun z hz => hmin z ⟨hz.1.1, hz.1.2, hz.2.1, (he z).symm.trans hz.2.2⟩⟩
  exact Contact.reduction ha h2 hp hq (fun t => t.path_unique (app t))
    (ofGround u hu) (ofGround v hv)

theorem Conjectures.Tfc.NightSector :
(by
    classical
    exact
    ∀ (N : ℕ) (α p q : ℝ),
      0 < N → 0 < α → α < (N : ℝ) → 1 + α / (N : ℝ) < p →
      2 * (N : ℝ) * p / ((N : ℝ) + α) < q →
      α < 2 → 2 < p → q ≤ 2*p →
    let X := EuclideanSpace ℝ (Fin N);
    let K : X → ℝ := fun z => if z = 0 then 0 else
      Real.Gamma (((N : ℝ) - α) / 2) /
        (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
    let potential : (X → ℝ) → X → ℝ := fun u x =>
      ∫ y : X, K (x-y) * |u y|^p;
    let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
    let C : (X → ℝ) → ℝ := fun u =>
      (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
    let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
    let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
    let admissible : (X → ℝ) → Prop := fun u =>
      MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
        ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
    let ground : (X → ℝ) → Prop := fun u =>
      admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
      (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
      (∀ w, admissible w → E u ≤ E w);
    ∀ u v : X → ℝ, ground u → ground v →
      ∃ a : X, ∀ᵐ x ∂MeasureTheory.volume, u x = v (x-a))

  := Contact.nightSector_of_approx (fun v _ _ hg hp => v.sampled hg hp)
