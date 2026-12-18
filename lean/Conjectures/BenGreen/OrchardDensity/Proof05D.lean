import Conjectures.BenGreen.OrchardDensity.Proof05C

noncomputable section
section
section SourceMomentShift
open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Moment
variable {σ : Type*}

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem test_eq (ρ : ℝ) (d : ℕ) (m : ℝ) (p : Poly) :
    test ρ d m p = weighted ρ (shift ρ m (d+1) p) := by
  rw [test,shift_spec,cut_shell]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem degree_shell (ρ : ℝ) : (shell ρ).totalDegree ≤ 2 := by
  apply (totalDegree_sub _ _).trans
  apply max_le
  · exact (totalDegree_sub _ _).trans (by rw [totalDegree_C,totalDegree_X_pow]; decide)
  · exact (totalDegree_X_pow _ _).le
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem degree_part (ρ : ℝ) (i : Fin 2) (n : ℕ) (p : Poly) :
    (part ρ i n p).totalDegree ≤ p.totalDegree + 1 := by
  apply (totalDegree_add _ _).trans
  apply max_le
  · rw [C_mul']
    refine (totalDegree_smul_le _ _).trans ((totalDegree_mul _ _).trans ?_)
    have hd := degree_pderiv i (shell ρ)
    have hs := degree_shell ρ
    omega
  · by_cases hz : p.totalDegree = 0
    · have he : pderiv i p = 0 := by
        rw [totalDegree_eq_zero_iff_eq_C.mp hz,pderiv_C]
      rw [he,mul_zero,totalDegree_zero]
      exact Nat.zero_le _
    · apply (totalDegree_mul _ _).trans
      have hd := degree_pderiv i p
      have hs := degree_shell ρ
      omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem degree_step (ρ m : ℝ) (n : ℕ) (p : Poly) :
    (step ρ m n p).totalDegree ≤ p.totalDegree + 1 := by
  refine (totalDegree_add _ _).trans (max_le (degree_part _ _ _ _) ?_)
  rw [C_mul']
  exact (totalDegree_smul_le _ _).trans (degree_part _ _ _ _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem degree_shift (ρ m : ℝ) (n : ℕ) (p : Poly) :
    (shift ρ m n p).totalDegree ≤ p.totalDegree + n := by
  induction n generalizing p with
  | zero => simp [shift]
  | succ n ih =>
    rw [shift]
    exact (ih _).trans (by have := degree_step ρ m n p; omega)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shift_linear (ρ m : ℝ) (n : ℕ) (p q : Poly) (c : ℝ) :
    shift ρ m n (p+C c*q) = shift ρ m n p + C c * shift ρ m n q := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    have he : step ρ m n (p+C c*q) = step ρ m n p + C c * step ρ m n q := by
      simp only [step,part,map_add,pderiv_C_mul]
      ring
    rw [shift,he,ih,shift,shift]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shift_polynomial (ρ : ℝ) (n : ℕ) (p : Poly) :
    ∃ T : Polynomial Poly, ∀ m : ℝ, shift ρ m n p = T.eval (C m) := by
  induction n generalizing p with
  | zero => exact ⟨Polynomial.C p,fun m => by rw [shift,Polynomial.eval_C]⟩
  | succ n ih =>
    obtain ⟨A,hA⟩ := ih (part ρ 0 n p)
    obtain ⟨B,hB⟩ := ih (part ρ 1 n p)
    refine ⟨A + Polynomial.X * B,fun m => ?_⟩
    rw [shift,step,shift_linear,hA,hB,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem test_as_sum (ρ : ℝ) (d : ℕ) (p : Poly) :
    ∃ (N : ℕ) (q : ℕ → Poly), ∀ m z,
      test ρ d m p z = ∑ j ∈ range N, m^j * weighted ρ (q j) z := by
  obtain ⟨T,hT⟩ := shift_polynomial ρ (d+1) p
  refine ⟨T.natDegree + 1,T.coeff,fun m z => ?_⟩
  rw [test_eq,hT,Polynomial.eval_eq_sum_range,weighted,value,map_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul,map_pow,eval_C,weighted,value]
  ring
end OrchardTriple.FiniteRank.Moment
end
end SourceMomentShift
section SourceMomentSupport
open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Moment
variable {σ : Type*}
open MeasureTheory Filter Topology
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem continuous_value (p : Poly) : Continuous (value p) := by
  apply p.continuous_eval.comp (show Continuous (fun z : Pt => (![z.1,z.2] : Fin 2 → ℝ)) from ?_)
  exact continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem continuous_weight (ρ : ℝ) : Continuous (weight ρ) := by
  unfold weight
  fun_prop
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem continuous_weighted (ρ : ℝ) (p : Poly) : Continuous (weighted ρ p) :=
  (continuous_weight ρ).mul (continuous_value p)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem continuous_test (ρ : ℝ) (d : ℕ) (p : Poly) :
    Continuous (fun w : ℝ × Pt => test ρ d w.1 p w.2) := by
  obtain ⟨N,q,hq⟩ := test_as_sum ρ d p
  simp_rw [hq]
  exact continuous_finsetSum _ fun j _ =>
    (continuous_fst.pow _).mul ((continuous_weighted _ _).comp continuous_snd)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem open_disk (ρ : ℝ) : IsOpen (disk ρ) :=
  isOpen_lt continuous_const (show Continuous (fun z : Pt => ρ^2-z.1^2-z.2^2) by fun_prop)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem disk_bounds {ρ : ℝ} {z : Pt} (hz : z ∈ disk ρ) :
    |z.1| ≤ |ρ| ∧ |z.2| ≤ |ρ| := by
  change 0 < ρ^2-z.1^2-z.2^2 at hz
  rw [← sq_le_sq,← sq_le_sq]
  constructor <;> nlinarith [sq_nonneg z.1,sq_nonneg z.2]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem compact_of_off {ρ : ℝ} {f : Pt → ℝ} (hf : ∀ z ∉ disk ρ, f z = 0) :
    HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (-|ρ|,-|ρ|)) (b := (|ρ|,|ρ|))) ?_
  intro z hz
  have hm : z ∈ disk ρ := by
    by_contra h
    exact hz (hf z h)
  obtain ⟨hu,hv⟩ := disk_bounds hm
  obtain ⟨ha,hb⟩ := abs_le.mp hu
  obtain ⟨hc,hd⟩ := abs_le.mp hv
  exact ⟨⟨ha,hc⟩,hb,hd⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem compact_weighted (ρ : ℝ) (p : Poly) : HasCompactSupport (weighted ρ p) :=
  compact_of_off fun _ hz => weighted_off p hz
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem integrable_weighted (ρ : ℝ) (p : Poly) :
    Integrable (weighted ρ p) volume :=
  (continuous_weighted _ _).integrable_of_hasCompactSupport (compact_weighted _ _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem weight_nonneg (ρ : ℝ) (z : Pt) : 0 ≤ weight ρ z := le_max_left _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem weight_pos {ρ : ℝ} {z : Pt} (hz : z ∈ disk ρ) : 0 < weight ρ z :=
  lt_of_lt_of_le hz (le_max_right _ _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem nonzero_in_disk {ρ : ℝ} (hρ : 0 < ρ) {p : Poly} (hp : p ≠ 0) :
    ∃ z ∈ disk ρ, value p z ≠ 0 := by
  by_contra! hz
  have hl (m : ℝ) : line m 0 p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply infinite_of_mem_nhds (0 : ℝ)
    have hc : Continuous (fun t : ℝ => (t,m*t+0)) := by fun_prop
    have hm : (fun t : ℝ => (t,m*t+0)) 0 ∈ disk ρ := by
      simpa [disk] using sq_pos_of_pos hρ
    refine mem_of_superset ((hc.isOpen_preimage _ (open_disk ρ)).mem_nhds hm) ?_
    intro x hx
    exact (line_eval _ _ _ _).trans (hz _ hx)
  apply hp
  apply value_ext
  rintro ⟨x,y⟩
  have hc : Continuous (fun t => value p (t,y)) :=
    (continuous_value p).comp (continuous_id.prodMk continuous_const)
  have he : ({0} : Set ℝ)ᶜ ⊆ {t | value p (t,y) = 0} := by
    intro t ht
    have e := line_eval (y/t) 0 p t
    rw [hl,Polynomial.eval_zero,add_zero,div_mul_cancel₀ _ (show t ≠ 0 from ht)] at e
    exact e.symm
  rw [value_zero]
  exact closure_minimal he (isClosed_eq hc continuous_const) (dense_compl_singleton 0 x)
end OrchardTriple.FiniteRank.Moment
end
end SourceMomentSupport
section SourceTransverseData
open Finset MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Transverse
open Moment
open Sweep (Off along integral_difference sum_error to_zero close_limit)
variable {C M a ρ ε : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def hit (m h m' h' : ℝ) : Pt :=
  let x := (h'-h)/(m-m')
  (x,m*x+h)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem hit_swap {m h m' h' : ℝ} (hm : m ≠ m') :
    hit m h m' h' = hit m' h' m h := by
  have he : (h-h')/(m'-m) = (h'-h)/(m-m') := by
    rw [← neg_sub h' h,← neg_sub m m',neg_div_neg_eq]
  simp only [hit,he,Prod.mk.injEq,true_and]
  field_simp [sub_ne_zero.mpr hm]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def alongQ (f : Pt → ℝ) (m h : ℝ) (q : Polynomial ℝ) : ℝ :=
  ∫ x : ℝ, f (x,m*x+h) * q.eval x
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
@[simp] theorem alongQ_one (f : Pt → ℝ) (m h : ℝ) :
    alongQ f m h 1 = along f m h := by simp [alongQ,along]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Bounded (C : ℝ) (q : Polynomial ℝ) : Prop :=
  q.natDegree ≤ 2 ∧ ∀ j ≤ 2, |q.coeff j| ≤ C
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Bounded.one (hc : 1 ≤ C) : Bounded C 1 := by
  refine ⟨by simp,fun j _ => ?_⟩
  rw [Polynomial.coeff_one]
  split <;> simp <;> linarith
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Bounded.mono {q : Polynomial ℝ} {D : ℝ} (hq : Bounded C q) (h : C ≤ D) :
    Bounded D q := ⟨hq.1,fun j hj => (hq.2 j hj).trans h⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Coeffs (C : ℝ) := ↥(Metric.closedBall (0 : Fin 3 → ℝ) C)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Bounded.pack {q : Polynomial ℝ} (hq : Bounded C q) : Coeffs C :=
  ⟨fun j => q.coeff j.val, by
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (hq.2 0 (by decide)))).mpr
    intro j
    rw [Real.norm_eq_abs]
    exact hq.2 _ (Nat.le_of_lt_succ j.isLt)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def polyval (v : Coeffs C) (x : ℝ) : ℝ := ∑ j : Fin 3, v.1 j * x^j.val
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Bounded.eval {q : Polynomial ℝ} (hq : Bounded C q) (x : ℝ) :
    polyval hq.pack x = q.eval x := by
  rw [Polynomial.eval_eq_sum_range' (n := 3) (Nat.lt_succ_iff.mpr hq.1)]
  exact Fin.sum_univ_eq_sum_range (fun j => q.coeff j * x^j) 3
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem continuous_polyval (C : ℝ) :
    Continuous (fun w : Coeffs C × ℝ => polyval w.1 w.2) := by
  unfold polyval
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_snd.pow _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem bounded_eval (C M : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ q : Polynomial ℝ, Bounded C q → ∀ x, |x| ≤ M → |q.eval x| ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_univ (X := Coeffs C) |>.prod
    (isCompact_closedBall (0:ℝ) M)).exists_bound_of_continuousOn
      (continuous_polyval C).continuousOn
  refine ⟨max 1 B, zero_lt_one.trans_le (le_max_left _ _),fun q hq x hx => ?_⟩
  rw [← hq.eval,← Real.norm_eq_abs]
  exact (hB (hq.pack,x) ⟨Set.mem_univ _,by rwa [Metric.mem_closedBall,dist_zero_right,
    Real.norm_eq_abs]⟩).trans (le_max_right _ _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Fits (Ω : Set Pt) (M : ℝ) : Prop := ∀ z ∈ Ω, ‖z‖ < M
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Fits.off {Ω : Set Pt} {f : Pt → ℝ} (h : Fits Ω M) (hf : ∀ z ∉ Ω, f z = 0) :
    Off f M :=
  fun z hz => hf z fun h' => (h z h').not_ge hz
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem fits_disk (ρ : ℝ) : Fits (disk ρ) (|ρ|+1) := by
  intro z hz
  obtain ⟨h₁,h₂⟩ := disk_bounds hz
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (max_le h₁ h₂).trans_lt (lt_add_one _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem fits_ball (M : ℝ) : Fits {z | ‖z‖ < M} M := fun _ h => h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem off_graph {f : Pt → ℝ} (h : Off f M) (x y : ℝ) (hx : M ≤ |x|) :
    f (x,y) = 0 := by
  apply h
  rw [Prod.norm_def]
  exact le_max_of_le_left (Real.norm_eq_abs x ▸ hx)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem uniform_family {P : Type*} [MetricSpace P] [CompactSpace P]
    {f : P → Pt → ℝ} (hf : Continuous (Function.uncurry f)) (hs : ∀ p, Off (f p) M) :
    UniformContinuous (Function.uncurry f) := by
  apply HasCompactSupport.uniformContinuous_of_continuous _ hf
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ (X := P) |>.prod (isCompact_closedBall (0 : Pt) M))
  intro w hw
  refine ⟨Set.mem_univ _,?_⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => hw (hs _ _ h.le)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem avg_error {Label : Type*} {I : Finset Label} {R : ℕ} (hr : 0 < R)
    (hc : 0 ≤ C) (hI : (I.card:ℝ) ≤ C*R) {g f f' : Label → ℝ} {e : ℝ} (he : 0 ≤ e)
    (hg : ∀ l ∈ I, |g l| ≤ C) (hf : ∀ l ∈ I, |f l - f' l| ≤ e) :
    |(∑ l ∈ I, g l * f l) / (R:ℝ) - (∑ l ∈ I, g l * f' l) / (R:ℝ)| ≤ C^2 * e := by
  have hp : (0:ℝ) < R := by positivity
  rw [← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  refine (sum_error _ _ _ (C*e) ?_).trans ?_
  · intro l hl
    rw [← mul_sub,abs_mul]
    exact mul_le_mul (hg _ hl) (hf _ hl) (abs_nonneg _) hc
  exact (mul_le_mul_of_nonneg_right hI (mul_nonneg hc he)).trans_eq (by ring)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem integral_error {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasureSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {f g : E → ℝ} (hf : Integrable f) (hg : Integrable g) (hs : Off f M) (ht : Off g M)
    (he : ∀ x, |f x - g x| ≤ ε) :
    |(∫ x, f x) - ∫ x, g x| ≤ ε * volume.real (Metric.closedBall (0:E) M) := by
  rw [← integral_sub hf hg,← Real.norm_eq_abs]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall (0:E) M)]
  · apply norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top
    intro x _
    rw [Real.norm_eq_abs]
    exact he x
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right,not_le] at hx
  rw [hs _ hx.le,ht _ hx.le,sub_self]
end OrchardTriple.FiniteRank.Transverse
end
end SourceTransverseData
section SourceSectionData
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Section
open Moment Transverse
variable {Site Label σ : Type*}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def foot (m h : ℝ) := -m*h/(1+m^2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def rad2 (m h : ℝ) := h^2/(1+m^2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def clearance (L t : ℝ) := 16*(1+L^2)*t^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def carries (a : Site → Fin 3 → Label) (i : Label) (e : Site) : Prop :=
  ∃ r, a e r = i
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Good [Fintype Site] [Fintype Label] (a : Site → Fin 3 → Label)
    (X : Site → ℝ × ℝ) (m h : Label → ℝ) (L sep ρ t c : ℝ) (R : ℕ) : Prop where
  incident : Incident a X m h
  posR : 0 < R
  bounded : ∀ e, (X e).1^2 + (X e).2^2 ≤ 3
  slopes : ∀ i, |m i| ≤ L
  separated : ∀ e r s, r ≠ s → sep ≤ |m (a e r) - m (a e s)|
  pairs : ∀ i j, i ≠ j →
    (Finset.univ.filter fun e => carries a i e ∧ carries a j e).card ≤ 2
  inside : ∀ i, rad2 (m i) (h i) < ρ^2
  rich : ∀ i x, |x - foot (m i) (h i)| ≤ 3*t →
    c*R ≤ ((Finset.univ.filter fun e => carries a i e ∧ |(X e).1 - x| ≤ t).card : ℝ)
  few : ((Finset.univ.filter fun i => ρ^2 - clearance L t ≤ rad2 (m i) (h i)).card : ℝ) ≤
    c*R/10
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Witness [Fintype Label] [Fintype σ] (a : Site → Fin 3 → Label)
    (X : Site → ℝ × ℝ) (m h : Label → ℝ) (v : Label → σ → ℝ)
    (ρ ε : ℝ) (R d : ℕ) (q : Label → Polynomial ℝ) : Prop where
  degree : ∀ i, (q i).natDegree ≤ d
  bounded : ∀ i, Bounded 1 (q i)
  compatible : Compatible a m fun e r => (q (a e r)).eval (X e).1
  orthogonal : ∀ G : σ → Poly, (∀ j, (G j).totalDegree ≤ d+1) →
    (∀ i, (dSlope (m i))^[d+1] (proj (v i) G) = 0) →
    ∑ i, alongQ (weighted ρ (proj (v i) G)) (m i) (h i) (q i) = 0
  energy : ε*R ≤ ∑ i, alongQ (weight ρ) (m i) (h i) ((q i)^2)
end OrchardTriple.FiniteRank.Section
end
end SourceSectionData
end
section
section SourceSweepCore
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Cut (P : B.Physical D) (G : Schedule D.tests) where
  K : ℕ
  big : reachDisk P.A ≤ K
  ρ : ℝ
  t : ℝ
  c : ℝ
  positive : 0 < ρ
  lower : 1 ≤ ρ^2
  upper : ρ^2 ≤ 2
  length : 0 < t
  short : t ≤ 1/2
  density : 0 < c
  thin : margin L t ≤ 1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def badNodes (w : View) (G : Schedule D.tests) (B : Rooted S) (K : ℕ) :=
  (w.nodes B K).filter (fun p => B.bad G w.j p.val)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_bad {p : B.Node} :
    p ∈ badNodes w G B K ↔ p ∈ w.nodes B K ∧ B.bad G w.j p.val := mem_filter
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem bad_nodes_le (w : View) (G : Schedule D.tests) (B : Rooted S) (K : ℕ) :
    ((badNodes w G B K).card:ℝ) ≤
      ∑ p ∈ box w.q (K*w.R), gate (B.bad G w.j p) := by
  rw [gate_sum]
  exact Nat.cast_le.mpr (card_le_card_of_injOn Subtype.val
    (fun p hp => mem_filter.mpr ⟨mem_nodes.mp (mem_bad.mp hp).1,(mem_bad.mp hp).2⟩)
    Subtype.val_injective.injOn)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Survey.bad_limit (s : Survey P G F Y) (K : ℕ) :
    Tendsto (fun i => ((badNodes (Y i) G B K).card:ℝ) / ((Y i).R:ℝ)^2) F (𝓝 0) :=
  squeeze_zero' (.of_forall fun _ => by positivity) (.of_forall fun _ =>
    div_le_div_of_nonneg_right (bad_nodes_le _ _ _ _) (sq_nonneg _)) (s.small K)
namespace Cut
variable (A : Cut P G) (w : View)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def dist2 (l : B.Carrier) := radius2 (B.slope l) (w.off P l)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def band := (w.active G B A.K).filter fun l => |dist2 (P := P) w l - A.ρ^2| ≤ margin L A.t
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def damaged (l : B.Carrier) :=
  (badNodes w G B A.K).filter (B.incident l)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def removed := (w.active G B A.K).filter fun l => A.c * w.R < (A.damaged w l).card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def keep := (w.active G B A.K).filter fun l =>
  dist2 (P := P) w l < A.ρ^2 ∧ l ∉ A.removed w
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def marks := (w.nodes B A.K).filter fun p => B.chosen D p ∧
  len2 (w.site P p) ≤ A.ρ^2 + margin L A.t ∧ ∀ r, B.atRole p r ∈ A.keep w
variable {w}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_band {l : B.Carrier} :
    l ∈ A.band w ↔ l ∈ w.active G B A.K ∧ |dist2 (P := P) w l - A.ρ^2| ≤ margin L A.t :=
  mem_filter
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_keep {l : B.Carrier} :
    l ∈ A.keep w ↔ l ∈ w.active G B A.K ∧
      dist2 (P := P) w l < A.ρ^2 ∧ l ∉ A.removed w := mem_filter
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_removed {l : B.Carrier} :
    l ∈ A.removed w ↔ l ∈ w.active G B A.K ∧ A.c * w.R < (A.damaged w l).card := mem_filter
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_marks {p : B.Node} :
    p ∈ A.marks w ↔ p ∈ w.nodes B A.K ∧ B.chosen D p ∧
      len2 (w.site P p) ≤ A.ρ^2 + margin L A.t ∧ ∀ r, B.atRole p r ∈ A.keep w := mem_filter
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem live {l : B.Carrier} (hl : l ∈ A.keep w) : B.live D l :=
  (mem_active.mp (A.mem_keep.mp hl).1).1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem damages {l : B.Carrier} (hl : l ∈ A.keep w) :
    ((A.damaged w l).card:ℝ) ≤ A.c * w.R := by
  obtain ⟨h,_,hh⟩ := A.mem_keep.mp hl
  exact le_of_not_gt (fun h' => hh (A.mem_removed.mpr ⟨h,h'⟩))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem total_damage (w : View) (I : Finset B.Carrier) :
    ∑ l ∈ I, ((A.damaged w l).card:ℝ) ≤ 4 * ((badNodes w G B A.K).card:ℝ) := by
  let W := badNodes w G B A.K
  have hh (r : Fin 3) : ∑ l ∈ roleSet B I r, ((A.damaged w l).card:ℝ) ≤ (W.card:ℝ) := by
    have hu : ∑ l ∈ roleSet B I r, ∑ p ∈ W, gate (B.incident l p) ≤
        ∑ _p ∈ W, (1:ℝ) := by
      rw [sum_comm]
      apply sum_le_sum
      intro p _
      rw [gate_sum]
      apply Nat.cast_le_one.mpr
      refine card_le_one.mpr fun l hl j hj => ?_
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hl
      obtain ⟨h₃,h₄⟩ := mem_filter.mp hj
      have he := B.incident_role h₂
      have he' := B.incident_role h₄
      rw [(mem_roleSet.mp h₁).2] at he
      rw [(mem_roleSet.mp h₃).2] at he'
      exact he.symm.trans he'
    simpa only [gate_sum,sum_const,nsmul_eq_mul,mul_one,damaged,W] using hu
  rw [role_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show (3:ℝ) ≤ 4 by norm_num) (Nat.cast_nonneg _))
  simpa using sum_le_sum (s := univ) (fun r _ => hh r)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem removed_card (w : View) :
    ((A.removed w).card:ℝ) * (A.c * w.R) ≤ 4 * ((badNodes w G B A.K).card:ℝ) := by
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum (fun l hl => (A.mem_removed.mp hl).2.le)).trans
    (A.total_damage w (A.removed w))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem removed_limit (s : Survey P G F Y) :
    Tendsto (fun i => ((A.removed (Y i)).card:ℝ) / (Y i).R) F (𝓝 0) := by
  have hh := ((s.bad_limit A.K).const_mul 4).div_const A.c
  rw [mul_zero,zero_div] at hh
  apply squeeze_zero' (.of_forall fun _ => by positivity) _ hh
  filter_upwards [s.pos] with i hi
  have hc := A.density
  have hr : 0 < ((Y i).R:ℝ) := by exact_mod_cast hi
  field_simp
  nlinarith only [A.removed_card (Y i)]
end Cut
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepCore
section SourceSweepRetain
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
namespace Cut
variable (A : Cut P G)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def role (w : View) (p : A.marks w) (r : Fin 3) : A.keep w :=
  ⟨B.atRole p.val r,(A.mem_marks.mp p.property).2.2.2 r⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def X (w : View) (p : A.marks w) := w.site P p.val
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def m (w : View) (l : A.keep w) := B.slope l.val
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def h (w : View) (l : A.keep w) := w.off P l.val
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def feat (w : View) (v : B.Decoration d) (l : A.keep w) := v l.val
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem incident (w : View) : Incident (A.role w) (A.X w) (A.m w) (A.h w) :=
  fun p r => w.site_incident P (B.incident_at p.val r)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem carries {p : A.marks w} {l : A.keep w} :
    Section.carries (A.role w) l p ↔ B.incident l.val p.val := by
  constructor
  · rintro ⟨r,rfl⟩
    exact B.incident_at _ _
  rintro ⟨r,hr⟩
  exact ⟨r,Subtype.ext hr⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem node_disk {p : B.Node} (hp : p ∈ A.marks w) :
    len2 (w.site P p) ≤ 3 := by
  obtain ⟨_,_,hx,_⟩ := A.mem_marks.mp hp
  exact hx.trans (by linarith only [A.upper,A.thin])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mark_fail {p : B.Node} (hn : p ∈ w.nodes B A.K)
    (hp : B.chosen D p) (hz : len2 (w.site P p) ≤ A.ρ^2 + margin L A.t)
    (hb : ¬ B.bad G w.j p.val) (hf : p ∉ A.marks w) :
    ∃ r, B.atRole p r ∉ A.keep w ∧ B.atRole p r ∈ A.band w ∪ A.removed w := by
  have he : ¬ ∀ r, B.atRole p r ∈ A.keep w := fun h =>
    hf (A.mem_marks.mpr ⟨hn,hp,hz,h⟩)
  obtain ⟨r,hr⟩ := not_forall.mp he
  refine ⟨r,hr,?_⟩
  have ha : B.atRole p r ∈ w.active G B A.K :=
    mem_active.mpr ⟨P.good.chosen_live hp _,(p,r),rfl,hn,hb⟩
  by_cases hd : B.atRole p r ∈ A.removed w
  · exact mem_union_right _ hd
  have hh : A.ρ^2 ≤ dist2 (P := P) w (B.atRole p r) :=
    le_of_not_gt fun h => hr (A.mem_keep.mpr ⟨ha,h,hd⟩)
  apply mem_union_left _ (A.mem_band.mpr ⟨ha,?_⟩)
  rw [abs_of_nonneg (sub_nonneg.mpr hh),sub_le_iff_le_add,add_comm]
  exact (radius2_le (w.site_incident P (B.incident_at p r))).trans hz
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def registered (w : View) (l : A.keep w) (x : ℝ) :=
  univ.filter fun p : A.marks w => Section.carries (A.role w) l p ∧ |(A.X w p).1 - x| ≤ A.t
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem retain {l : A.keep w} {x : ℝ} (V : Finset B.Node)
    (hV : ∀ p ∈ V, p ∈ w.nodes B A.K ∧ B.chosen D p ∧ B.incident l.val p ∧
      |(w.site P p).1 - x| ≤ A.t ∧ len2 (w.site P p) ≤ A.ρ^2 + margin L A.t) :
    V.card ≤ (A.registered w l x).card + (A.damaged w l.val).card +
      ((A.band w).card + (A.removed w).card)*2 := by
  let T := (A.band w ∪ A.removed w) \ A.keep w
  let H := fun j => V.filter (B.incident j)
  let W := (A.registered w l x).image Subtype.val
  have hf : V ⊆ W ∪ A.damaged w l.val ∪ T.biUnion H := by
    intro p hp
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hV p hp
    by_cases h : p ∈ A.marks w
    · exact mem_union_left _ (mem_union_left _ (mem_image.mpr
        ⟨⟨p,h⟩,mem_filter.mpr ⟨mem_univ _,A.carries.mpr h₃,h₄⟩,rfl⟩))
    by_cases hb : B.bad G w.j p.val
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_bad.mpr ⟨h₁,hb⟩,h₃⟩))
    obtain ⟨r,hk,hm⟩ := A.mark_fail h₁ h₂ h₅ hb h
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_sdiff.mpr ⟨hm,hk⟩,
      mem_filter.mpr ⟨hp,B.incident_at p r⟩⟩)
  apply (card_le_card hf).trans
  apply (card_union_le _ _).trans
  refine Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)) ?_
  have hi (j) (hj : j ∈ T) : (H j).card ≤ 2 := by
    have hn : l.val ≠ j := by
      intro he
      exact (mem_sdiff.mp hj).2 (he ▸ l.property)
    exact B.pair_cap hn _ (fun p hp => ⟨(hV p (mem_filter.mp hp).1).2.2.1,(mem_filter.mp hp).2⟩)
  apply card_biUnion_le.trans
  apply (sum_le_sum hi).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans (card_union_le _ _))
end Cut
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepRetain
section SourceSweepGood
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
namespace Cut
variable (A : Cut P G)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Suitable (w : View) := Section.Good (A.role w) (A.X w) (A.m w) (A.h w)
  L a A.ρ A.t A.c w.R
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem suitable (w : View) (hR : 0 < w.R)
    (hin : ∀ p : B.Node, len2 (w.site P p) ≤ 3 → p ∈ w.nodes B (reachDisk P.A))
    (hband : ((A.band w).card:ℝ) ≤ A.c*w.R/10)
    (hrem : ((A.removed w).card:ℝ) ≤ A.c*w.R)
    (hs : ∀ l ∈ w.active G B A.K, ∀ x : ℝ, |x| ≤ 5 →
        ∃ V : Finset B.Node, 10*A.c*w.R ≤ V.card ∧
          ∀ p ∈ V, B.chosen D p ∧ B.incident l p ∧ |(w.site P p).1 - x| ≤ A.t) :
    A.Suitable w := by
  refine ⟨A.incident w,hR,fun p => A.node_disk p.property,
    fun l => B.slope_bound _,fun p r s h => P.blowup.transverse p.val p.val h,?_,
    fun i => (A.mem_keep.mp i.property).2.1,?_,?_⟩
  · intro l j h
    let V := univ.filter (fun p : A.marks w => Section.carries (A.role w) l p ∧
      Section.carries (A.role w) j p)
    have hh := B.pair_cap (l := l.val) (k := j.val) (fun he => h (Subtype.ext he))
      (V.image Subtype.val) (by
        intro p hp
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hp
        exact ⟨A.carries.mp (mem_filter.mp hb).2.1,A.carries.mp (mem_filter.mp hb).2.2⟩)
    rwa [card_image_of_injective _ Subtype.val_injective] at hh
  · intro l x hx
    have hu : |x - nearest (B.slope l.val) (w.off P l.val)| ≤ 3*A.t := by
      simpa only [m,h,Section.foot,nearest,neg_mul] using hx
    obtain ⟨hl,hd,_⟩ := A.mem_keep.mp l.property
    have hb := nearest_bound (hd.le.trans A.upper)
    have h₀ : |x| ≤ 5 := (abs_le.mpr (by
      constructor <;> linarith only [A.short,abs_le.mp hu,abs_le.mp hb]))
    obtain ⟨V,hcard,hV⟩ := hs _ hl x h₀
    have hv : V.card ≤ (A.registered w l x).card + (A.damaged w l.val).card +
        ((A.band w).card + (A.removed w).card)*2 := by
      apply A.retain
      intro p hp
      obtain ⟨h₁,h₂,h₃⟩ := hV p hp
      have hh := near_radius hd (B.slope_bound _) hu (w.site_incident P h₂) h₃
      have he := hin p (hh.trans (by linarith only [A.upper,A.thin]))
      exact ⟨mem_nodes.mpr (box_mono (Nat.mul_le_mul_right _ A.big) (mem_nodes.mp he)),
        h₁,h₂,h₃,hh⟩
    change A.c*w.R ≤ ((A.registered w l x).card:ℝ)
    have hr := Nat.cast_le (α := ℝ) |>.mpr hv
    push_cast at hr
    linarith only [hr,hcard,A.damages l.property,hband,hrem,Nat.cast_nonneg (α := ℝ) (A.band w).card]
  · apply le_trans _ hband
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro l hl
    obtain ⟨h₁,h₂,_⟩ := A.mem_keep.mp l.property
    have he : A.ρ^2 - margin L A.t ≤ dist2 (P := P) w l.val := (mem_filter.mp hl).2
    exact A.mem_band.mpr ⟨h₁,abs_le.mpr ⟨by linarith, by linarith⟩⟩
end Cut
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Survey.good_windows {Y : ℕ → View} (s : Survey P G U Y) (Z : B.Routing)
    (hY : ∀ i, (Y i).R = i) (K : ℕ) (hK : reachDisk P.A ≤ K) :
    ∃ A : Cut P G, A.K = K ∧ ∀ᶠ i in U, A.Suitable (Y i) := by
  obtain ⟨C,hC,hc⟩ := s.count Z K
  obtain ⟨c,hc',hs⟩ := s.selected Z K
  have hb : ∀ᶠ i in U, (((Y i).active G B K).card:ℝ) ≤ C*i := by
    simpa only [hY] using hc
  obtain ⟨t,ρ,ht,ht',_,hm,hρ,hρ₁,hρ₂,ha⟩ :=
    annulus (fun i => (Y i).active G B K) (fun i => Cut.dist2 (P := P) (Y i))
      (by positivity : 0 < 16*(1+L^2)) (by positivity : 0 < c/100) hC hb
  let A : Cut P G := ⟨K,hK,ρ,t,c*t/10,hρ,hρ₁,hρ₂,ht,ht',by positivity,hm⟩
  refine ⟨A,rfl,?_⟩
  filter_upwards [s.pos,s.inside,ha,hs t ht (by linarith),
    (A.removed_limit s).eventually (gt_mem_nhds A.density)] with i hi hi' hA hV hd
  refine A.suitable _ hi hi' ?_ ((div_le_iff₀ (by positivity : 0 < ((Y i).R:ℝ))).mp
    (le_of_lt hd)) ?_
  · change ((A.band (Y i)).card:ℝ) ≤ c*t/10*(Y i).R/10
    rw [hY]
    exact hA.trans_eq (by ring)
  · change ∀ l ∈ (Y i).active G B K, ∀ x : ℝ, |x| ≤ 5 → ∃ V : Finset B.Node,
      10*(c*t/10)*(Y i).R ≤ V.card ∧ _
    rw [show 10*(c*t/10) = c*t by ring]
    exact hV
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepGood
section SourceSweepMissing
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
namespace Cut
variable (A : Cut P G)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def lost (w : View) := badNodes w G B A.K ∪
  (A.removed w).biUnion fun l => w.through A.K l
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem lost_card (w : View) (Z : B.Routing) (hr : 0 < w.R) :
    (A.lost w).card ≤ (badNodes w G B A.K).card +
      (A.removed w).card * ((2*stepBound L A.K A.K+1)*w.R) := by
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  apply card_biUnion_le.trans
  simpa only [sum_const,smul_eq_mul] using
    sum_le_sum (s := A.removed w) (fun l _ => through_card Z l hr A.K)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem lost_limit (s : Survey P G F Y) (Z : B.Routing) :
    Tendsto (fun i => ((A.lost (Y i)).card:ℝ) / ((Y i).R:ℝ)^2) F (𝓝 0) := by
  let c := (2*stepBound L A.K A.K+1:ℕ)
  have hh := (s.bad_limit A.K).add ((A.removed_limit s).mul_const (c:ℝ))
  rw [zero_mul,zero_add] at hh
  apply squeeze_zero' (.of_forall fun _ => by positivity) _ hh
  filter_upwards [s.pos] with i hi
  apply (div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
    (A.lost_card _ Z hi)) (sq_nonneg ((Y i).R:ℝ))).trans_eq
  rw [Nat.cast_add,Nat.cast_mul, Nat.cast_mul _ (Y i).R,add_div]
  congr 1
  change _ * ((c:ℝ) * (Y i).R) / _ = _
  field_simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_of_disk (s : Survey P G F Y) :
    ∀ᶠ i in F, ∀ p : B.Node, len2 ((Y i).site P p) < A.ρ^2 → p ∈ (Y i).nodes B A.K := by
  filter_upwards [s.inside] with i hi
  intro p hp
  have hh := hi p (by linarith only [hp,A.upper])
  exact mem_nodes.mpr (box_mono (Nat.mul_le_mul_right _ A.big) (mem_nodes.mp hh))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem kept {p : B.Node} (hn : p ∈ w.nodes B A.K) (hp : len2 (w.site P p) < A.ρ^2)
    (hh : p ∉ A.lost w) (r : Fin 3) (hl : B.live D (B.atRole p r)) :
    B.atRole p r ∈ A.keep w := by
  have hb : ¬ B.bad G w.j p.val :=
    fun h => hh (mem_union_left _ (mem_bad.mpr ⟨hn,h⟩))
  exact A.mem_keep.mpr ⟨mem_active.mpr ⟨hl,(p,r),rfl,hn,hb⟩,
    (radius2_le (w.site_incident P (B.incident_at p r))).trans_lt hp,fun h =>
    hh (mem_union_right _ (mem_biUnion.mpr ⟨_,h,mem_through.mpr ⟨hn,B.incident_at _ _⟩⟩))⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem marked {p : B.Node} (hn : p ∈ w.nodes B A.K) (hp : len2 (w.site P p) < A.ρ^2)
    (hh : p ∉ A.lost w) (hc : B.chosen D p) :
    p ∈ A.marks w := by
  exact A.mem_marks.mpr ⟨hn,hc,hp.le.trans (le_add_of_nonneg_right (by unfold margin;positivity)),
    fun r => A.kept hn hp hh r (P.good.chosen_live hc _)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem selected_live (w : View) (p : A.marks w) :
    B.chosen D p.val := (A.mem_marks.mp p.property).2.1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem used (hs : A.Suitable w) (l : A.keep w) : ∃ p r, A.role w p r = l := by
  have hh := hs.rich l (Section.foot _ _) (by
    rw [sub_self,abs_zero];exact mul_nonneg (by norm_num) A.length.le)
  have hr := hs.posR
  have hc := A.density
  have hp := lt_of_lt_of_le (by positivity : 0 < A.c*w.R) hh
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.cast_pos.mp hp)
  exact ⟨p,(mem_filter.mp hp).2.1⟩
end Cut
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepMissing
section SourceSweepPopulations
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def bump {E : Type*} [PseudoMetricSpace E] (z : E) (r : ℝ) (x : E) : ℝ :=
  max 0 (r-dist x z)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem bump_zero {E : Type*} [PseudoMetricSpace E] (z : E) {r : ℝ} (hr : 0 < r) :
    0 < bump z r z := by simpa [bump] using hr
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem bump_pos {E : Type*} [PseudoMetricSpace E] {z x : E} {r : ℝ} :
    0 < bump z r x ↔ dist x z < r := by simp [bump]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem continuous_bump {E : Type*} [PseudoMetricSpace E] (z : E) (r : ℝ) :
    Continuous (bump z r) := by unfold bump;fun_prop
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem off_bump {z : Pt} {r : ℝ} (hz : ‖z‖ ≤ 1) (hr : r ≤ 1) : Off (bump z r) 3 := by
  intro x hx
  unfold bump
  exact max_eq_left (by rw [dist_eq_norm]; linarith [norm_sub_norm_le x z])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sum_support_bound {α : Type*} {S : Finset α} (f : α → ℝ)
    {C : ℝ} (h : ∀ i ∈ S, f i ≤ C) :
    ∑ i ∈ S, f i ≤ ((S.filter fun i => 0 < f i).card:ℝ) * C := by
  rw [← sum_filter_add_sum_filter_not S (fun i => 0 < f i),← nsmul_eq_mul,← sum_const]
  exact (add_le_of_nonpos_right (sum_nonpos (fun _ hi => le_of_not_gt (mem_filter.mp hi).2))).trans
    (sum_le_sum (fun _ hi => h _ (mem_filter.mp hi).1))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cells_bound {f : B.Node → ℝ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ p, |f p| ≤ M) (p : Index) :
    |B.cells f p| ≤ M := by
  unfold cells
  split
  · exact h _
  exact abs_zero.trans_le hM
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem node_amount (w : View) (P : B.Physical D) (K : ℕ) (u : B.Node → ℝ)
    (ψ : Pt → ℝ) :
    amount w.q w.R K (fun p => B.cells u p * ψ (P.scaledRank w.q w.R p)) =
      (∑ p ∈ w.nodes B K, u p * ψ (w.pos P p)) / (w.R:ℝ)^2 := by
  rw [nodes_sum,amount]
  congr 1
  apply sum_congr rfl
  intro p _
  unfold cells
  split
  · rfl
  rw [zero_mul]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rich_interior (s : Survey P G F Y) (A : Cut P G) (Z : B.Routing)
    {u : B.Node → ℝ} {M c : ℝ} (hc : 0 < c) (hu : Homogeneous (B.cells u) c)
    (hM : 0 < M) (hb : ∀ p, |u p| ≤ M)
    {z : Pt} (hz : len2 z < 1) {r : ℝ} (hr : 0 < r) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ i in F, ∃ V : Finset B.Node,
      γ * ((Y i).R:ℝ)^2 ≤ V.card ∧
        ∀ p ∈ V, p ∈ (Y i).nodes B A.K ∧ p ∉ A.lost (Y i) ∧
          len2 ((Y i).site P p) < A.ρ^2 ∧ dist ((Y i).site P p) z < r ∧ 0 < u p := by
  have he : Continuous len2 := by unfold len2;fun_prop
  have hd := he.continuousAt.eventually (gt_mem_nhds hz)
  obtain ⟨η,hη,h⟩ := Metric.eventually_nhds_iff_ball.mp hd
  let t := min 1 (min (r/2) (η/2))
  have ht : 0 < t := by unfold t;positivity
  have hz' : ‖z‖ ≤ 1 := le_of_sq_le_sq
    ((norm_sq_le z).trans (hz.le.trans (by norm_num))) zero_le_one
  let φ := bump z t
  have hf : Continuous φ := continuous_bump _ _
  have hs : Off φ 3 := off_bump hz' (min_le_left _ _)
  have hi : 0 < ∫ x, φ x := integral_pos_of_integrable_nonneg_nonzero hf
    (hf.integrable_of_hasCompactSupport hs.compact) (fun _ => le_max_left _ _)
    (bump_zero z ht).ne'
  let H := jac P.A * c * ∫ x, φ x
  have hH : 0 < H := mul_pos (mul_pos (jac_pos _) hc) hi
  let γ := H/4/M
  have hγ : 0 < γ := by unfold γ;positivity
  have hlim := s.scales.physical_limit P (cells_bound hM.le hb) hu hf hs A.big
  refine ⟨γ,hγ,?_⟩
  filter_upwards [s.pos,hlim.eventually (lt_mem_nhds (half_lt_self hH)),
    (A.lost_limit s Z).eventually (gt_mem_nhds hγ),s.close A.K ht] with i hR h₁ h₂ h₃
  let w := Y i
  let f := fun p => u p * φ (w.pos P p)
  let V := (w.nodes B A.K).filter fun p => 0 < f p
  have h₄ : H/2 < (∑ p ∈ w.nodes B A.K, f p) / (w.R:ℝ)^2 := by
    rw [← node_amount]
    exact h₁
  have hR' : 0 < (w.R:ℝ)^2 := by change 0 < ((Y i).R:ℝ)^2; positivity
  have h₅ : ∑ p ∈ w.nodes B A.K, f p ≤ (V.card:ℝ)*M := by
    apply sum_support_bound
    intro p _
    apply le_trans (le_abs_self _)
    rw [show f p = _ from rfl,abs_mul,abs_of_nonneg (show 0 ≤ φ _ from le_max_left _ _)]
    apply mul_le_of_le_one_right (abs_nonneg _) _ |>.trans
    · exact hb p
    exact max_le zero_le_one ((sub_le_self _ dist_nonneg).trans (min_le_left _ _))
  have h₆ : 2*γ * (w.R:ℝ)^2 ≤ V.card := by
    apply le_of_mul_le_mul_right _ hM
    have hh := ((lt_div_iff₀ hR').mp h₄).le.trans h₅
    refine le_trans (le_of_eq ?_) hh
    unfold γ
    field_simp
    ring
  refine ⟨V \ A.lost w,?_,?_⟩
  · have hh : ((A.lost w).card:ℝ) ≤ γ*(w.R:ℝ)^2 :=
      (div_le_iff₀ hR').mp (le_of_lt h₂)
    have hcard : (V.card:ℝ) ≤ (V \ A.lost w).card + ((A.lost w).card:ℝ) := by
      exact_mod_cast (show V.card ≤ (V \ A.lost w).card + (A.lost w).card by
        have h := card_sdiff_add_card_inter V (A.lost w)
        have h' := card_le_card (inter_subset_right (s₁ := V) (s₂ := A.lost w))
        omega)
    change γ * (w.R:ℝ)^2 ≤ _
    linarith only [hh,hcard,h₆]
  intro p hp
  obtain ⟨hv,hl⟩ := mem_sdiff.mp hp
  obtain ⟨hn,hf⟩ := mem_filter.mp hv
  have hb₀ : 0 ≤ φ (w.pos P p) := le_max_left _ _
  obtain ⟨ha,hb⟩ := (mul_pos_iff.mp hf).resolve_right (fun h => h.2.not_ge hb₀)
  have hd' := (dist_triangle _ _ _).trans_lt (add_lt_add_of_le_of_lt (h₃ p hn) (bump_pos.mp hb))
  have hm := min_le_right (1:ℝ) (min (r/2) (η/2))
  have hd₁ : dist (w.site P p) z < η :=
    hd'.trans_le (by have hu : t ≤ η/2 := hm.trans (min_le_right _ _);linarith)
  have hd₂ : dist (w.site P p) z < r :=
    hd'.trans_le (by have hu : t ≤ r/2 := hm.trans (min_le_left _ _);linarith)
  exact ⟨hn,hl,lt_of_lt_of_le (h _ hd₁) A.lower,hd₂,ha⟩
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepPopulations
section SourceSweepRecurrence
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
namespace Cut
variable (A : Cut P G)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem approach (s : Survey P G F Y) (Z : B.Routing) (hv : P.Generic v)
    {l : B.Carrier} (hl : B.live D l) {u : ℝ} (hu : |u| < 1)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in F, ∃ k ∈ A.keep (Y i),
      dist (P.feature v k) (P.feature v l) < ε ∧ |(Y i).off P k - u| < ε := by
  let r := B.role l
  let f := bump (P.feature v l) ε
  have hf : Continuous f := continuous_bump _ _
  let a := fun p : B.Node => if B.live D (B.atRole p r) then f (P.feature v (B.atRole p r)) else 0
  obtain ⟨c,hc,h⟩ := hv.flags r f hf
  have hh := h (fun _ => le_max_left _ _) l rfl hl (bump_zero _ he)
  obtain ⟨C,hC,hb⟩ := liveField_bound s.geo hv hf r
  have ha (p : B.Node) : |a p| ≤ C := by
    change |(fun p => a p) p| ≤ C
    simpa only [Physical.liveField,cells_node] using hb p.val
  let z : Pt := (0,u)
  have hz : len2 z < 1 := by
    simp [len2,z]
    nlinarith [abs_nonneg u,sq_abs u]
  have hL := (S.patch 0).one_le
  let η := ε/(1+L)
  have hη : 0 < η := div_pos he (by linarith)
  obtain ⟨γ,hγ,hh'⟩ := rich_interior s A Z (u := a) hh hc hC ha hz hη
  filter_upwards [hh',s.pos] with i hi hr
  obtain ⟨V,hcard,hV⟩ := hi
  have hpos : (0:ℝ) < V.card := lt_of_lt_of_le (by positivity) hcard
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
  obtain ⟨hn,ho,hd,hz',hp'⟩ := hV p hp
  have h₁ : B.live D (B.atRole p r) := by
    by_contra h₁
    simp [a,h₁] at hp'
  rw [show a p = _ from if_pos h₁] at hp'
  refine ⟨B.atRole p r,A.kept hn hd ho _ h₁,bump_pos.mp hp',?_⟩
  let y := (Y i).site P p
  have hu' := (Y i).site_incident P (B.incident_at p r)
  rw [dist_eq_norm] at hz'
  have hy : |y.2-u| < η := (snd_le _).trans_lt hz'
  have hx : |y.1| < η := by
    have hh := (fst_le _).trans_lt hz'
    simpa only [Prod.fst_sub, z, sub_zero] using hh
  rw [← sub_eq_iff_eq_add'.mpr hu',sub_right_comm]
  apply (abs_sub _ _).trans_lt
  rw [abs_mul]
  have hb' := mul_le_mul (B.slope_bound (B.atRole p r)) hx.le (abs_nonneg _) (by linarith : 0 ≤ L)
  have he' : (1+L)*η = ε := mul_div_cancel₀ _ (by linarith)
  exact (add_lt_add_of_lt_of_le hy hb').trans_eq (by linarith)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem recurrent (s : Survey P G F Y) (Z : B.Routing) (hv : P.Generic v)
    {p : B.Node} (hp : B.chosen D p)
    {U₀ : Set (Fin 3 → Feature d)} (hu : IsOpen U₀) (h : P.feature v ∘ B.atRole p ∈ U₀) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ i in F, ∃ V : Finset B.Node,
      γ * ((Y i).R:ℝ)^2 ≤ V.card ∧
        ∀ b ∈ V, b ∈ A.marks (Y i) ∧ P.feature v ∘ B.atRole b ∈ U₀ := by
  let t := P.feature v ∘ B.atRole p
  obtain ⟨ε,he,hb⟩ := Metric.isOpen_iff.mp hu _ h
  let f := bump t ε
  let u := fun b : B.Node => if B.chosen D b then f (P.feature v ∘ B.atRole b) else 0
  obtain ⟨c,hc,hc'⟩ := hv.marks f (continuous_bump _ _)
  have ht := hc' (fun _ => le_max_left _ _) p hp (bump_zero _ he)
  have hbound (b : B.Node) : |u b| ≤ ε := by
    unfold u
    split
    · rw [abs_of_nonneg (show 0 ≤ f (P.feature v ∘ B.atRole b) from le_max_left _ _)]
      exact max_le he.le (sub_le_self _ dist_nonneg)
    exact abs_zero.trans_le he.le
  obtain ⟨γ,hγ,hg⟩ := rich_interior s A Z (u := u) ht hc he hbound
    (by norm_num [len2] : len2 0 < 1) zero_lt_one
  refine ⟨γ,hγ,?_⟩
  filter_upwards [hg] with i hi
  obtain ⟨V,hcard,hV⟩ := hi
  refine ⟨V,hcard,fun b hb' => ?_⟩
  obtain ⟨h₁,h₂,h₃,_,h₄⟩ := hV b hb'
  have hch : B.chosen D b := by
    by_contra hn
    simp [u,hn] at h₄
  rw [show u b = _ from if_pos hch] at h₄
  exact ⟨A.marked h₁ h₃ h₂ hch,hb (Metric.mem_ball.mpr (bump_pos.mp h₄))⟩
end Cut
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepRecurrence
section SourceFiniteDecor
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} (B : Rooted S)
variable (D : S.Data) {d : ℕ} (v : B.Decoration d)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def markValues (f : (Fin 3 → Fin d → ℝ) → ℝ) : Index → ℝ :=
  B.cells (fun p => if B.chosen D p then f (v ∘ B.atRole p) else 0)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure MarkRegular : Prop where
  bounded : ∃ C : ℝ, 0 < C ∧ ∀ l, ∀ j, |v l j| ≤ C
  marks : ∀ f : (Fin 3 → Fin d → ℝ) → ℝ, Continuous f →
    ∃ c : ℝ, Homogeneous (B.markValues D v f) c ∧
      ((∀ x, 0 ≤ f x) → ∀ p, B.chosen D p → 0 < f (v ∘ B.atRole p) → 0 < c)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Redraws : Prop :=
  ∀ p, B.chosen D p → ∀ j, detTest (B.slope ∘ B.atRole p) (fun r => v (B.atRole p r) j) = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Spans : Prop :=
  ∀ θ : Fin d → ℝ, (∀ l, B.live D l → ∑ j, v l j * θ j = 0) → θ = 0
variable {B D v}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Physical.Generic.regular {P : B.Physical D} (h : P.Generic v) : B.MarkRegular D v := by
  refine ⟨h.bounded,?_⟩
  intro f hf
  let g := fun x : Fin 3 → Feature d => f (fun r => (x r).1)
  have hg : Continuous g := hf.comp (continuous_pi fun r => (continuous_apply r).fst)
  obtain ⟨c,hc,he⟩ := h.marks g hg
  exact ⟨c,hc,fun hp => he (fun x => hp _)⟩
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteDecor
section SourceSweepLive
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Live (B : Rooted S) (D : S.Data) := {l : B.Carrier // B.live D l}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Chosen (B : Rooted S) (D : S.Data) := {p : B.Node // B.chosen D p}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def vec (D : S.Data) (v : B.Decoration d) (l : Live B D) : Fin d → ℝ := v l.val
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def slope (B : Rooted S) (D : S.Data) (l : Live B D) := B.slope l.val
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def liveRole (P : B.Physical D) (p : Chosen B D) (r : Fin 3) : Live B D :=
  ⟨B.atRole p.val r,P.good.chosen_live p.property r⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def View.height (w : View) (P : B.Physical D) (l : Live B D) := w.off P l.val
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Cut.window (A : Cut P G) (w : View) : Finset (Live B D) :=
  Finset.subtype (B.live D) (A.keep w)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Cut.mem_window (A : Cut P G) {l : Live B D} :
    l ∈ A.window w ↔ l.val ∈ A.keep w := mem_subtype
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def View.population (w : View) (G : Schedule D.tests) (B : Rooted S) (K : ℕ) :
    Finset (Live B D) := Finset.subtype (B.live D) (w.active G B K)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_population {l : Live B D} :
    l ∈ w.population G B K ↔ l.val ∈ w.active G B K := mem_subtype
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def group (I : Finset (Live B D)) (r : Fin 3) := I.filter fun l => B.role l.val = r
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_group {I : Finset (Live B D)} {r : Fin 3} {l : Live B D} :
    l ∈ group I r ↔ l ∈ I ∧ B.role l.val = r := mem_filter
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepLive
section SourceSweepFlag
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays Rooted
variable {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def flagMean (w : View) (P : B.Physical D) (K:ℕ) (u : Live B D → Pt → ℝ) :=
  (∑ p ∈ w.nodes B K, ∑ r : Fin 3,
    if hl : B.live D (B.atRole p r) then
      P.speed (B.atRole p r) * u ⟨_,hl⟩ (w.pos P p)
    else 0) / (w.R:ℝ)^2
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepFlag
section SourceSweepFlagSum
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays Rooted
variable {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem flagMean_eq (w : View) (P : B.Physical D) (K : ℕ)
    (I : Finset (Live B D)) (u : Live B D → Pt → ℝ)
    (hu : ∀ l ∉ I, ∀ z, u l z = 0) :
    flagMean w P K u = (∑ l ∈ I, ViewSample w P K (u l) l.val) / w.R := by
  let W := I.image (fun l => l.val)
  let f (l : B.Carrier) (p : B.Node) :=
    if hl : B.live D l then P.speed l * u ⟨l,hl⟩ (w.pos P p) else 0
  have he (l : B.Carrier) (p : B.Node) : (if l ∈ W then f l p else 0) = f l p := by
    by_cases h : l ∈ W
    · exact if_pos h
    rw [if_neg h]
    unfold f
    split
    next hl =>
      rw [hu ⟨l,hl⟩ (fun hi => h (mem_image.mpr ⟨_,hi,rfl⟩)),mul_zero]
    rfl
  have hh : ∑ l ∈ W, ∑ p ∈ w.through K l, f l p =
      ∑ p ∈ w.nodes B K, ∑ r : Fin 3, f (B.atRole p r) p := by
    rw [role_sum, sum_comm (s := w.nodes B K)]
    exact sum_congr rfl fun r _ =>
      (sum_through w K W r f).trans (sum_congr rfl fun p _ => he _ p)
  change (∑ p ∈ w.nodes B K, ∑ r : Fin 3, f (B.atRole p r) p) / (w.R:ℝ)^2 = _
  rw [← hh, sq, div_mul_eq_div_div]
  unfold W
  rw [sum_image Subtype.val_injective.injOn, sum_div]
  congr 1
  apply sum_congr rfl
  intro l _
  simp only [f,dif_pos l.property,← mul_sum, ViewSample,mul_div_assoc]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem flagMean_weighted (w : View) (P : B.Physical D) (K : ℕ)
    (I : Finset (Live B D)) (g : Live B D → ℝ) (u : Live B D → Pt → ℝ)
    (hu : ∀ l ∉ I, ∀ z, u l z = 0) :
    flagMean w P K (fun l z => g l * u l z) =
      (∑ l ∈ I, g l * ViewSample w P K (u l) l.val) / w.R := by
  rw [flagMean_eq w P K I _ (fun l hl z => by rw [hu l hl z,mul_zero])]
  simp only [ViewSample,← mul_sum,mul_div_assoc,mul_left_comm (g _)]
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepFlagSum
section SourceSweepFlagTests
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays Rooted
variable {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {T : Type*} [Fintype T]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem along_tests {f : T → Pt → ℝ} (hf : ∀ j, Continuous (f j))
    (ho : ∀ j, Off (f j) 3) (c : T → ℝ) (m h : ℝ) :
    along (fun z => ∑ j, c j * f j z) m h =
      ∑ j, c j * along (f j) m h := by
  have hi (j : T) : Integrable (fun x : ℝ => f j (x,m*x+h)) := by
    have hu : Off (fun x : ℝ => f j (x,m*x+h)) 3 :=
      fun x hx => Transverse.off_graph (ho j) _ _ (by rwa [← Real.norm_eq_abs])
    exact ((hf j).comp (by fun_prop)).integrable_of_hasCompactSupport hu.compact
  unfold along
  rw [integral_finsetSum]
  · exact sum_congr rfl fun j _ => integral_const_mul _ _
  · exact fun j _ => (hi j).const_mul _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sample_tests (w : View) (P : B.Physical D) (K : ℕ)
    (f : T → Pt → ℝ) (c : T → ℝ) (l : B.Carrier) :
    ViewSample w P K (fun z => ∑ j, c j * f j z) l =
      ∑ j, c j * ViewSample w P K (f j) l := by
  unfold ViewSample
  rw [sum_comm, sum_div, mul_sum]
  exact sum_congr rfl fun j _ => by rw [← mul_sum]; ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Survey.integrate_tests (s : Survey P G F Y) (Z : B.Routing)
    (hK : reachDisk P.A ≤ K) {f : T → Pt → ℝ} (hf : ∀ j, Continuous (f j))
    (ho : ∀ j, Off (f j) 3) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in F, ∀ l ∈ (Y i).active G B K, ∀ c : T → ℝ, (∀ j, |c j| ≤ 1) →
      let u := fun z => ∑ j, c j * f j z
      |along u (B.slope l) ((Y i).off P l) - ViewSample (Y i) P K u l| ≤
        (Fintype.card T:ℝ) * η := by
  filter_upwards [eventually_all.mpr fun j => s.integrate Z K (hf j) (ho j) hK hη] with i hi
  intro l hl c hc
  dsimp only
  rw [along_tests hf ho, sample_tests,← card_univ]
  apply sum_error
  intro j _
  rw [← mul_sub,abs_mul,abs_sub_comm]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hc j)).trans (hi j l hl)
open Transverse (Bounded)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def monomialTest (f : Pt → ℝ) (j : Fin 3 × Fin 3) (z : Pt) :=
  f z * z.1^j.1.val * z.1^j.2.val
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def pairCoeff (q q' : Polynomial ℝ) (j : Fin 3 × Fin 3) :=
  q.coeff j.1.val * q'.coeff j.2.val
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pairCoeff_le {q q' : Polynomial ℝ} (hq : Bounded 1 q) (hq' : Bounded 1 q')
    (j : Fin 3 × Fin 3) : |pairCoeff q q' j| ≤ 1 := by
  rw [pairCoeff,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hq.2 _ (Nat.le_of_lt_succ j.1.isLt))).trans
    (hq'.2 _ (Nat.le_of_lt_succ j.2.isLt))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pair_expand (f : Pt → ℝ) {q q' : Polynomial ℝ}
    (hq : Bounded 1 q) (hq' : Bounded 1 q') :
    (fun z : Pt => f z * (q*q').eval z.1) =
      fun z => ∑ j, pairCoeff q q' j * monomialTest f j z := by
  funext z
  rw [Polynomial.eval_mul,← hq.eval,← hq'.eval,Fintype.sum_prod_type]
  simp only [Transverse.polyval,Transverse.Bounded.pack,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    unfold pairCoeff monomialTest
    dsimp only
    ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Survey.integrate_products (s : Survey P G F Y) (Z : B.Routing)
    (hK : reachDisk P.A ≤ K) {f : Pt → ℝ} (hf : Continuous f)
    (ho : Off f 3) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in F, ∀ l ∈ (Y i).active G B K, ∀ q q' : Polynomial ℝ,
      Bounded 1 q → Bounded 1 q' →
      |Transverse.alongQ f (B.slope l) ((Y i).off P l) (q*q') -
        ViewSample (Y i) P K (fun z => f z * (q*q').eval z.1) l| ≤ 9 * η := by
  have hc : ∀ j, Continuous (monomialTest f j) := by
    intro j
    unfold monomialTest
    fun_prop
  have hs : ∀ j, Off (monomialTest f j) 3 := by
    intro j z hz
    rw [monomialTest,ho z hz,zero_mul,zero_mul]
  filter_upwards [s.integrate_tests Z hK hc hs hη] with i hi
  intro l hl q q' hq hq'
  have hu := hi l hl _ (pairCoeff_le hq hq')
  simp only [← pair_expand f hq hq'] at hu
  rw [show (Fintype.card (Fin 3 × Fin 3):ℝ) = 9 by norm_num] at hu
  exact hu
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepFlagTests
section SourceMomentGram
open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Moment
variable {σ : Type*}
open MeasureTheory
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def pair (ρ : ℝ) (p q : Poly) : ℝ := ∫ z : Pt, weighted ρ p z * value q z
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pair_integrable (ρ : ℝ) (p q : Poly) :
    Integrable (fun z => weighted ρ p z * value q z) volume :=
  ((continuous_weighted _ _).mul (continuous_value _)).integrable_of_hasCompactSupport
    (compact_of_off (ρ := ρ) fun _ hz => by rw [Pi.mul_apply,weighted_off _ hz,zero_mul])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pair_comm (ρ : ℝ) (p q : Poly) : pair ρ p q = pair ρ q p := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by simp only [weighted]; ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pair_add (ρ : ℝ) (p q u : Poly) :
    pair ρ (p+q) u = pair ρ p u + pair ρ q u := by
  simp only [pair,weighted_add,Pi.add_apply,add_mul]
  exact integral_add (pair_integrable _ _ _) (pair_integrable _ _ _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pair_smul (ρ c : ℝ) (p q : Poly) : pair ρ (c • p) q = c * pair ρ p q := by
  simp only [pair,weighted_smul,Pi.smul_apply,smul_eq_mul,mul_assoc]
  exact integral_const_mul _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pair_pos {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) {p : Poly} (hp : p ≠ 0) :
    0 < pair ρ (shell ρ ^ k * p) p := by
  obtain ⟨x,hx,hp⟩ := nonzero_in_disk hρ hp
  have he (z) : weighted ρ (shell ρ ^ k * p) z * value p z =
      weight ρ z * (value (shell ρ) z)^k * (value p z)^2 := by
    rw [weighted,value_mul,value_pow]
    ring
  apply integral_pos_of_integrable_nonneg_nonzero
    ((continuous_weighted _ _).mul (continuous_value _)) (pair_integrable _ _ _) _ (x := x)
  · rw [Pi.mul_apply,he]
    exact (mul_pos (mul_pos (weight_pos hx) (pow_pos (by rw [value_shell]; exact hx) k))
      (sq_pos_of_ne_zero hp)).ne'
  · intro z
    change 0 ≤ weighted ρ (shell ρ ^ k * p) z * value p z
    by_cases hz : z ∈ disk ρ
    · rw [he]
      exact mul_nonneg (mul_nonneg (weight_nonneg _ _) (pow_nonneg
        ((show 0 < value (shell ρ) z from by rw [value_shell]; exact hz).le) k)) (sq_nonneg _)
    · rw [weighted_off _ hz,zero_mul]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def gram (ρ : ℝ) (D : ℕ) : (restrictTotalDegree (Fin 2) ℝ D) →ₗ[ℝ]
    Module.Dual ℝ (restrictTotalDegree (Fin 2) ℝ D) where
  toFun p :=
    { toFun := fun q => pair ρ q.val p.val
      map_add' := fun _ _ => pair_add _ _ _ _
      map_smul' := fun _ _ => pair_smul _ _ _ _ }
  map_add' p q := by
    apply LinearMap.ext
    intro x
    change pair ρ x.val (p.val+q.val) = pair ρ x.val p.val + pair ρ x.val q.val
    rw [pair_comm,pair_add,pair_comm _ p.val,pair_comm _ q.val]
  map_smul' c p := by
    apply LinearMap.ext
    intro x
    change pair ρ x.val (c • p.val) = c * pair ρ x.val p.val
    rw [pair_comm,pair_smul,pair_comm]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem gram_surjective {ρ : ℝ} (hρ : 0 < ρ) (D : ℕ) : Function.Surjective (gram ρ D) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℝ) (V := restrictTotalDegree (Fin 2) ℝ D) (V₂ := Module.Dual ℝ (restrictTotalDegree (Fin 2) ℝ D)) (Subspace.dual_finrank_eq (K := ℝ) (V := restrictTotalDegree (Fin 2) ℝ D)).symm).mp
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro p hp
  apply Subtype.ext
  change p.val = 0
  by_contra hn
  have h : pair ρ p.val p.val = 0 := DFunLike.congr_fun hp p
  have hg := pair_pos hρ 0 hn
  rw [pow_zero,one_mul,h] at hg
  exact lt_irrefl _ hg
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem gram_representation {ρ : ℝ} (hρ : 0 < ρ) (D : ℕ)
    (F : (Pt → ℝ) → ℝ) (hl : IsLinearMap ℝ (fun p : Poly => F (weighted ρ p))) :
    ∃ G : Poly, G.totalDegree ≤ D ∧
      ∀ p : Poly, p.totalDegree ≤ D → F (weighted ρ p) = pair ρ p G := by
  let L : Poly →ₗ[ℝ] ℝ := hl.mk' _
  obtain ⟨g,hg⟩ := gram_surjective hρ D (L.domRestrict _)
  refine ⟨g.val,(mem_restrictTotalDegree _ _ _).mp g.property,fun p hp => ?_⟩
  exact (DFunLike.congr_fun hg ⟨p,(mem_restrictTotalDegree _ _ _).mpr hp⟩).symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pair_proj [Fintype σ] (ρ : ℝ) (a : σ → ℝ) (G : σ → Poly) (p : Poly) :
    pair ρ p (proj a G) = ∑ j, a j * pair ρ p (G j) := by
  simp only [pair,value_proj,mul_sum]
  have hi (j : σ) : Integrable (fun z => weighted ρ p z * (a j * value (G j) z)) volume := by
    simp_rw [mul_left_comm (weighted _ _ _) (a j)]
    exact (pair_integrable _ _ _).const_mul _
  rw [integral_finsetSum _ (fun j _ => hi j)]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [mul_left_comm (weighted _ _ _) (a j)]
  exact integral_const_mul _ _
end OrchardTriple.FiniteRank.Moment
end
end SourceMomentGram
section SourceMomentParts
open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Moment
variable {σ : Type*}
open Filter Topology MeasureTheory
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cut_derivative {b f g : ℝ → ℝ} (hb : Continuous b)
    (hf : ∀ x, HasDerivAt f (g x) x)
    (hz : ∀ x, b x = 0 → f x = 0 ∧ g x = 0) (x : ℝ) :
    HasDerivAt ({x | 0 < b x}.indicator f) ({x | 0 < b x}.indicator g x) x := by
  let S := {t | 0 < b t}
  rcases lt_trichotomy 0 (b x) with h | h | h
  · rw [Set.indicator_of_mem (show x ∈ S from h)]
    apply (hf x).congr_of_eventuallyEq
    have hu : IsOpen S := isOpen_lt continuous_const hb
    exact (hu.eventually_mem h).mono fun _ ht => Set.indicator_of_mem ht _
  · have hn : x ∉ S := h.not_lt
    obtain ⟨he,hg⟩ := hz x h.symm
    have hh := hf x
    rw [Set.indicator_of_notMem hn,hasDerivAt_iff_isLittleO]
    rw [hg,hasDerivAt_iff_isLittleO] at hh
    rw [Set.indicator_of_notMem hn]
    simp only [he,smul_zero,sub_zero] at hh ⊢
    exact (Asymptotics.isBigO_of_le _ (norm_indicator_le_norm_self f)).trans_isLittleO hh
  · have hn : x ∉ S := h.not_gt
    rw [Set.indicator_of_notMem hn]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    have hu : IsOpen {t | b t < 0} := isOpen_lt hb continuous_const
    exact (hu.eventually_mem h).mono fun t ht =>
      Set.indicator_of_notMem (show t ∉ S from (show b t < 0 from ht).not_gt) _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def sectionWeight (ρ m h : ℝ) (n : ℕ) (p : Poly) (x : ℝ) : ℝ :=
  weighted ρ (shell ρ ^ n * p) (x,m*x+h)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem section_cut (ρ m h : ℝ) (n : ℕ) (p : Poly) :
    sectionWeight ρ m h n p =
      {x | 0 < ρ^2-x^2-(m*x+h)^2}.indicator
        (fun x => value (shell ρ ^ (n+1) * p) (x,m*x+h)) := by
  funext x
  rw [sectionWeight,← cut_shell,← mul_assoc,← pow_succ']
  exact (Set.indicator_comp_right (s := disk ρ) (g := value (shell ρ ^ (n+1) * p))
    (x := x) (fun u => (u,m*u+h))).symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem section_derivative (ρ m h : ℝ) (n : ℕ) (p : Poly) (x : ℝ) :
    HasDerivAt (sectionWeight ρ m h (n+1) p) (sectionWeight ρ m h n (step ρ m n p) x) x := by
  rw [section_cut,section_cut]
  apply cut_derivative (by fun_prop)
  · intro t
    have ht := (line m h (shell ρ ^ (n+2) * p)).hasDerivAt t
    simp_rw [line_derivative,step_spec,line_eval] at ht
    exact ht
  · intro t ht
    have he : value (shell ρ) (t,m*t+h) = 0 := (value_shell _ _).trans ht
    simp only [value_mul,value_pow,he,zero_pow (Nat.succ_ne_zero _),zero_mul,and_self]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem section_integrable (ρ m h : ℝ) (n : ℕ) (p : Poly) (q : Polynomial ℝ) :
    Integrable (sectionWeight ρ m h n p * fun x => q.eval x) volume := by
  have hc : Continuous (sectionWeight ρ m h n p) :=
    (continuous_weighted _ _).comp (show Continuous (fun x : ℝ => (x,m*x+h)) by fun_prop)
  apply (hc.mul q.continuous).integrable_of_hasCompactSupport
  apply HasCompactSupport.mul_right
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -|ρ|) (b := |ρ|)) ?_
  intro x hx
  have hmem : (x,m*x+h) ∈ disk ρ := by
    by_contra hn
    exact hx (weighted_off _ hn)
  exact abs_le.mp (disk_bounds hmem).1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem line_parts (ρ m h : ℝ) (n : ℕ) (p : Poly) (q : Polynomial ℝ) :
    (∫ x, sectionWeight ρ m h n (step ρ m n p) x * q.eval x) =
      -(∫ x, sectionWeight ρ m h (n+1) p x * q.derivative.eval x) := by
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := sectionWeight ρ m h (n+1) p) (v := fun x => q.eval x)
    (u' := sectionWeight ρ m h n (step ρ m n p)) (v' := fun x => q.derivative.eval x)
    (fun x _ => section_derivative _ _ _ _ _ x) (fun x _ => q.hasDerivAt x)
    (section_integrable _ _ _ _ _ _) (section_integrable _ _ _ _ _ _)
    (section_integrable _ _ _ _ _ _)
  rw [h,neg_neg]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem line_shift (ρ m h : ℝ) (n : ℕ) (p : Poly) (q : Polynomial ℝ) :
    (∫ x, weighted ρ (shift ρ m n p) (x,m*x+h) * q.eval x) =
    (-1)^n * ∫ x, weighted ρ (shell ρ ^ n * p) (x,m*x+h) *
      (Polynomial.derivative^[n] q).eval x := by
  induction n generalizing p with
  | zero => simp [shift]
  | succ n ih =>
    rw [shift,ih,Function.iterate_succ_apply',pow_succ (-1 : ℝ)]
    have he := line_parts ρ m h n p (Polynomial.derivative^[n] q)
    unfold sectionWeight at he
    rw [he]
    ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem line_test_zero (ρ : ℝ) (d : ℕ) (m h : ℝ) (p : Poly) (q : Polynomial ℝ)
    (hq : q.natDegree ≤ d) :
    (∫ x : ℝ, test ρ d m p (x,m*x+h) * q.eval x) = 0 := by
  rw [test_eq,line_shift,Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le hq)]
  simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def shear (m : ℝ) : Pt ≃ₜ Pt where
  toFun z := (z.1,m*z.1+z.2)
  invFun z := (z.1,z.2-m*z.1)
  left_inv z := Prod.ext rfl (add_sub_cancel_left _ _)
  right_inv z := Prod.ext rfl (add_sub_cancel _ _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem integral_shear (m : ℝ) {f : Pt → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    (∫ z, f z) = ∫ h, ∫ x, f (x,m*x+h) := by
  have hh : Integrable f (volume.prod volume) := hf.integrable_of_hasCompactSupport hs
  have hg : Integrable (f ∘ shear m) (volume.prod volume) :=
    (hf.comp (shear m).continuous).integrable_of_hasCompactSupport (hs.comp_homeomorph _)
  calc
    _ = ∫ x, ∫ y, f (x,y) := integral_prod f hh
    _ = ∫ x, ∫ h, f (x,m*x+h) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x =>
        (integral_add_left_eq_self (fun y => f (x,y)) (m*x)).symm
    _ = _ := integral_integral_swap (f := fun x h => f (x,m*x+h)) hg
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pair_shear (ρ m : ℝ) (p q : Poly) :
    pair ρ p q = ∫ h, ∫ x, weighted ρ p (x,m*x+h) * (line m h q).eval x := by
  simp_rw [line_eval]
  exact integral_shear m ((continuous_weighted _ _).mul (continuous_value _))
    (compact_weighted _ _).mul_right
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pair_shift (ρ m : ℝ) (n : ℕ) (p q : Poly) :
    pair ρ (shift ρ m n p) q =
      (-1)^n * pair ρ (shell ρ ^ n * p) ((dSlope m)^[n] q) := by
  rw [pair_shear ρ m,pair_shear ρ m,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun h => ?_
  dsimp only
  rw [line_shift,line_iterate]
end OrchardTriple.FiniteRank.Moment
end
end SourceMomentParts
section SourceMomentOrthogonal
open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Moment
variable {σ : Type*}
open MeasureTheory
variable [Fintype σ] {ρ : ℝ} {M : σ → σ → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem energy_pos (hρ : 0 < ρ) (hM : Positive M) {G : σ → Poly} (hG : G ≠ 0) :
    0 < ∑ j, pair ρ (proj (M j) G) (G j) := by
  let V (z : Pt) (j : σ) := value (G j) z
  let f (j : σ) (z : Pt) := weighted ρ (proj (M j) G) z * V z j
  have hf (j : σ) : Integrable (f j) volume := pair_integrable _ _ _
  have he (z) : ∑ j, f j z =
      weight ρ z * ∑ j, (∑ k, M j k * V z k) * V z j := by
    rw [mul_sum]
    simp only [f,weighted,value_proj,V,mul_assoc]
  have hn : 0 ≤ fun z => ∑ j, f j z := by
    intro z
    change 0 ≤ ∑ j, f j z
    rw [he]
    apply mul_nonneg (weight_nonneg _ _)
    by_cases hz : V z = 0
    · simp [hz]
    · exact (hM _ hz).le
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hG
  obtain ⟨z,hz,hv⟩ := nonzero_in_disk hρ hj
  have hV : V z ≠ 0 := Function.ne_iff.mpr ⟨j,hv⟩
  have hc : Continuous (fun z => ∑ j, f j z) :=
    continuous_finsetSum _ fun _ _ => (continuous_weighted _ _).mul (continuous_value _)
  have hp := integral_pos_of_integrable_nonneg_nonzero hc
    (integrable_finsetSum _ fun j _ => hf j) hn
    (show (∑ j, f j z) ≠ 0 from (he z).trans_ne (mul_pos (weight_pos hz) (hM _ hV)).ne')
  rw [integral_finsetSum _ (fun j _ => hf j)] at hp
  exact hp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem derivative_zero {n D : ℕ} (hρ : 0 < ρ) (m : ℝ) (hn : n ≤ D)
    {q : Poly} (hq : q.totalDegree ≤ D)
    (hz : ∀ p : Poly, p.totalDegree + n ≤ D → pair ρ (shift ρ m n p) q = 0) :
    (dSlope m)^[n] q = 0 := by
  by_contra he
  have hd : ((dSlope m)^[n] q).totalDegree + n ≤ D := by
    have := degree_iterate m q n
    omega
  have h := hz _ hd
  rw [pair_shift] at h
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pair_pos hρ n he).ne' h
variable {Label Site : Type*} {atRole : Site → Fin 3 → Label}
    {m : Label → ℝ} {v : Label → σ → ℝ} {d : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem weighted_vanish (hρ : 0 < ρ)
    (H : Slope.Frame atRole m v 2) (hk : d ≤ 1) (hs : Spans v)
    (F : σ → (Pt → ℝ) → ℝ)
    (hl : ∀ j, IsLinearMap ℝ (fun p : Poly => F j (weighted ρ p)))
    (ha : Annihilates ρ d m v F)
    (hM : Positive M) (ho : Orthogonal ρ d m v M F) :
    ∀ j p, F j (weighted ρ p) = 0 := by
  intro j p
  let D := max 3 (max (d+1) p.totalDegree)
  have hd : d+1 ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hp : p.totalDegree ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  choose G hG hF using fun k => gram_representation hρ D (F k) (hl k)
  have hdir (i) : (dSlope (m i))^[d+1] (proj (v i) G) = 0 := by
    apply derivative_zero hρ _ hd (degree_proj hG _)
    intro q hq
    have h := ha i q
    have ht := (degree_shift ρ (m i) (d+1) q).trans hq
    rw [pair_proj]
    refine Eq.trans (sum_congr rfl fun k _ => ?_) h
    rw [test_eq,hF k _ ht]
  have hlo := degree_reduction H hk hs G hG hdir
  have he : ∑ k, pair ρ (proj (M k) G) (G k) = 0 := by
    refine Eq.trans (sum_congr rfl fun k _ => ?_) (ho G hlo hdir)
    exact (hF k _ (degree_proj hG _)).symm
  have hg : G = 0 := by
    by_contra hn
    exact (energy_pos hρ hM hn).ne' he
  rw [hF _ _ hp,hg,Pi.zero_apply]
  simp [pair,value_zero]
end OrchardTriple.FiniteRank.Moment
end
end SourceMomentOrthogonal
section SourceFirstGram
open Finset MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.First
open Moment Transverse
open Arrays (U)
variable {Label σ : Type*} {G : Subalgebra ℝ (Label → ℝ)}
    {Λ : (Label → ℝ) → ℝ} {v : Label → σ → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Faithful (G : Subalgebra ℝ (Label → ℝ)) (Λ : (Label → ℝ) → ℝ) : Prop where
  add : ∀ f ∈ G, ∀ g ∈ G, Λ (f+g) = Λ f + Λ g
  smul : ∀ c : ℝ, ∀ f ∈ G, Λ (c • f) = c * Λ f
  pos : ∀ f ∈ G, f ≠ 0 → 0 < Λ (f*f)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Faithful.zero (H : Faithful G Λ) : Λ 0 = 0 := by
  simpa using H.smul 0 0 G.zero_mem
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Faithful.sub (H : Faithful G Λ) {f g : Label → ℝ} (hf : f ∈ G) (hg : g ∈ G) :
    Λ (f-g) = Λ f - Λ g := by
  rw [sub_eq_add_neg,H.add _ hf _ (G.neg_mem hg)]
  have he := H.smul (-1) _ hg
  rw [neg_one_smul,neg_one_mul] at he
  rw [he,sub_eq_add_neg]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Faithful.sum (H : Faithful G Λ) {ι : Type*} (s : Finset ι) (f : ι → Label → ℝ)
    (hf : ∀ j ∈ s, f j ∈ G) : Λ (∑ j ∈ s, f j) = ∑ j ∈ s, Λ (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [H.zero]
  | @insert j s hj ih =>
    have hu : ∀ k ∈ s, f k ∈ G := fun _ h => hf _ (mem_insert_of_mem h)
    rw [sum_insert hj,sum_insert hj,H.add _ (hf _ (mem_insert_self _ _)) _ (G.sum_mem hu),ih hu]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev col (v : Label → σ → ℝ) (j : σ) (i : Label) : ℝ := v i j
variable [Fintype σ]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def dot (v : Label → σ → ℝ) (x : σ → ℝ) : Label → ℝ :=
  ∑ j, x j • col v j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem dot_apply (v : Label → σ → ℝ) (x : σ → ℝ) (i : Label) :
    dot v x i = ∑ j, v i j * x j := by
  simp only [dot,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,col,mul_comm]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem dot_mem (hv : ∀ j, col v j ∈ G) (x : σ → ℝ) : dot v x ∈ G :=
  G.sum_mem fun j _ => G.smul_mem (hv j) _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def gram (Λ : (Label → ℝ) → ℝ) (v : Label → σ → ℝ) (j k : σ) : ℝ :=
  Λ (col v j * col v k)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Faithful.expand (H : Faithful G Λ) (hv : ∀ j, col v j ∈ G)
    {g : Label → ℝ} (hg : g ∈ G) (x : σ → ℝ) :
    Λ (g * dot v x) = ∑ j, Λ (g * col v j) * x j := by
  simp only [dot,mul_sum,mul_smul_comm]
  rw [H.sum _ _ (fun j _ => G.smul_mem (G.mul_mem hg (hv j)) _)]
  exact sum_congr rfl fun j _ => (H.smul _ _ (G.mul_mem hg (hv j))).trans (mul_comm _ _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Faithful.positive (H : Faithful G Λ) (hv : ∀ j, col v j ∈ G)
    (hs : Spans v) : Positive (gram Λ v) := by
  intro x hx
  have hn : dot v x ≠ 0 := by
    intro he
    apply hx
    apply hs
    intro i
    rw [← dot_apply,he,Pi.zero_apply]
  have hp := H.pos _ (dot_mem hv x) hn
  rw [H.expand hv (dot_mem hv x)] at hp
  refine hp.trans_eq (sum_congr rfl fun j _ => ?_)
  rw [mul_comm (dot v x),H.expand hv (hv j)]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def action (M : σ → σ → ℝ) : (σ → ℝ) →ₗ[ℝ] (σ → ℝ) where
  toFun x j := ∑ k, M j k * x k
  map_add' x y := by funext j; simp [mul_add,sum_add_distrib]
  map_smul' c x := by
    funext j
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
variable {M : σ → σ → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem action_bijective (hp : Positive M) : Function.Bijective (action M) := by
  suffices hi : Function.Injective (action M) from
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  by_contra hn
  have hh : 0 < ∑ j, action M x j * x j := hp _ hn
  simp [hx] at hh
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def solve (hp : Positive M) : (σ → ℝ) ≃ₗ[ℝ] (σ → ℝ) :=
  (LinearEquiv.ofBijective (action M) (action_bijective hp)).symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem solve_spec (hp : Positive M) (b : σ → ℝ) (j : σ) :
    ∑ k, M j k * solve hp b k = b j := by
  exact congrFun ((LinearEquiv.ofBijective (action M) (action_bijective hp)).apply_symm_apply b) j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Faithful.project (H : Faithful G Λ) (hv : ∀ j, col v j ∈ G) (hp : Positive (gram Λ v))
    {g : Label → ℝ} (hg : g ∈ G) :
    ∃ a : σ → ℝ, ∀ j, Λ ((g - dot v a) * col v j) = 0 := by
  let b := fun j => Λ (g * col v j)
  refine ⟨solve hp b,fun j => ?_⟩
  rw [sub_mul,H.sub (G.mul_mem hg (hv j)) (G.mul_mem (dot_mem hv _) (hv j)),
    mul_comm (dot v _),H.expand hv (hv j),sub_eq_zero]
  exact (solve_spec hp b j).symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Faithful.projection_value (H : Faithful G Λ) (hv : ∀ j, col v j ∈ G)
    (hp : Positive (gram Λ v)) {g : Label → ℝ} (hg : g ∈ G)
    {a : σ → ℝ} (ha : ∀ j, Λ ((g - dot v a) * col v j) = 0) (b : σ → ℝ) :
    Λ (g * dot v (solve hp b)) = ∑ j, a j * b j := by
  have he := H.expand hv (G.sub_mem hg (dot_mem hv a)) (solve hp b)
  simp only [ha,zero_mul,sum_const_zero] at he
  rw [sub_mul,H.sub (G.mul_mem hg (dot_mem hv _)) (G.mul_mem (dot_mem hv _) (dot_mem hv _)),
    sub_eq_zero] at he
  rw [he,mul_comm (dot v a),H.expand hv (dot_mem hv _)]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_comm (dot v _),H.expand hv (hv j),mul_comm]
  exact congrArg (a j * ·) (solve_spec hp b j)
end OrchardTriple.FiniteRank.First
end
end SourceFirstGram
section SourceFirstProjection
open Finset MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.First
open Moment Transverse
open Arrays (U)
variable {Label σ : Type*} {G : Subalgebra ℝ (Label → ℝ)}
    {Λ : (Label → ℝ) → ℝ} {v : Label → σ → ℝ}
variable [Fintype σ] {w : ℕ → Finset Label} {m : Label → ℝ} {h : ℕ → Label → ℝ}
    {Q : ℕ → Label → Polynomial ℝ} {ρ : ℝ} {d : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def L (w : ℕ → Finset Label) (m : Label → ℝ) (h : ℕ → Label → ℝ)
    (Q : ℕ → Label → Polynomial ℝ) (ρ : ℝ) (g : Label → ℝ) (p : Poly) (n : ℕ) : ℝ :=
  (∑ i ∈ w n, g i * alongQ (weighted ρ p) (m i) (h n i) (Q n i)) / (n:ℝ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem weighted_integrable (ρ m h : ℝ) (p : Poly) (q : Polynomial ℝ) :
    Integrable (fun x : ℝ => weighted ρ p (x,m*x+h) * q.eval x) := by
  have hc : Continuous (fun x => (x,m*x+h)) := by fun_prop
  have ho : Sweep.Off (fun x => weighted ρ p (x,m*x+h)) (|ρ|+1) :=
    fun x hx => off_graph ((fits_disk ρ).off (fun _ hz => weighted_off p hz)) _ _
      (by rwa [← Real.norm_eq_abs])
  exact (((continuous_weighted _ _).comp hc).mul q.continuous).integrable_of_hasCompactSupport
    ho.compact.mul_right
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def lineForm (ρ m h : ℝ) (q : Polynomial ℝ) : Poly →ₗ[ℝ] ℝ where
  toFun p := alongQ (weighted ρ p) m h q
  map_add' p u := by
    simp only [alongQ,weighted_add,Pi.add_apply,add_mul]
    exact integral_add (weighted_integrable _ _ _ _ _) (weighted_integrable _ _ _ _ _)
  map_smul' c p := by
    simp only [alongQ,weighted_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc]
    exact integral_const_mul _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem L_add (w : ℕ → Finset Label) (m : Label → ℝ) (h : ℕ → Label → ℝ)
    (Q : ℕ → Label → Polynomial ℝ) (ρ : ℝ) (g : Label → ℝ) (p u : Poly) (n : ℕ) :
    L w m h Q ρ g (p+u) n = L w m h Q ρ g p n + L w m h Q ρ g u n := by
  have he (a b : ℝ) (q : Polynomial ℝ) :
      alongQ (weighted ρ (p+u)) a b q =
        alongQ (weighted ρ p) a b q + alongQ (weighted ρ u) a b q :=
    map_add (lineForm ρ a b q) p u
  simp only [L,he,mul_add,sum_add_distrib,add_div]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem L_smul (w : ℕ → Finset Label) (m : Label → ℝ) (h : ℕ → Label → ℝ)
    (Q : ℕ → Label → Polynomial ℝ) (ρ : ℝ) (g : Label → ℝ) (c : ℝ) (p : Poly) (n : ℕ) :
    L w m h Q ρ g (c • p) n = c * L w m h Q ρ g p n := by
  have he (a b : ℝ) (q : Polynomial ℝ) :
      alongQ (weighted ρ (c • p)) a b q = c * alongQ (weighted ρ p) a b q :=
    map_smul (lineForm ρ a b q) c p
  simp only [L,he,mul_left_comm (g _) c,← mul_sum,mul_div_assoc]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem L_residual (w : ℕ → Finset Label) (m : Label → ℝ) (h : ℕ → Label → ℝ)
    (Q : ℕ → Label → Polynomial ℝ) (ρ : ℝ) (g : Label → ℝ) (v : Label → σ → ℝ)
    (a : σ → ℝ) (p : Poly) (n : ℕ) :
    L w m h Q ρ g p n =
      L w m h Q ρ (g - dot v a) p n + ∑ j, a j * L w m h Q ρ (col v j) p n := by
  simp only [L,Pi.sub_apply,sub_mul,sum_sub_distrib,sub_div]
  rw [sub_add_eq_add_sub,eq_sub_iff_add_eq]
  congr 1
  simp only [dot,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,← mul_div_assoc,← sum_div,
    mul_sum,mul_assoc]
  rw [sum_comm]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem projection (H : Faithful G Λ) (hv : ∀ j, col v j ∈ G)
    (hp : Positive (gram Λ v))
    (hlim : ∀ g ∈ G, ∀ p : Poly, ∃ t, Tendsto (L w m h Q ρ g p) U (𝓝 t))
    (hzero : ∀ g ∈ G, (∀ j, Λ (g * col v j) = 0) →
      ∀ p, Tendsto (L w m h Q ρ g p) U (𝓝 0)) :
    ∃ F : σ → (Pt → ℝ) → ℝ,
      (∀ j, IsLinearMap ℝ (fun p : Poly => F j (weighted ρ p))) ∧
      ∀ g ∈ G, ∀ p, Tendsto (L w m h Q ρ g p) U
        (𝓝 (Λ (g * dot v (fun j => F j (weighted ρ p))))) := by
  let b (ψ : Pt → ℝ) (j : σ) :=
    Arrays.limit fun n => (∑ i ∈ w n, v i j * alongQ ψ (m i) (h n i) (Q n i)) / (n:ℝ)
  have hb (j : σ) (p : Poly) :
      Tendsto (L w m h Q ρ (col v j) p) U (𝓝 (b (weighted ρ p) j)) := by
    obtain ⟨t,ht⟩ := hlim _ (hv j) p
    have he : b (weighted ρ p) j = t := ht.limUnder_eq
    rwa [he]
  have hl : IsLinearMap ℝ (fun p : Poly => b (weighted ρ p)) := by
    constructor
    · intro p u
      funext j
      refine tendsto_nhds_unique (hb j (p+u)) ?_
      simpa only [Pi.add_apply,← L_add] using (hb j p).add (hb j u)
    intro c p
    funext j
    refine tendsto_nhds_unique (hb j (c • p)) ?_
    simpa only [Pi.smul_apply,smul_eq_mul,← L_smul] using (hb j p).const_mul c
  refine ⟨fun j ψ => solve hp (b ψ) j,?_,?_⟩
  · intro j
    constructor
    · intro p u
      dsimp only
      rw [hl.map_add,map_add,Pi.add_apply]
    intro c p
    dsimp only
    rw [hl.map_smul,map_smul,Pi.smul_apply]
  intro g hg p
  obtain ⟨a,ha⟩ := H.project hv hp hg
  have ht := hzero _ (G.sub_mem hg (dot_mem hv a)) ha p
  have hsum := tendsto_finsetSum univ (fun j _ => (hb j p).const_mul (a j))
  have hu := ht.add hsum
  rw [zero_add,← H.projection_value hv hp hg ha] at hu
  refine hu.congr' (.of_forall fun n => ?_)
  exact (L_residual w m h Q ρ g v a p n).symm
end OrchardTriple.FiniteRank.First
end
end SourceFirstProjection
section SourceFirstIdentity
open Finset MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.First
open Moment Transverse
open Arrays (U)
variable {Label σ : Type*} {G : Subalgebra ℝ (Label → ℝ)}
    {Λ : (Label → ℝ) → ℝ} {v : Label → σ → ℝ}
variable [Fintype σ] {w : ℕ → Finset Label} {m : Label → ℝ} {h : ℕ → Label → ℝ}
    {Q : ℕ → Label → Polynomial ℝ} {ρ : ℝ} {d : ℕ}
variable {F : σ → (Pt → ℝ) → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem combined {ι : Type*} (T : Poly →ₗ[ℝ] ℝ) (s : Finset ι) (c : ι → ℝ)
    (q : ι → Poly) :
    T (∑ k ∈ s, c k • q k) = ∑ k ∈ s, c k * T (q k) := by
  simp only [map_sum,map_smul,smul_eq_mul]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem test_combination (ρ : ℝ) (d : ℕ) (p : Poly) :
    ∃ (N : ℕ) (q : ℕ → Poly), ∀ t,
      test ρ d t p = weighted ρ (∑ k ∈ range N, t^k • q k) := by
  obtain ⟨N,q,hq⟩ := test_as_sum ρ d p
  refine ⟨N,q,fun t => ?_⟩
  funext z
  rw [hq]
  simp only [weighted,value,map_sum,← MvPolynomial.C_mul',map_mul,MvPolynomial.eval_C,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem finite_test {p : Poly} {N : ℕ} {q : ℕ → Poly}
    (ht : ∀ t, test ρ d t p = weighted ρ (∑ k ∈ range N, t^k • q k))
    {n : ℕ} (hdeg : ∀ i ∈ w n, (Q n i).natDegree ≤ d) (g : Label → ℝ) :
    ∑ k ∈ range N, L w m h Q ρ (g * m^k) (q k) n = 0 := by
  simp only [L,← sum_div,Pi.mul_apply,Pi.pow_apply]
  rw [sum_comm]
  suffices hi : ∀ i ∈ w n, ∑ k ∈ range N, g i * m i^k *
      alongQ (weighted ρ (q k)) (m i) (h n i) (Q n i) = 0 by rw [sum_eq_zero hi,zero_div]
  intro i hi
  simp only [mul_assoc,← mul_sum]
  have hz : alongQ (test ρ d (m i) p) (m i) (h n i) (Q n i) = 0 :=
    line_test_zero _ _ _ _ _ _ (hdeg i hi)
  rw [ht] at hz
  have he := combined (lineForm ρ (m i) (h n i) (Q n i)) (range N) (fun k => m i^k) q
  exact mul_eq_zero_of_right _ (he.symm.trans hz)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def response (v : Label → σ → ℝ) (m : Label → ℝ) (F : σ → (Pt → ℝ) → ℝ)
    (ρ : ℝ) (N : ℕ) (q : ℕ → Poly) : Label → ℝ :=
  ∑ k ∈ range N, m^k * dot v (fun j => F j (weighted ρ (q k)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem response_value (hl : ∀ j, IsLinearMap ℝ (fun p : Poly => F j (weighted ρ p)))
    {p : Poly} {N : ℕ} {q : ℕ → Poly}
    (ht : ∀ t, test ρ d t p = weighted ρ (∑ k ∈ range N, t^k • q k))
    (v : Label → σ → ℝ) (m : Label → ℝ) (i : Label) :
    response v m F ρ N q i = ∑ j, v i j * F j (test ρ d (m i) p) := by
  simp only [response,Finset.sum_apply,Pi.mul_apply,Pi.pow_apply,dot_apply,mul_sum,ht]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have he : F j (weighted ρ (∑ k ∈ range N, m i^k • q k)) =
      ∑ k ∈ range N, m i^k * F j (weighted ρ (q k)) :=
    combined (IsLinearMap.mk' _ (hl j)) (range N) (fun k => m i^k) q
  rw [he,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem annihilates (H : Faithful G Λ) (hm : m ∈ G) (hv : ∀ j, col v j ∈ G)
    (hdeg : ∀ᶠ n in U, ∀ i ∈ w n, (Q n i).natDegree ≤ d)
    (hl : ∀ j, IsLinearMap ℝ (fun p : Poly => F j (weighted ρ p)))
    (hu : ∀ g ∈ G, ∀ p, Tendsto (L w m h Q ρ g p) U
      (𝓝 (Λ (g * dot v (fun j => F j (weighted ρ p)))))) :
    Annihilates ρ d m v F := by
  intro i p
  obtain ⟨N,q,ht⟩ := test_combination ρ d p
  rw [← response_value hl ht]
  let r := response v m F ρ N q
  have hr : r ∈ G := G.sum_mem fun k _ => G.mul_mem (G.pow_mem hm k) (dot_mem hv _)
  have hz : Λ (r * r) = 0 := by
    have hu' := tendsto_finsetSum (range N) fun k _ =>
      hu _ (G.mul_mem hr (G.pow_mem hm k)) (q k)
    have hlim : Tendsto (fun n => ∑ k ∈ range N, L w m h Q ρ (r * m^k) (q k) n) U
        (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hdeg] with n hn
      exact (finite_test (m := m) (h := h) ht hn r).symm
    have he := tendsto_nhds_unique hu' hlim
    conv_lhs => arg 1; rhs; unfold r response
    rw [mul_sum,H.sum _ _ (fun k _ => G.mul_mem hr (G.mul_mem (G.pow_mem hm k)
      (dot_mem hv _)))]
    simpa only [mul_assoc] using he
  have hr' : r = 0 := by
    by_contra hn
    exact (H.pos r hr hn).ne' hz
  exact congrFun hr' i
end OrchardTriple.FiniteRank.First
end
end SourceFirstIdentity
section SourceFirstMoment
open Finset MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.First
open Moment Transverse
open Arrays (U)
variable {Label σ : Type*} {G : Subalgebra ℝ (Label → ℝ)}
    {Λ : (Label → ℝ) → ℝ} {v : Label → σ → ℝ}
variable [Fintype σ] {w : ℕ → Finset Label} {m : Label → ℝ} {h : ℕ → Label → ℝ}
    {Q : ℕ → Label → Polynomial ℝ} {ρ : ℝ} {d : ℕ}
variable {F : σ → (Pt → ℝ) → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem projected (T : Poly →ₗ[ℝ] ℝ) (a : σ → ℝ) (P : σ → Poly) :
    T (proj a P) = ∑ j, a j * T (P j) := by
  simp only [proj,MvPolynomial.C_mul',map_sum,map_smul,smul_eq_mul]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem finite_orthogonal (n : ℕ) (P : σ → Poly)
    (ho : ∑ i ∈ w n, alongQ (weighted ρ (proj (v i) P)) (m i) (h n i) (Q n i) = 0) :
    ∑ j, L w m h Q ρ (col v j) (P j) n = 0 := by
  simp only [L,← sum_div]
  rw [sum_comm]
  apply div_eq_zero_iff.mpr
  left
  refine Eq.trans (sum_congr rfl fun i _ => ?_) ho
  exact (projected (lineForm ρ (m i) (h n i) (Q n i)) (v i) P).symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem orthogonal (H : Faithful G Λ) (hv : ∀ j, col v j ∈ G)
    (ho : ∀ᶠ n in U, ∀ P : σ → Poly, (∀ j, (P j).totalDegree ≤ d+1) →
      (∀ i, (dSlope (m i))^[d+1] (proj (v i) P) = 0) →
      ∑ i ∈ w n, alongQ (weighted ρ (proj (v i) P)) (m i) (h n i) (Q n i) = 0)
    (hl : ∀ j, IsLinearMap ℝ (fun p : Poly => F j (weighted ρ p)))
    (hu : ∀ g ∈ G, ∀ p, Tendsto (L w m h Q ρ g p) U
      (𝓝 (Λ (g * dot v (fun j => F j (weighted ρ p)))))) :
    Orthogonal ρ d m v (gram Λ v) F := by
  intro P hP hd
  have hu' := tendsto_finsetSum univ fun j _ => hu _ (hv j) (P j)
  have ht : Tendsto (fun n => ∑ j, L w m h Q ρ (col v j) (P j) n) U (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ho] with n hn
    exact (finite_orthogonal n P (hn P hP hd)).symm
  have he := tendsto_nhds_unique hu' ht
  have hx (j : σ) : F j (weighted ρ (proj (gram Λ v j) P)) =
      ∑ k, gram Λ v j k * F j (weighted ρ (P k)) :=
    projected (IsLinearMap.mk' _ (hl j)) (gram Λ v j) P
  simp_rw [hx]
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl fun j _ => ?_) he
  rw [H.expand hv (hv j)]
  refine sum_congr rfl fun k _ => ?_
  rw [gram,mul_comm (col v k)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem first_vanish {Site : Type*} {atRole : Site → Fin 3 → Label}
    (hρ : 0 < ρ) (hFrame : Slope.Frame atRole m v 2) (hk : d ≤ 1) (hs : Spans v)
    (H : Faithful G Λ) (hm : m ∈ G) (hv : ∀ j, (fun i => v i j) ∈ G)
    (hdeg : ∀ᶠ n in U, ∀ i ∈ w n, (Q n i).natDegree ≤ d)
    (ho : ∀ᶠ n in U, ∀ P : σ → Poly, (∀ j, (P j).totalDegree ≤ d+1) →
      (∀ i, (dSlope (m i))^[d+1] (proj (v i) P) = 0) →
      ∑ i ∈ w n, alongQ (weighted ρ (proj (v i) P)) (m i) (h n i) (Q n i) = 0)
    (hlim : ∀ g ∈ G, ∀ p : Poly, ∃ t, Tendsto (L w m h Q ρ g p) U (𝓝 t))
    (hzero : ∀ g ∈ G, (∀ j, Λ (g * (fun i => v i j)) = 0) →
      ∀ p, Tendsto (L w m h Q ρ g p) U (𝓝 0)) :
    ∀ g ∈ G, ∀ p, Tendsto (L w m h Q ρ g p) U (𝓝 0) := by
  have hv' : ∀ j, col v j ∈ G := hv
  have hp := H.positive hv' hs
  obtain ⟨F,hl,hu⟩ := projection H hv' hp hlim hzero
  have ha := annihilates H hm hv' hdeg hl hu
  have hb := orthogonal H hv' ho hl hu
  have hz := weighted_vanish hρ hFrame hk hs F hl ha hp hb
  intro g hg p
  have ht := hu g hg p
  simpa only [dot,hz,zero_smul,sum_const_zero,mul_zero,H.zero] using ht
end OrchardTriple.FiniteRank.First
end
end SourceFirstMoment
section SourceTransverseDensity
open Finset MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Transverse
open Moment
open Sweep (Off along integral_difference sum_error to_zero close_limit)
variable {C M a ρ ε : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def valueHom : Poly →ₐ[ℝ] C(Pt, ℝ) where
  toFun p := ⟨value p,continuous_value p⟩
  map_zero' := ContinuousMap.ext value_zero
  map_add' p q := ContinuousMap.ext (value_add p q)
  map_one' := ContinuousMap.ext fun z => by change value 1 z = 1; simp [value]
  map_mul' p q := ContinuousMap.ext (value_mul p q)
  commutes' c := ContinuousMap.ext fun z => by
    change value (algebraMap ℝ Poly c) z = c
    rw [MvPolynomial.algebraMap_eq,value_C]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem value_separates : valueHom.range.SeparatesPoints := by
  intro z w hzw
  have he (j : Fin 2) : value (MvPolynomial.X j) z ≠ value (MvPolynomial.X j) w →
      ∃ f ∈ (fun g : C(Pt, ℝ) => (g : Pt → ℝ)) '' (valueHom.range : Set C(Pt, ℝ)), f z ≠ f w :=
    fun h => ⟨_,⟨valueHom _,⟨MvPolynomial.X j,rfl⟩,rfl⟩,h⟩
  by_cases h : z.1 = w.1
  · apply he 1
    simp [value]
    exact fun h' => hzw (Prod.ext h h')
  apply he 0
  simpa [value] using h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem poly_approx {f : Pt → ℝ} (hf : Continuous f) {K : Set Pt} (hK : IsCompact K)
    (he : 0 < ε) : ∃ p : Poly, ∀ z ∈ K, |f z - value p z| ≤ ε := by
  obtain ⟨g,hm,hg⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      value_separates ⟨f,hf⟩ hK he
  obtain ⟨p,rfl⟩ := valueHom.mem_range.mp hm
  refine ⟨p,fun z hz => ?_⟩
  rw [abs_sub_comm,← Real.norm_eq_abs]
  exact (hg _ hz).le
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem level_min {K : Set Pt} (hK : IsCompact K)
    {f : Pt → ℝ} (hf : Continuous f) (hs : ∀ z ∉ disk ρ, f z = 0)
    (he : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, ε ≤ |f z| → δ ≤ weight ρ z := by
  let S := K ∩ {z | ε ≤ |f z|}
  by_cases h : S.Nonempty
  · obtain ⟨z,hz,hz'⟩ := (hK.inter_right (isClosed_le continuous_const hf.abs)).exists_isMinOn
      h (continuous_weight ρ).continuousOn
    refine ⟨weight ρ z,weight_pos ?_,fun w hw hw' => hz' ⟨hw,hw'⟩⟩
    by_contra hm
    have hu : ε ≤ |f z| := hz.2
    rw [hs z hm,abs_zero] at hu
    exact he.not_ge hu
  exact ⟨1,one_pos,fun z hz hz' => (h ⟨z,hz,hz'⟩).elim⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem weighted_approx {f : Pt → ℝ} (hf : Continuous f) (hs : ∀ z ∉ disk ρ, f z = 0)
    (he : 0 < ε) : ∃ p : Poly, ∀ z, |f z - weighted ρ p z| ≤ ε := by
  let K := Metric.closedBall (0 : Pt) (|ρ|+1)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨δ,hδ,hl⟩ := level_min hK hf hs (half_pos he)
  let d (z : Pt) := max δ (weight ρ z)
  have hd (z : Pt) : 0 < d z := hδ.trans_le (le_max_left _ _)
  let g (z : Pt) := f z / d z
  have hg : Continuous g := hf.div (continuous_const.max (continuous_weight _))
    (fun z => (hd z).ne')
  obtain ⟨p,hp⟩ := poly_approx hg hK
    (by positivity : 0 < ε/2/(ρ^2+1))
  refine ⟨p,fun z => ?_⟩
  by_cases hz : z ∈ disk ρ
  · have hk : z ∈ K := by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (fits_disk ρ z hz).le
    have hw := weight_pos hz
    have hu : weight ρ z ≤ ρ^2+1 := by
      rw [weight,max_le_iff]
      constructor <;> nlinarith [sq_nonneg z.1,sq_nonneg z.2]
    have h₁ : |f z - weight ρ z * g z| ≤ ε/2 := by
      rcases le_total (ε/2) |f z| with hv|hv
      · have hv' : d z = weight ρ z := max_eq_right (hl z hk hv)
        rw [show g z = f z / d z from rfl,hv',mul_div_cancel₀ _ hw.ne',sub_self,abs_zero]
        exact (half_pos he).le
      have hh : weight ρ z / d z ≤ 1 := (div_le_one (hd z)).mpr (le_max_right _ _)
      have hr : 0 ≤ weight ρ z / d z := div_nonneg hw.le (hd z).le
      rw [show f z - weight ρ z * g z = (1-weight ρ z / d z)*f z by unfold g; ring,
        abs_mul,abs_of_nonneg (sub_nonneg.mpr hh)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hv
    have h₂ : |weight ρ z * g z - weighted ρ p z| ≤ ε/2 := by
      rw [weighted,← mul_sub,abs_mul,abs_of_pos hw]
      exact (mul_le_mul hu (hp _ hk) (abs_nonneg _) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity))
    exact (abs_sub_le _ (weight ρ z * g z) _).trans ((add_le_add h₁ h₂).trans_eq (add_halves ε))
  rw [hs z hz,weighted_off _ hz,sub_self,abs_zero]
  exact he.le
end OrchardTriple.FiniteRank.Transverse
end
end SourceTransverseDensity
section SourceTransverseApprox
open Finset MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Transverse
open Moment
open Sweep (Off along integral_difference sum_error to_zero close_limit)
variable {C M a ρ ε : ℝ}
variable {ι Label : Type*} {F : Filter ι} {I : ι → Finset Label} {R : ι → ℕ}
    {m g : Label → ℝ} {h : ι → Label → ℝ} {Q : ι → Label → Polynomial ℝ}
    {Ω : Set Pt} {A : ℝ} {φ : Pt → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def average (I : ι → Finset Label) (R : ι → ℕ) (g m : Label → ℝ)
    (h : ι → Label → ℝ) (Q : ι → Label → Polynomial ℝ) (i : ι) (f : Pt → ℝ) : ℝ :=
  (∑ l ∈ I i, g l * alongQ f (m l) (h i l) (Q i l)) / (R i:ℝ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Control (C : ℝ) (I : Finset Label) (R : ℕ) (g m : Label → ℝ)
    (Q : Label → Polynomial ℝ) : Prop :=
  0 < R ∧ (I.card:ℝ) ≤ C*R ∧
  ∀ l ∈ I, |m l| ≤ C ∧ |g l| ≤ C ∧ Bounded C (Q l)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Controlled (F : Filter ι) (M : ℝ) (T : ι → (Pt → ℝ) → ℝ) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ i in F, ∀ f u : Pt → ℝ, Continuous f → Continuous u →
    Off f M → Off u M → ∀ e : ℝ, 0 ≤ e → (∀ z, |f z - u z| ≤ e) →
      |T i f - T i u| ≤ L * e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Weak (F : Filter ι) (Ω : Set Pt) (A : ℝ) (T : ι → (Pt → ℝ) → ℝ) : Prop :=
  ∀ f : Pt → ℝ, Continuous f → (∀ z ∉ Ω, f z = 0) →
    Tendsto (fun i => T i f) F (𝓝 (A * ∫ z, f z))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem average_controlled (hM : 0 ≤ M) (hc : 0 ≤ C)
    (hi : ∀ᶠ i in F, Control C (I i) (R i) g m (Q i)) (h : ι → Label → ℝ) :
    Controlled F M (average I R g m h Q) := by
  obtain ⟨B,hB,hb⟩ := bounded_eval C M
  refine ⟨C^2 * B * (2*M),by positivity,?_⟩
  filter_upwards [hi] with i hi'
  obtain ⟨hr,hn,hu⟩ := hi'
  intro f u hf hu' hs ht e he hem
  unfold average
  apply le_trans (avg_error hr hc hn (show 0 ≤ e * B * (2*M) by positivity)
    (fun l hl => (hu l hl).2.1) ?_) (le_of_eq (by ring))
  intro l hl
  have hc' : Continuous (fun x => (x,m l*x+h i l)) := by fun_prop
  have hq := (Q i l).continuous
  apply integral_difference hM ((hf.comp hc').mul hq) ((hu'.comp hc').mul hq)
  · intro x hx
    dsimp
    rw [off_graph hs _ _ hx,zero_mul]
  · intro x hx
    dsimp
    rw [off_graph ht _ _ hx,zero_mul]
  intro x
  dsimp
  rw [← sub_mul,abs_mul]
  rcases le_total |x| M with hx|hx
  · exact mul_le_mul (hem _) (hb _ (hu _ hl).2.2 _ hx) (abs_nonneg _) he
  rw [off_graph hs _ _ hx,off_graph ht _ _ hx,sub_self,abs_zero,zero_mul]
  positivity
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem weak_of_weighted {T : ι → (Pt → ℝ) → ℝ} (ht : Controlled F (|ρ|+1) T)
    (hw : ∀ p : Poly, Tendsto (fun i => T i (weighted ρ p)) F (𝓝 0)) :
    Weak F (disk ρ) 0 T := by
  obtain ⟨L,_,hl⟩ := ht
  intro f hf hs
  rw [zero_mul]
  refine to_zero (L+1) fun e he => ?_
  obtain ⟨p,hp⟩ := weighted_approx hf hs he
  filter_upwards [hl,Metric.tendsto_nhds.mp (hw p) e he] with i hi hi'
  rw [Real.dist_eq,sub_zero] at hi'
  have hu := hi f _ hf (continuous_weighted _ _) ((fits_disk ρ).off hs)
    ((fits_disk ρ).off (fun _ hz => weighted_off p hz)) e he.le hp
  have hb := abs_sub_le (T i f) (T i (weighted ρ p)) 0
  rw [sub_zero,sub_zero] at hb
  exact hb.trans ((add_le_add hu hi'.le).trans_eq (by ring))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Weak.uniform {T : ι → (Pt → ℝ) → ℝ} (hw : Weak F Ω A T)
    (ht : Controlled F M T) (hM : Fits Ω M)
    {P : Type*} [MetricSpace P] [CompactSpace P] (f : P → Pt → ℝ)
    (hf : Continuous (Function.uncurry f)) (hs : ∀ p z, z ∉ Ω → f p z = 0)
    (hε : 0 < ε) :
    ∀ᶠ i in F, ∀ p, |T i (f p) - A * (∫ z, f p z)| ≤ ε := by
  obtain ⟨L,hL,hl⟩ := ht
  let V := volume.real (Metric.closedBall (0 : Pt) M)
  have hv : 0 ≤ V := by unfold V; positivity
  let e := ε / (L+1+|A| * V)
  have he : 0 < e := by unfold e; positivity
  have hc (p : P) : Continuous (f p) := hf.comp (continuous_const.prodMk continuous_id)
  have ho (p : P) : Off (f p) M := hM.off (hs p)
  have hi (p : P) : Integrable (f p) := (hc p).integrable_of_hasCompactSupport (ho p).compact
  obtain ⟨η,hη,hη'⟩ := Metric.uniformContinuous_iff.mp (uniform_family hf ho) e he
  obtain ⟨S,_,hS,hp⟩ := isCompact_univ (X := P) |>.finite_cover_balls hη
  have hw' : ∀ᶠ i in F, ∀ p ∈ S, |T i (f p) - A * (∫ z, f p z)| ≤ e := by
    refine (eventually_all_finite hS).mpr fun p _ => ?_
    filter_upwards [Metric.tendsto_nhds.mp (hw (f p) (hc p) (hs p)) e he] with i hi'
    rw [Real.dist_eq] at hi'
    exact hi'.le
  filter_upwards [hl,hw'] with i hu hu'
  intro p
  obtain ⟨q,hq⟩ := Set.mem_iUnion.mp (hp (Set.mem_univ p))
  obtain ⟨hq',hd⟩ := Set.mem_iUnion.mp hq
  have hb (z : Pt) : |f p z - f q z| ≤ e := by
    rw [← Real.dist_eq]
    exact (hη' (a := (p,z)) (b := (q,z)) (by
      rw [Prod.dist_eq,dist_self]
      exact max_lt hd hη)).le
  have he₁ := hu _ _ (hc p) (hc q) (ho p) (ho q) _ he.le hb
  have he₂ := hu' q hq'
  have he₃ : |A * (∫ z, f q z) - A * (∫ z, f p z)| ≤ |A| * (e * V) := by
    rw [abs_sub_comm,← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (integral_error (hi p) (hi q) (ho p) (ho q) hb)
      (abs_nonneg _)
  apply (abs_sub_le _ (T i (f q)) _).trans
  apply (add_le_add he₁ ((abs_sub_le _ _ _).trans (add_le_add he₂ he₃))).trans
  have he' : (L+1+|A| * V) * e = ε := mul_div_cancel₀ _ (by positivity)
  linarith only [he']
end OrchardTriple.FiniteRank.Transverse
end
end SourceTransverseApprox
section SourceFirstBounded
open Finset MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.First
open Moment Transverse
open Arrays (U)
variable {Label σ : Type*} {G : Subalgebra ℝ (Label → ℝ)}
    {Λ : (Label → ℝ) → ℝ} {v : Label → σ → ℝ}
variable {w : ℕ → Finset Label} {m : Label → ℝ} {h : ℕ → Label → ℝ}
    {Q : ℕ → Label → Polynomial ℝ} {ρ : ℝ} {d : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem exists_limit {C : ℝ} (hc : 0 ≤ C) (h : ℕ → Label → ℝ) (ρ : ℝ)
    {g : Label → ℝ} (hi : ∀ᶠ n in U, ((w n).card:ℝ) ≤ C*n ∧
      ∀ l ∈ w n, |m l| ≤ C ∧ |g l| ≤ C ∧ Bounded C (Q n l)) (p : Poly) :
    ∃ t, Tendsto (L w m h Q ρ g p) U (𝓝 t) := by
  have hh : ∀ᶠ n in U, Control C (w n) n g m (Q n) := by
    filter_upwards [hi,(eventually_gt_atTop 0).filter_mono Arrays.U_le] with n hn hn'
    exact ⟨hn',hn⟩
  have hu := average_controlled (R := id) (by positivity : 0 ≤ |ρ|+1) hc hh h
  obtain ⟨B,hB,hb⟩ := hu
  have ho : Sweep.Off (weighted ρ p) (|ρ|+1) := (fits_disk _).off (fun _ hz => weighted_off p hz)
  have he := continuous_weighted ρ p
  obtain ⟨M,hM,hm⟩ := ho.bound he
  refine ⟨_,Arrays.limit_bounded (M := B*M) ?_⟩
  filter_upwards [hb] with n hn
  have hz : Sweep.Off (fun _ : Pt => (0:ℝ)) (|ρ|+1) := fun _ _ => rfl
  have hx := hn _ _ he continuous_const ho hz M hM.le (fun z => by simpa using hm z)
  have hy : ∀ a b q, alongQ (fun _ => 0) a b q = 0 := by simp [alongQ]
  simpa only [L,Transverse.average,id_eq,hy,mul_zero,sum_const_zero,zero_div,sub_zero] using hx
end OrchardTriple.FiniteRank.First
end
end SourceFirstBounded
section SourceFirstAttributes
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Rooted Arrays
variable {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {P : B.Physical D}
    {d : ℕ} {v : B.Decoration d}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def attributes (P : B.Physical D) (v : B.Decoration d) :
    Subalgebra ℝ (Live B D → ℝ) := {
  carrier := {g | ∃ f : Fin 3 → Feature d → ℝ, (∀ r, Continuous (f r)) ∧
    ∀ l : Live B D, g l = f (B.role l.val) (P.feature v l.val)},
  algebraMap_mem' c := ⟨fun _ _ => c, fun _ => continuous_const, fun _ => rfl⟩,
  mul_mem' := by
    rintro g h ⟨f,hf,hg⟩ ⟨u,hu,hh⟩
    exact ⟨fun r t => f r t * u r t,fun r => (hf r).mul (hu r),fun l =>
      congrArg₂ (· * ·) (hg l) (hh l)⟩, add_mem' := by
    rintro g h ⟨f,hf,hg⟩ ⟨u,hu,hh⟩
    exact ⟨fun r t => f r t + u r t,fun r => (hf r).add (hu r),fun l =>
      congrArg₂ (· + ·) (hg l) (hh l)⟩ }
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem slope_mem (P : B.Physical D) (v : B.Decoration d) :
    slope B D ∈ attributes P v :=
  ⟨fun _ t => t.2.1,fun _ => continuous_snd.fst,fun _ => rfl⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem coordinate_mem (P : B.Physical D) (v : B.Decoration d) (j : Fin d) :
    (fun l => vec D v l j) ∈ attributes P v :=
  ⟨fun _ t => t.1 j,fun _ => (continuous_apply j).comp continuous_fst,fun _ => rfl⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def observable (P : B.Physical D) (r : Fin 3) (g : Live B D → ℝ) : Index → ℝ :=
  B.cells fun p => if h : B.live D (B.atRole p r) then
    P.speed (B.atRole p r) * g ⟨B.atRole p r,h⟩ else 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def rate (P : B.Physical D) (r : Fin 3) (g : Live B D → ℝ) : ℝ :=
  jac P.A * spatialMean (observable P r g)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def totalIntensity (P : B.Physical D) (g : Live B D → ℝ) : ℝ :=
  ∑ r : Fin 3, rate P r g
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem observable_eq (hg : P.Geometry) {g : Live B D → ℝ} {f : Fin 3 → Feature d → ℝ}
    (h : ∀ l : Live B D, g l = f (B.role l.val) (P.feature v l.val)) (r : Fin 3) :
    observable P r g = P.liveField v r (scaleFeature (f r)) := by
  unfold observable Physical.liveField
  congr 1
  funext p
  split
  next hl =>
    rw [h,scale_feature hg]
    simp [B.role_at]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rate_eq (hg : P.Geometry) {g : Live B D → ℝ} {f : Fin 3 → Feature d → ℝ}
    (h : ∀ l : Live B D, g l = f (B.role l.val) (P.feature v l.val)) (r : Fin 3) :
    rate P r g = intensity P v r (f r) := by
  rw [rate,observable_eq hg h,intensity]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rate_limit (hg : P.Geometry) (hv : P.Generic v)
    {g : Live B D → ℝ} (h : g ∈ attributes P v) (r : Fin 3) :
    Tendsto (fun n : ℕ => jac P.A * rectangle (observable P r g) true true n n)
      atTop (𝓝 (rate P r g)) := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨c,hc,_⟩ := hv.flags r _ (continuous_scaleFeature (hf r))
  rw [rate,observable_eq hg he,mean_value hc.1]
  apply Filter.Tendsto.const_mul
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := hc.1 true true ε hε
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [Real.dist_eq]
  exact hm n hn n hn
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem observable_add (P : B.Physical D) (r : Fin 3) (g u : Live B D → ℝ) :
    observable P r (g+u) = observable P r g + observable P r u := by
  funext p
  simp only [observable,cells,Pi.add_apply,mul_add]
  split
  · split <;> simp
  simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem observable_smul (P : B.Physical D) (r : Fin 3) (g : Live B D → ℝ) (c : ℝ) :
    observable P r (c • g) = c • observable P r g := by
  funext p
  simp only [observable,cells,Pi.smul_apply,smul_eq_mul]
  split
  · split <;> simp [mul_left_comm]
  simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rate_add (hg : P.Geometry) (hv : P.Generic v) (r : Fin 3)
    {g u : Live B D → ℝ} (h : g ∈ attributes P v) (hu : u ∈ attributes P v) :
    rate P r (g+u) = rate P r g + rate P r u := by
  refine tendsto_nhds_unique (rate_limit hg hv ((attributes P v).add_mem h hu) r) ?_
  simpa only [observable_add,rectangle,Pi.add_apply,expect_add_distrib,mul_add] using
    (rate_limit hg hv h r).add (rate_limit hg hv hu r)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rate_smul (hg : P.Geometry) (hv : P.Generic v) (r : Fin 3)
    {g : Live B D → ℝ} (h : g ∈ attributes P v) (c : ℝ) :
    rate P r (c • g) = c * rate P r g := by
  refine tendsto_nhds_unique (rate_limit hg hv ((attributes P v).smul_mem h c) r) ?_
  simpa only [observable_smul,rectangle,Pi.smul_apply,smul_eq_mul,← mul_expect,
    mul_left_comm (jac P.A) c] using (rate_limit hg hv h r).const_mul c
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rate_nonneg (hg : P.Geometry) (hv : P.Generic v) (r : Fin 3)
    {g : Live B D → ℝ} (h : g ∈ attributes P v) (hn : ∀ l, 0 ≤ g l) :
    0 ≤ rate P r g := by
  apply ge_of_tendsto' (rate_limit hg hv h r)
  intro n
  apply mul_nonneg (jac_pos _).le
  apply expect_nonneg
  intro b _
  apply expect_nonneg
  intro i _
  unfold observable cells
  split
  · dsimp only
    split
    · exact mul_nonneg (hg.speed_pos _).le (hn _)
    exact le_rfl
  exact le_rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem faithful (hg : P.Geometry) (hv : P.Generic v) :
    First.Faithful (attributes P v) (totalIntensity P) := by
  constructor
  · intro f hf g hg'
    rw [totalIntensity,totalIntensity,totalIntensity,← sum_add_distrib]
    exact sum_congr rfl fun r _ => rate_add hg hv r hf hg'
  · intro c f hf
    rw [totalIntensity,totalIntensity,mul_sum]
    exact sum_congr rfl fun r _ => rate_smul hg hv r hf c
  intro g h hn
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hn
  have hh : ∀ j, 0 ≤ (g * g) j := fun j => mul_self_nonneg (g j)
  apply sum_pos' (fun r _ => rate_nonneg hg hv r ((attributes P v).mul_mem h h) hh)
  obtain ⟨f,hf,he⟩ := h
  have he' (j : Live B D) : (g*g) j =
      (fun r t => (f r t)^2) (B.role j.val) (P.feature v j.val) := by
    simp only [Pi.mul_apply,he,sq]
  refine ⟨B.role l.val,mem_univ _,?_⟩
  rw [rate_eq (f := fun r t => (f r t)^2) hg he']
  apply intensity_pos hg hv ((hf _).pow 2) (fun _ => sq_nonneg _) rfl l.property
  rw [Pi.pow_apply,← he]
  exact sq_pos_of_ne_zero hl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem attribute_bound (hg : P.Geometry) (hv : P.Generic v)
    {g : Live B D → ℝ} (h : g ∈ attributes P v) :
    ∃ C : ℝ, 0 < C ∧ ∀ l, |g l| ≤ C := by
  obtain ⟨f,hf,he⟩ := h
  choose C hC hc using fun r => attr_bound hg hv (hf r)
  refine ⟨∑ r, C r,sum_pos (fun r _ => hC r) univ_nonempty,fun l => ?_⟩
  rw [he]
  exact (hc _ _ l.property).trans (single_le_sum (fun r _ => (hC r).le) (mem_univ _))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def byRole (r : Fin 3) (g : Live B D → ℝ) (l : Live B D) : ℝ :=
  if B.role l.val = r then g l else 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem byRole_mem (r : Fin 3) {g : Live B D → ℝ} (h : g ∈ attributes P v) :
    byRole r g ∈ attributes P v := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨fun s t => if s = r then f s t else 0,fun s => ?_,fun l => ?_⟩
  · by_cases hs : s = r
    · simpa only [if_pos hs] using hf s
    simp only [if_neg hs]
    exact continuous_const
  rw [byRole,he]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem intensity_byRole (P : B.Physical D) (r : Fin 3) (g : Live B D → ℝ) :
    totalIntensity P (byRole r g) = rate P r g := by
  unfold totalIntensity
  rw [sum_eq_single r]
  · have he : observable P r (byRole r g) = observable P r g := by
      unfold observable
      simp only [byRole,B.role_at,if_true]
    rw [rate,rate,he]
  · intro s _ hs
    have he : observable P s (byRole r g) = 0 := by
      funext p
      simp [observable,byRole,cells,B.role_at,hs]
    have hm : spatialMean 0 = 0 := by
      apply mean_value
      intro u v ε hε
      exact ⟨0,fun i _ j _ => by simpa [rectangle] using hε⟩
    rw [rate,he,hm,mul_zero]
  · exact fun h => (h (mem_univ _)).elim
end OrchardTriple.FiniteRank.Sweep
end
end SourceFirstAttributes
section SourceSectionPair
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Section
open Moment Transverse
variable {ρ m h : ℝ} {p q : Polynomial ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem foot_identity (m h : ℝ) :
    (foot m h)^2 + (m * foot m h + h)^2 = rad2 m h := by
  unfold foot rad2
  field_simp
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem point_nonzero (hh : rad2 m h < ρ^2) (hp : p ≠ 0) :
    ∃ x, (x, m*x+h) ∈ disk ρ ∧ p.eval x ≠ 0 := by
  let S := {x : ℝ | (x,m*x+h) ∈ disk ρ}
  have ho : IsOpen S := (open_disk ρ).preimage (show Continuous (fun x : ℝ => (x,m*x+h))
    from by fun_prop)
  have he : foot m h ∈ S := by
    change 0 < ρ^2 - (foot m h)^2 - (m*foot m h + h)^2
    linarith only [foot_identity m h, hh]
  by_contra! h'
  apply hp
  apply Polynomial.eq_zero_of_infinite_isRoot
  exact (infinite_of_mem_nhds _ (ho.mem_nhds he)).mono fun x hx => h' x hx
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem line_off (ρ m h x : ℝ) (hx : x ∉ Metric.closedBall (0 : ℝ) (|ρ|+1)) :
    weight ρ (x,m*x+h) = 0 := by
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hx
  unfold weight
  apply max_eq_left
  dsimp only
  by_contra! hz
  have hh := (disk_bounds (ρ := ρ) (z := (x,m*x+h)) hz).1
  dsimp only at hh
  linarith only [hh, hx]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def linePair (ρ m h : ℝ) (p q : Polynomial ℝ) :=
  ∫ x : ℝ, weight ρ (x,m*x+h) * p.eval x * q.eval x
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pairContinuous (ρ m h : ℝ) (p q : Polynomial ℝ) :
    Continuous (fun x : ℝ => weight ρ (x,m*x+h) * p.eval x * q.eval x) :=
  (((continuous_weight ρ).comp (show Continuous (fun x : ℝ => (x,m*x+h)) from by fun_prop)).mul
    p.continuous).mul q.continuous
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pairIntegrable (ρ m h : ℝ) (p q : Polynomial ℝ) :
    Integrable (fun x : ℝ => weight ρ (x,m*x+h) * p.eval x * q.eval x) volume := by
  apply (pairContinuous ρ m h p q).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℝ) (|ρ|+1))
  intro x hx
  by_contra he
  exact hx (by dsimp only; rw [line_off ρ m h x he, zero_mul, zero_mul])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem linePair_nonneg (ρ m h : ℝ) (p : Polynomial ℝ) : 0 ≤ linePair ρ m h p p := by
  apply integral_nonneg
  intro x
  dsimp only [Pi.zero_apply]
  rw [mul_assoc, ← sq]
  exact mul_nonneg (weight_nonneg _ _) (sq_nonneg _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem linePair_pos (hh : rad2 m h < ρ^2) (hp : p ≠ 0) : 0 < linePair ρ m h p p := by
  obtain ⟨x, hx, hr⟩ := point_nonzero hh hp
  apply integral_pos_of_integrable_nonneg_nonzero (pairContinuous _ _ _ _ _)
    (pairIntegrable _ _ _ _ _) _ (x := x)
  · rw [mul_assoc, ← sq]
    exact (mul_pos (weight_pos hx) (sq_pos_of_ne_zero hr)).ne'
  · intro y
    dsimp only [Pi.zero_apply]
    rw [mul_assoc, ← sq]
    exact mul_nonneg (weight_nonneg _ _) (sq_nonneg _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem square_along (ρ m h : ℝ) (p : Polynomial ℝ) :
    alongQ (weight ρ) m h (p^2) = linePair ρ m h p p := by
  simp only [alongQ, linePair, Polynomial.eval_mul, sq, mul_assoc]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem projected_along (ρ m h : ℝ) (P : Poly) (q : Polynomial ℝ) :
    alongQ (weighted ρ P) m h q = linePair ρ m h (line m h P) q := by
  simp only [alongQ, linePair, weighted, line_eval]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem linePair_comm (ρ m h : ℝ) (p q : Polynomial ℝ) :
    linePair ρ m h p q = linePair ρ m h q p := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun _ => mul_right_comm _ _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem linePair_add (ρ m h : ℝ) (p q u : Polynomial ℝ) :
    linePair ρ m h (p+q) u = linePair ρ m h p u + linePair ρ m h q u := by
  simp only [linePair, Polynomial.eval_add, mul_add, add_mul]
  exact integral_add (pairIntegrable _ _ _ _ _) (pairIntegrable _ _ _ _ _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem linePair_smul (ρ m h z : ℝ) (p q : Polynomial ℝ) :
    linePair ρ m h (z • p) q = z * linePair ρ m h p q := by
  simp only [linePair, Polynomial.eval_smul, smul_eq_mul, mul_left_comm (weight ρ _) z, mul_assoc]
  exact integral_const_mul _ _
variable {Label : Type*} [Fintype Label]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Rows (Label : Type*) := Label → Polynomial ℝ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def pairing (ρ : ℝ) (m h : Label → ℝ) : Rows Label →ₗ[ℝ] Module.Dual ℝ (Rows Label) where
  toFun p :=
    { toFun := fun q => ∑ i, linePair ρ (m i) (h i) (q i) (p i)
      map_add' := by
        intro q u
        simp only [Pi.add_apply, linePair_add, sum_add_distrib]
      map_smul' := by
        intro z q
        simp only [Pi.smul_apply, linePair_smul, ← mul_sum, RingHom.id_apply, smul_eq_mul] }
  map_add' := by
    intro p q
    apply LinearMap.ext
    intro u
    change (∑ i, linePair ρ (m i) (h i) (u i) (p i + q i)) =
      (∑ i, linePair ρ (m i) (h i) (u i) (p i)) + ∑ i, linePair ρ (m i) (h i) (u i) (q i)
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [linePair_comm, linePair_add, linePair_comm _ _ _ (p i), linePair_comm _ _ _ (q i)]
  map_smul' := by
    intro z p
    apply LinearMap.ext
    intro u
    change (∑ i, linePair ρ (m i) (h i) (u i) (z • p i)) =
      z * ∑ i, linePair ρ (m i) (h i) (u i) (p i)
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [linePair_comm, linePair_smul, linePair_comm]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pairing_pos {m h : Label → ℝ} (hh : ∀ i, rad2 (m i) (h i) < ρ^2)
    {q : Rows Label} (hq : q ≠ 0) : 0 < pairing ρ m h q q := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hq
  exact sum_pos' (fun j _ => linePair_nonneg ρ (m j) (h j) (q j))
    ⟨i, mem_univ i, linePair_pos (hh i) hi⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def restrictedPair (ρ : ℝ) (m h : Label → ℝ) (V : Submodule ℝ (Rows Label)) :
    V →ₗ[ℝ] Module.Dual ℝ V where
  toFun p := (pairing ρ m h p.val).domRestrict V
  map_add' := by intro p q; ext; simp
  map_smul' := by intro z p; ext; simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem projection {m h : Label → ℝ} (hh : ∀ i, rad2 (m i) (h i) < ρ^2)
    (V : Submodule ℝ (Rows Label)) [FiniteDimensional ℝ V] (q : Rows Label) :
    ∃ p ∈ V, ∀ u ∈ V, pairing ρ m h (q-p) u = 0 := by
  have hs : Function.Surjective (restrictedPair ρ m h V) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℝ) (V := V) (V₂ := Module.Dual ℝ V) (Subspace.dual_finrank_eq (K := ℝ) (V := V)).symm).mp
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    apply Subtype.ext
    change p.val = 0
    by_contra hn
    have hz : pairing ρ m h p.val p.val = 0 := DFunLike.congr_fun hp p
    exact (pairing_pos hh hn).ne' hz
  obtain ⟨p, hp⟩ := hs ((pairing ρ m h q).domRestrict V)
  refine ⟨p.val, p.property, fun u hu => ?_⟩
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  have hcongr := DFunLike.congr_fun hp ⟨u,hu⟩
  dsimp only [restrictedPair] at hcongr
  simp only [LinearMap.domRestrict_apply] at hcongr
  exact hcongr.symm
end OrchardTriple.FiniteRank.Section
end
end SourceSectionPair
section SourceSectionImage
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Section
open Moment Transverse
variable {Site Label σ : Type*} [Fintype σ] {m h : Label → ℝ}
    {v : Label → σ → ℝ} {a : Site → Fin 3 → Label} {X : Site → ℝ × ℝ} {d : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem proj_zero (b : σ → ℝ) : proj b 0 = 0 := by simp [proj]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem proj_add (b : σ → ℝ) (G H : σ → Poly) :
    proj b (G+H) = proj b G + proj b H := by
  simp only [proj, Pi.add_apply, mul_add, sum_add_distrib]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem proj_smul (b : σ → ℝ) (z : ℝ) (G : σ → Poly) :
    proj b (z • G) = MvPolynomial.C z * proj b G := by
  simp only [proj, Pi.smul_apply, ← MvPolynomial.C_mul', mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem iter_zero (l : ℝ) (n : ℕ) : (dSlope l)^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [dSlope]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem iter_add (l : ℝ) (n : ℕ) (p q : Poly) :
    (dSlope l)^[n] (p+q) = (dSlope l)^[n] p + (dSlope l)^[n] q := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, dSlope_add]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem iter_smul (l : ℝ) (n : ℕ) (z : ℝ) (p : Poly) :
    (dSlope l)^[n] (MvPolynomial.C z * p) = MvPolynomial.C z * (dSlope l)^[n] p := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, dSlope_C_mul]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def images (m h : Label → ℝ) (v : Label → σ → ℝ) (d : ℕ) :
    Submodule ℝ (Rows Label) := {
  carrier := {q | ∃ G : σ → Poly, (∀ j, (G j).totalDegree ≤ d+1) ∧
    (∀ i, (dSlope (m i))^[d+1] (proj (v i) G) = 0) ∧
    ∀ i, line (m i) (h i) (proj (v i) G) = q i},
  zero_mem' := by
    refine ⟨0, ?_, ?_, ?_⟩
    · intro j
      simp
    · intro i
      rw [proj_zero, iter_zero]
    · intro i
      rw [proj_zero, map_zero]
      rfl,
  smul_mem' := by
    rintro z p ⟨G, hG, hd, he⟩
    refine ⟨z • G, ?_, ?_, ?_⟩
    · exact fun j => (MvPolynomial.totalDegree_smul_le _ _).trans (hG j)
    · intro i
      rw [proj_smul, iter_smul, hd i, mul_zero]
    · intro i
      rw [proj_smul, map_mul, he]
      simp only [line, MvPolynomial.eval₂Hom_C, Polynomial.C_mul', Pi.smul_apply], add_mem' := by
    rintro p q ⟨G, hG, hd, he⟩ ⟨H, hH, hu, hf⟩
    refine ⟨G+H, ?_, ?_, ?_⟩
    · exact fun j => (MvPolynomial.totalDegree_add _ _).trans (max_le (hG j) (hH j))
    · intro i
      rw [proj_add, iter_add, hd i, hu i, add_zero]
    · intro i
      rw [proj_add, map_add, he, hf]
      rfl }
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem images_degree {p : Rows Label} (hp : p ∈ images m h v d) (i : Label) :
    (p i).natDegree ≤ d := by
  obtain ⟨G, _, hd, he⟩ := hp
  rw [← he]
  exact line_degree (hd i) _

end OrchardTriple.FiniteRank.Section
end
end SourceSectionImage
end
end
