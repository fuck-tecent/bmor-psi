import Mathlib
import Conjectures.Erdos.P588.Part004

/-
Part of the port of ThVerg/open-math-agents pull request 275920 (commit 44de71b5eb1ea99501b996db5388d63f6fe7fbb2,
Apache License, Version 2.0), modified: comments removed and split into parts. See Conjectures.Erdos.P588.
-/


section SourceSlopeFactor

open Finset
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Slope

variable {Site Label σ : Type*}

open Polynomial

variable {atRole : Site → Fin 4 → Label} {m h : Label → ℝ}
    {v : Label → σ → ℝ} {D r : ℕ} {P : Label → Polynomial ℝ}

theorem Frame.affine_interp (H : Frame atRole m v D)
    (hc : ∀ j, (fun i => (P i).coeff j) ∈ evalOn v 1) (e : Site) :
    ∃ A B : Polynomial ℝ,
      (∀ t, extValue atRole P (.inr (e,ratio atRole m e t)) = A + C t * B) ∧
      ∀ j, P (atRole e j) = A + C (m (atRole e j)) * B := by
  let B := C (m (atRole e 1) - m (atRole e 0))⁻¹ * (P (atRole e 1) - P (atRole e 0))
  let A := P (atRole e 0) - C (m (atRole e 0)) * B
  have he (t : ℝ) : extValue atRole P (.inr (e,ratio atRole m e t)) = A + C t * B := by
    simp only [extValue,Sum.elim_inr,ratio,Polynomial.smul_eq_C_mul,div_eq_mul_inv,
      map_mul,map_sub,A,B]
    ring
  refine ⟨A,B,he,?_⟩
  intro j
  rw [← he]
  exact Polynomial.ext fun k => by rw [ext_coeff,H.redraw_at (hc k)]

theorem Frame.factor_on_span (H : Frame atRole m v D) (hr : r ≤ D)
    (hc : ∀ j, (fun i => (P i).coeff j) ∈ evalOn v 1)
    (hd : ∀ i, (P i).natDegree ≤ r) (hz : ∀ i, (P i).eval (m i) = 0) (e : Site) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ r-1 ∧
      (∀ j, P (atRole e j) = (X - C (m (atRole e j))) * q) ∧
      ∀ t, extValue atRole P (.inr (e,ratio atRole m e t)) = (X - C t) * q := by
  obtain ⟨A,B,hspan,hlabel⟩ := H.affine_interp hc e
  have hA : A + X * B = 0 := by
    apply Polynomial.funext
    intro t
    have hh := H.extend_eval hr hc hd hz e t
    rw [hspan,eval_add,eval_mul,eval_C] at hh
    rwa [eval_add,eval_mul,eval_X,eval_zero]
  have he (t : ℝ) : A + C t * B = (X - C t) * (-B) := by
    rw [eq_neg_of_add_eq_zero_left hA]
    ring
  refine ⟨-B,?_,fun j => (hlabel j).trans (he _),fun t => (hspan t).trans (he t)⟩
  by_cases hn : -B = 0
  · simp [hn]
  have hh := hd (atRole e 0)
  rw [hlabel,he,natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C] at hh
  omega

theorem Frame.vanish_high (H : Frame atRole m v D) (hr : r ≤ D)
    (hc : ∀ j, (fun i => (P i).coeff j) ∈ evalOn v 1)
    (hd : ∀ i, (P i).natDegree ≤ r)
    (hz : ∀ i, (P i).eval (m i) = 0)
    (hz' : ∀ i, (P i).derivative.eval (m i) = 0) : P = 0 := by
  funext i
  obtain ⟨e,j,rfl⟩ := H.used i
  obtain ⟨q,_,hlabel,hspan⟩ := H.factor_on_span hr hc hd hz e
  have hq : q = 0 := by
    apply Polynomial.funext
    intro t
    have h := H.extend_deriv hr hc hd hz' e t
    rw [hspan] at h
    simpa only [derivative_mul,map_sub,derivative_X,derivative_C,sub_zero,one_mul,
      eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero,eval_zero] using h
  rw [hlabel,hq,mul_zero]
  rfl

def Reduced (a : Site → Fin 4 → Label) (m h : Label → ℝ) (v : Label → σ → ℝ)
    (d : ℕ) (target : Label → ℝ → ℝ) : Prop :=
  ∃ P : ℕ → Label → Polynomial ℝ,
    (∀ r ≤ d+1, ∀ j, (fun i => (P r i).coeff j) ∈ evalOn v 1) ∧
    (∀ e, ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧
      ∀ j, P (d+1) (a e j) = (X - C (m (a e j))) * q) ∧
    ∀ i x, target i x = ∑ r ∈ range (d+2), piece r (P r i) x (m i * x + h i)

theorem Frame.reduce (H : Frame atRole m v D) {d : ℕ} (hD : d+1 ≤ D)
    {target : Label → ℝ → ℝ} (hp : Represents m h v d D target) :
    Reduced atRole m h v d target := by
  obtain ⟨P,hd,hc,hz,hz',he⟩ := hp
  refine ⟨P,fun r hr => hc r (hr.trans hD),?_,?_⟩
  · intro e
    obtain ⟨q,hq,hl,_⟩ := H.factor_on_span hD (hc _ hD) (hd _ hD)
      (hz _ hD (Nat.lt_succ_self _)) e
    exact ⟨q,hq,hl⟩
  · intro i x
    rw [he]
    symm
    apply sum_subset (range_mono (Nat.succ_le_succ hD))
    intro r hr hr'
    have h : r ≤ D := Nat.le_of_lt_succ (mem_range.mp hr)
    have h' : d+1 < r := by rw [mem_range] at hr'; omega
    rw [H.vanish_high h (hc _ h) (hd _ h) (hz _ h (by omega)) (hz' _ h h')]
    simp [piece]

end FourLines.FiniteRank.Slope
end
end SourceSlopeFactor

section SourceMomentDegree

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Moment

variable {σ : Type*}

variable {Label Site : Type*} [Fintype σ] {m h : Label → ℝ}
    {v : Label → σ → ℝ} {d D : ℕ}

def Spans (v : Label → σ → ℝ) : Prop :=
  ∀ a : σ → ℝ, (∀ i, ∑ j, v i j * a j = 0) → a = 0

theorem proj_coeff_mem (v : Label → σ → ℝ) (G : σ → Poly) (r k : ℕ) :
    (fun i => (component (proj (v i) G) r).coeff k) ∈ evalOn v 1 := by
  have he : (fun i => (component (proj (v i) G) r).coeff k) =
      ∑ j, (component (G j) r).coeff k • (fun i => v i j) := by
    funext i
    rw [component_coeff_proj,Finset.sum_apply]
    exact sum_congr rfl fun j _ => by rw [Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [he]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (evalOn_coord _ _)

theorem eval_vanish {p : Poly} {m : ℝ} (hd : (dSlope m)^[d+1] p = 0)
    {r : ℕ} (hr : d < r) : (component p r).eval m = 0 := by
  rw [← line_coeff]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt ((line_degree hd 0).trans_lt hr)

theorem derivative_vanish {p : Poly} {m : ℝ} (hd : (dSlope m)^[d+1] p = 0)
    {r : ℕ} (hr : d+1 < r) : (component p r).derivative.eval m = 0 := by
  cases r with
  | zero => omega
  | succ r =>
    rw [component_vertical]
    exact eval_vanish (d := d) (by rw [iterate_vertical,hd,map_zero]) (by omega)

theorem represents (G : σ → Poly) (hG : ∀ j, (G j).totalDegree ≤ D)
    (hd : ∀ i, (dSlope (m i))^[d+1] (proj (v i) G) = 0) :
    Slope.Represents m h v d D (fun i x => value (proj (v i) G) (x,m i*x+h i)) :=
  ⟨fun r i => component (proj (v i) G) r,fun _ _ _ => component_degree _ _,
    fun r _ k => proj_coeff_mem _ _ r k,fun _ _ hr i => eval_vanish (hd i) hr,
    fun _ _ hr i => derivative_vanish (hd i) hr,fun i _ =>
      value_expand ((radial_degree _).trans (degree_proj hG (v i))) _ _⟩

open Slope

theorem iterate_mem {T : Type*} {x : T → σ → ℝ} {μ : T → ℝ} (hu : μ ∈ evalOn x 1)
    (G : σ → Poly) (k : ℕ) (s : Fin 2 →₀ ℕ) :
    (fun i => ((dSlope (μ i))^[k] (proj (x i) G)).coeff s) ∈ evalOn x (k+1) := by
  induction k generalizing s with
  | zero =>
    have he : (fun i => (proj (x i) G).coeff s) =
        ∑ j, (G j).coeff s • (fun i => x i j) := by
      funext i
      rw [proj,coeff_sum,Finset.sum_apply]
      exact sum_congr rfl fun j _ => by rw [coeff_C_mul,Pi.smul_apply,smul_eq_mul,mul_comm]
    simp only [Function.iterate_zero_apply,he]
    exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (evalOn_coord _ _)
  | succ k ih =>
    let P (i : T) := (dSlope (μ i))^[k] (proj (x i) G)
    have hd (j : Fin 2) : (fun i => (pderiv j (P i)).coeff s) ∈ evalOn x (k+1) := by
      have hh := Submodule.smul_mem (evalOn x (k+1)) ((s j : ℝ)+1)
        (ih (s + Finsupp.single j 1))
      simpa only [P,coeff_pderiv,Pi.smul_def,smul_eq_mul,mul_comm] using hh
    simp only [Function.iterate_succ_apply',dSlope,MvPolynomial.coeff_add,coeff_C_mul]
    have hh := evalOn_mul_mem hu (hd 1)
    rw [add_comm 1] at hh
    exact Submodule.add_mem _ (evalOn_mono x (Nat.le_succ _) (hd 0)) hh

theorem ext_component (a : Site → Fin 4 → Label) (v : Label → σ → ℝ) (G : σ → Poly)
    (r : ℕ) (z : Expanded Site Label) :
    component (proj (extPoint a v z) G) r =
      extValue a (fun i => component (proj (v i) G) r) z := by
  apply Polynomial.ext
  intro k
  rw [ext_coeff,component_coeff_proj]
  rcases z with i | ⟨e,t⟩
  · exact (component_coeff_proj _ _ _ _).symm
  simp only [ext_inr,component_coeff_proj,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  change (v (a e 0) j + t * (v (a e 1) j - v (a e 0) j)) * _ = _
  ring

theorem vanish_on_span {a : Site → Fin 4 → Label}
    (H : Slope.Frame a m v 2) (hk : d ≤ 1) (G : σ → Poly)
    (hd : ∀ i, (dSlope (m i))^[d+1] (proj (v i) G) = 0)
    {r : ℕ} (hr : d+1 < r) :
    (fun i => component (proj (v i) G) r) = 0 := by
  let P (i : Label) := component (proj (v i) G) r
  funext i
  obtain ⟨e,j,rfl⟩ := H.used i
  have he (t : ℝ) : (dSlope t)^[d+1] (proj (extPoint a v
      (.inr (e,ratio a m e t))) G) = 0 := by
    apply MvPolynomial.ext
    intro s
    have hz (i : Label) : ((dSlope (extValue a m (.inl i)))^[d+1]
        (proj (extPoint a v (.inl i)) G)).coeff s = 0 := by
      change ((dSlope (m i))^[d+1] (proj (v i) G)).coeff s = 0
      rw [hd]
      simp
    have hh := H.ext_zero (by omega : d+1+1 ≤ 2+1)
      (iterate_mem (ext_mem H.slope) G (d+1) s) hz e (ratio a m e t)
    rw [H.at_slope e t] at hh
    simpa using hh
  obtain ⟨A,B,hspan,hlabel⟩ := H.affine_interp (P := P) (proj_coeff_mem v G r) e
  have eq (t : ℝ) : component (proj (extPoint a v (.inr (e,ratio a m e t))) G) r =
      A + Polynomial.C t * B := (ext_component ..).trans (hspan t)
  have hA : A + Polynomial.X * B = 0 := by
    apply Polynomial.funext
    intro t
    have hh := eval_vanish (he t) (r := r) (by omega)
    rw [eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C] at hh
    rwa [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_zero]
  have hB : B = 0 := by
    apply Polynomial.funext
    intro t
    have hh := derivative_vanish (he t) hr
    rw [eq,eq_neg_of_add_eq_zero_left hA] at hh
    simp only [map_add,map_neg,Polynomial.derivative_mul,Polynomial.derivative_X,
      Polynomial.derivative_C,one_mul,zero_mul,zero_add,Polynomial.eval_add,Polynomial.eval_neg,
      Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C] at hh
    rw [Polynomial.eval_zero]
    linarith
  change P (a e j) = 0
  rw [hlabel,eq_neg_of_add_eq_zero_left hA,hB]
  simp

theorem degree_reduction {atRole : Site → Fin 4 → Label}
    (H : Slope.Frame atRole m v 2) (hk : d ≤ 1) (hs : Spans v)
    (G : σ → Poly) (hG : ∀ j, (G j).totalDegree ≤ D)
    (hd : ∀ i, (dSlope (m i))^[d+1] (proj (v i) G) = 0) :
    ∀ j, (G j).totalDegree ≤ d+1 := by
  intro j
  apply degree_of_components
  intro r hr
  by_cases h : r ≤ D
  · have he := vanish_on_span H hk G hd hr
    apply Polynomial.ext
    intro k
    have hz : (fun l => (component (G l) r).coeff k) = 0 := by
      apply hs
      intro i
      rw [← component_coeff_proj]
      exact (congrArg (fun p : Polynomial ℝ => p.coeff k) (congrFun he i)).trans
        (Polynomial.coeff_zero k)
    rw [Polynomial.coeff_zero]
    exact congrFun hz j
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (((radial_degree _).trans (hG j)).trans_lt (lt_of_not_ge h))

end FourLines.FiniteRank.Moment
end
end SourceMomentDegree

section SourceMomentShift

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Moment

variable {σ : Type*}

def part (ρ : ℝ) (i : Fin 2) (n : ℕ) (p : Poly) : Poly :=
  C ((n+2 : ℕ) : ℝ) * (pderiv i (shell ρ) * p) + shell ρ * pderiv i p

def step (ρ m : ℝ) (n : ℕ) (p : Poly) : Poly :=
  part ρ 0 n p + C m * part ρ 1 n p

def shift (ρ m : ℝ) : ℕ → Poly → Poly
  | 0, p => p
  | n+1, p => shift ρ m n (step ρ m n p)

theorem part_spec (ρ : ℝ) (i : Fin 2) (n : ℕ) (p : Poly) :
    pderiv i (shell ρ ^ (n+2) * p) = shell ρ ^ (n+1) * part ρ i n p := by
  rw [pderiv_mul,pderiv_pow,part,map_natCast,show n+2-1 = n+1 by omega,
    pow_succ (shell ρ) (n+1)]
  ring

theorem step_spec (ρ m : ℝ) (n : ℕ) (p : Poly) :
    dSlope m (shell ρ ^ (n+2) * p) = shell ρ ^ (n+1) * step ρ m n p := by
  rw [dSlope,part_spec,part_spec,step]
  ring

theorem shift_spec (ρ m : ℝ) (n : ℕ) (p : Poly) :
    (dSlope m)^[n] (shell ρ ^ (n+1) * p) = shell ρ * shift ρ m n p := by
  induction n generalizing p with
  | zero => simp [shift]
  | succ n ih => rw [Function.iterate_succ_apply,step_spec,ih,shift]

theorem cut_shell (ρ : ℝ) (p : Poly) :
    (disk ρ).indicator (value (shell ρ * p)) = weighted ρ p := by
  funext z
  by_cases hz : z ∈ disk ρ
  · rw [Set.indicator_of_mem hz,value_mul,value_shell,weighted,weight,max_eq_right
      (le_of_lt (show 0 < ρ^2-z.1^2-z.2^2 from hz))]
  · rw [Set.indicator_of_notMem hz,weighted_off _ hz]

theorem test_eq (ρ : ℝ) (d : ℕ) (m : ℝ) (p : Poly) :
    test ρ d m p = weighted ρ (shift ρ m (d+1) p) := by
  rw [test,shift_spec,cut_shell]

theorem degree_shell (ρ : ℝ) : (shell ρ).totalDegree ≤ 2 := by
  apply (totalDegree_sub _ _).trans
  apply max_le
  · exact (totalDegree_sub _ _).trans (by rw [totalDegree_C,totalDegree_X_pow]; decide)
  · exact (totalDegree_X_pow _ _).le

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

theorem degree_step (ρ m : ℝ) (n : ℕ) (p : Poly) :
    (step ρ m n p).totalDegree ≤ p.totalDegree + 1 := by
  refine (totalDegree_add _ _).trans (max_le (degree_part _ _ _ _) ?_)
  rw [C_mul']
  exact (totalDegree_smul_le _ _).trans (degree_part _ _ _ _)

theorem degree_shift (ρ m : ℝ) (n : ℕ) (p : Poly) :
    (shift ρ m n p).totalDegree ≤ p.totalDegree + n := by
  induction n generalizing p with
  | zero => simp [shift]
  | succ n ih =>
    rw [shift]
    exact (ih _).trans (by have := degree_step ρ m n p; omega)

private theorem shift_linear (ρ m : ℝ) (n : ℕ) (p q : Poly) (c : ℝ) :
    shift ρ m n (p+C c*q) = shift ρ m n p + C c * shift ρ m n q := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    have he : step ρ m n (p+C c*q) = step ρ m n p + C c * step ρ m n q := by
      simp only [step,part,map_add,pderiv_C_mul]
      ring
    rw [shift,he,ih,shift,shift]

theorem shift_polynomial (ρ : ℝ) (n : ℕ) (p : Poly) :
    ∃ T : Polynomial Poly, ∀ m : ℝ, shift ρ m n p = T.eval (C m) := by
  induction n generalizing p with
  | zero => exact ⟨Polynomial.C p,fun m => by rw [shift,Polynomial.eval_C]⟩
  | succ n ih =>
    obtain ⟨A,hA⟩ := ih (part ρ 0 n p)
    obtain ⟨B,hB⟩ := ih (part ρ 1 n p)
    refine ⟨A + Polynomial.X * B,fun m => ?_⟩
    rw [shift,step,shift_linear,hA,hB,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X]

theorem test_as_sum (ρ : ℝ) (d : ℕ) (p : Poly) :
    ∃ (N : ℕ) (q : ℕ → Poly), ∀ m z,
      test ρ d m p z = ∑ j ∈ range N, m^j * weighted ρ (q j) z := by
  obtain ⟨T,hT⟩ := shift_polynomial ρ (d+1) p
  refine ⟨T.natDegree + 1,T.coeff,fun m z => ?_⟩
  rw [test_eq,hT,Polynomial.eval_eq_sum_range,weighted,value,map_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul,map_pow,eval_C,weighted,value]
  ring

end FourLines.FiniteRank.Moment
end
end SourceMomentShift

section SourceMomentSupport

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Moment

variable {σ : Type*}

open MeasureTheory Filter Topology

theorem continuous_value (p : Poly) : Continuous (value p) := by
  apply p.continuous_eval.comp (show Continuous (fun z : Pt => (![z.1,z.2] : Fin 2 → ℝ)) from ?_)
  exact continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop

theorem continuous_weight (ρ : ℝ) : Continuous (weight ρ) := by
  unfold weight
  fun_prop

theorem continuous_weighted (ρ : ℝ) (p : Poly) : Continuous (weighted ρ p) :=
  (continuous_weight ρ).mul (continuous_value p)

theorem continuous_test (ρ : ℝ) (d : ℕ) (p : Poly) :
    Continuous (fun w : ℝ × Pt => test ρ d w.1 p w.2) := by
  obtain ⟨N,q,hq⟩ := test_as_sum ρ d p
  simp_rw [hq]
  exact continuous_finsetSum _ fun j _ =>
    (continuous_fst.pow _).mul ((continuous_weighted _ _).comp continuous_snd)

theorem open_disk (ρ : ℝ) : IsOpen (disk ρ) :=
  isOpen_lt continuous_const (show Continuous (fun z : Pt => ρ^2-z.1^2-z.2^2) by fun_prop)

theorem disk_bounds {ρ : ℝ} {z : Pt} (hz : z ∈ disk ρ) :
    |z.1| ≤ |ρ| ∧ |z.2| ≤ |ρ| := by
  change 0 < ρ^2-z.1^2-z.2^2 at hz
  rw [← sq_le_sq,← sq_le_sq]
  constructor <;> nlinarith [sq_nonneg z.1,sq_nonneg z.2]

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

theorem compact_weighted (ρ : ℝ) (p : Poly) : HasCompactSupport (weighted ρ p) :=
  compact_of_off fun _ hz => weighted_off p hz

theorem integrable_weighted (ρ : ℝ) (p : Poly) :
    Integrable (weighted ρ p) volume :=
  (continuous_weighted _ _).integrable_of_hasCompactSupport (compact_weighted _ _)

theorem weight_nonneg (ρ : ℝ) (z : Pt) : 0 ≤ weight ρ z := le_max_left _ _

theorem weight_pos {ρ : ℝ} {z : Pt} (hz : z ∈ disk ρ) : 0 < weight ρ z :=
  lt_of_lt_of_le hz (le_max_right _ _)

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

end FourLines.FiniteRank.Moment
end
end SourceMomentSupport

section SourceTransverseData

open Finset MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Transverse
open Moment
open Sweep (Off along integral_difference sum_error to_zero close_limit)

variable {C M a ρ ε : ℝ}

def hit (m h m' h' : ℝ) : Pt :=
  let x := (h'-h)/(m-m')
  (x,m*x+h)

theorem hit_swap {m h m' h' : ℝ} (hm : m ≠ m') :
    hit m h m' h' = hit m' h' m h := by
  have he : (h-h')/(m'-m) = (h'-h)/(m-m') := by
    rw [← neg_sub h' h,← neg_sub m m',neg_div_neg_eq]
  simp only [hit,he,Prod.mk.injEq,true_and]
  field_simp [sub_ne_zero.mpr hm]
  ring

def alongQ (f : Pt → ℝ) (m h : ℝ) (q : Polynomial ℝ) : ℝ :=
  ∫ x : ℝ, f (x,m*x+h) * q.eval x

@[simp] theorem alongQ_one (f : Pt → ℝ) (m h : ℝ) :
    alongQ f m h 1 = along f m h := by simp [alongQ,along]

def Bounded (C : ℝ) (q : Polynomial ℝ) : Prop :=
  q.natDegree ≤ 2 ∧ ∀ j ≤ 2, |q.coeff j| ≤ C

theorem Bounded.one (hc : 1 ≤ C) : Bounded C 1 := by
  refine ⟨by simp,fun j _ => ?_⟩
  rw [Polynomial.coeff_one]
  split <;> simp <;> linarith

theorem Bounded.mono {q : Polynomial ℝ} {D : ℝ} (hq : Bounded C q) (h : C ≤ D) :
    Bounded D q := ⟨hq.1,fun j hj => (hq.2 j hj).trans h⟩

abbrev Coeffs (C : ℝ) := ↥(Metric.closedBall (0 : Fin 3 → ℝ) C)

def Bounded.pack {q : Polynomial ℝ} (hq : Bounded C q) : Coeffs C :=
  ⟨fun j => q.coeff j.val, by
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (hq.2 0 (by decide)))).mpr
    intro j
    rw [Real.norm_eq_abs]
    exact hq.2 _ (Nat.le_of_lt_succ j.isLt)⟩

def polyval (v : Coeffs C) (x : ℝ) : ℝ := ∑ j : Fin 3, v.1 j * x^j.val

theorem Bounded.eval {q : Polynomial ℝ} (hq : Bounded C q) (x : ℝ) :
    polyval hq.pack x = q.eval x := by
  rw [Polynomial.eval_eq_sum_range' (n := 3) (Nat.lt_succ_iff.mpr hq.1)]
  exact Fin.sum_univ_eq_sum_range (fun j => q.coeff j * x^j) 3

theorem continuous_polyval (C : ℝ) :
    Continuous (fun w : Coeffs C × ℝ => polyval w.1 w.2) := by
  unfold polyval
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_snd.pow _)

theorem bounded_eval (C M : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ q : Polynomial ℝ, Bounded C q → ∀ x, |x| ≤ M → |q.eval x| ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_univ (X := Coeffs C) |>.prod
    (isCompact_closedBall (0:ℝ) M)).exists_bound_of_continuousOn
      (continuous_polyval C).continuousOn
  refine ⟨max 1 B, zero_lt_one.trans_le (le_max_left _ _),fun q hq x hx => ?_⟩
  rw [← hq.eval,← Real.norm_eq_abs]
  exact (hB (hq.pack,x) ⟨Set.mem_univ _,by rwa [Metric.mem_closedBall,dist_zero_right,
    Real.norm_eq_abs]⟩).trans (le_max_right _ _)

def Fits (Ω : Set Pt) (M : ℝ) : Prop := ∀ z ∈ Ω, ‖z‖ < M

theorem Fits.off {Ω : Set Pt} {f : Pt → ℝ} (h : Fits Ω M) (hf : ∀ z ∉ Ω, f z = 0) :
    Off f M :=
  fun z hz => hf z fun h' => (h z h').not_ge hz

theorem fits_disk (ρ : ℝ) : Fits (disk ρ) (|ρ|+1) := by
  intro z hz
  obtain ⟨h₁,h₂⟩ := disk_bounds hz
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (max_le h₁ h₂).trans_lt (lt_add_one _)

theorem fits_ball (M : ℝ) : Fits {z | ‖z‖ < M} M := fun _ h => h

theorem off_graph {f : Pt → ℝ} (h : Off f M) (x y : ℝ) (hx : M ≤ |x|) :
    f (x,y) = 0 := by
  apply h
  rw [Prod.norm_def]
  exact le_max_of_le_left (Real.norm_eq_abs x ▸ hx)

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

end FourLines.FiniteRank.Transverse
end
end SourceTransverseData

section SourceSectionData

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Section

open Moment Transverse
variable {Site Label σ : Type*}

def foot (m h : ℝ) := -m*h/(1+m^2)
def rad2 (m h : ℝ) := h^2/(1+m^2)
def clearance (L t : ℝ) := 16*(1+L^2)*t^2

def carries (a : Site → Fin 4 → Label) (i : Label) (e : Site) : Prop :=
  ∃ r, a e r = i

structure Good [Fintype Site] [Fintype Label] (a : Site → Fin 4 → Label)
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

structure Witness [Fintype Label] [Fintype σ] (a : Site → Fin 4 → Label)
    (X : Site → ℝ × ℝ) (m h : Label → ℝ) (v : Label → σ → ℝ)
    (ρ ε : ℝ) (R d : ℕ) (q : Label → Polynomial ℝ) : Prop where
  degree : ∀ i, (q i).natDegree ≤ d
  bounded : ∀ i, Bounded 1 (q i)
  compatible : Compatible a m fun e r => (q (a e r)).eval (X e).1
  orthogonal : ∀ G : σ → Poly, (∀ j, (G j).totalDegree ≤ d+1) →
    (∀ i, (dSlope (m i))^[d+1] (proj (v i) G) = 0) →
    ∑ i, alongQ (weighted ρ (proj (v i) G)) (m i) (h i) (q i) = 0
  energy : ε*R ≤ ∑ i, alongQ (weight ρ) (m i) (h i) ((q i)^2)

end FourLines.FiniteRank.Section
end
end SourceSectionData

section SourceSweepCore

open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Sweep
open Arrays

open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}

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

def badNodes (w : View) (G : Schedule D.tests) (B : Rooted S) (K : ℕ) :=
  (w.nodes B K).filter (fun p => B.bad G w.j p.val)

theorem mem_bad {p : B.Node} :
    p ∈ badNodes w G B K ↔ p ∈ w.nodes B K ∧ B.bad G w.j p.val := mem_filter

theorem bad_nodes_le (w : View) (G : Schedule D.tests) (B : Rooted S) (K : ℕ) :
    ((badNodes w G B K).card:ℝ) ≤
      ∑ p ∈ box w.q (K*w.R), gate (B.bad G w.j p) := by
  rw [gate_sum]
  exact Nat.cast_le.mpr (card_le_card_of_injOn Subtype.val
    (fun p hp => mem_filter.mpr ⟨mem_nodes.mp (mem_bad.mp hp).1,(mem_bad.mp hp).2⟩)
    Subtype.val_injective.injOn)

theorem Survey.bad_limit (s : Survey P G F Y) (K : ℕ) :
    Tendsto (fun i => ((badNodes (Y i) G B K).card:ℝ) / ((Y i).R:ℝ)^2) F (𝓝 0) :=
  squeeze_zero' (.of_forall fun _ => by positivity) (.of_forall fun _ =>
    div_le_div_of_nonneg_right (bad_nodes_le _ _ _ _) (sq_nonneg _)) (s.small K)

namespace Cut

variable (A : Cut P G) (w : View)

def dist2 (l : B.Carrier) := radius2 (B.slope l) (w.off P l)

def band := (w.active G B A.K).filter fun l => |dist2 (P := P) w l - A.ρ^2| ≤ margin L A.t

def damaged (l : B.Carrier) :=
  (badNodes w G B A.K).filter (B.incident l)

def removed := (w.active G B A.K).filter fun l => A.c * w.R < (A.damaged w l).card

def keep := (w.active G B A.K).filter fun l =>
  dist2 (P := P) w l < A.ρ^2 ∧ l ∉ A.removed w

def marks := (w.nodes B A.K).filter fun p => B.chosen D p ∧
  len2 (w.site P p) ≤ A.ρ^2 + margin L A.t ∧ ∀ r, B.atRole p r ∈ A.keep w

variable {w}

theorem mem_band {l : B.Carrier} :
    l ∈ A.band w ↔ l ∈ w.active G B A.K ∧ |dist2 (P := P) w l - A.ρ^2| ≤ margin L A.t :=
  mem_filter

theorem mem_keep {l : B.Carrier} :
    l ∈ A.keep w ↔ l ∈ w.active G B A.K ∧
      dist2 (P := P) w l < A.ρ^2 ∧ l ∉ A.removed w := mem_filter

theorem mem_removed {l : B.Carrier} :
    l ∈ A.removed w ↔ l ∈ w.active G B A.K ∧ A.c * w.R < (A.damaged w l).card := mem_filter

theorem mem_marks {p : B.Node} :
    p ∈ A.marks w ↔ p ∈ w.nodes B A.K ∧ B.chosen D p ∧
      len2 (w.site P p) ≤ A.ρ^2 + margin L A.t ∧ ∀ r, B.atRole p r ∈ A.keep w := mem_filter

theorem live {l : B.Carrier} (hl : l ∈ A.keep w) : B.live D l :=
  (mem_active.mp (A.mem_keep.mp hl).1).1

theorem damages {l : B.Carrier} (hl : l ∈ A.keep w) :
    ((A.damaged w l).card:ℝ) ≤ A.c * w.R := by
  obtain ⟨h,_,hh⟩ := A.mem_keep.mp hl
  exact le_of_not_gt (fun h' => hh (A.mem_removed.mpr ⟨h,h'⟩))

theorem total_damage (w : View) (I : Finset B.Carrier) :
    ∑ l ∈ I, ((A.damaged w l).card:ℝ) ≤ 4 * ((badNodes w G B A.K).card:ℝ) := by
  let W := badNodes w G B A.K
  have hh (r : Fin 4) : ∑ l ∈ roleSet B I r, ((A.damaged w l).card:ℝ) ≤ (W.card:ℝ) := by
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
  simpa using sum_le_sum (s := univ) (fun r _ => hh r)

theorem removed_card (w : View) :
    ((A.removed w).card:ℝ) * (A.c * w.R) ≤ 4 * ((badNodes w G B A.K).card:ℝ) := by
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum (fun l hl => (A.mem_removed.mp hl).2.le)).trans
    (A.total_damage w (A.removed w))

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

end FourLines.FiniteRank.Sweep
end
end SourceSweepCore

section SourceSweepRetain

open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Sweep
open Arrays

open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}

namespace Cut
variable (A : Cut P G)

def role (w : View) (p : A.marks w) (r : Fin 4) : A.keep w :=
  ⟨B.atRole p.val r,(A.mem_marks.mp p.property).2.2.2 r⟩

def X (w : View) (p : A.marks w) := w.site P p.val
def m (w : View) (l : A.keep w) := B.slope l.val
def h (w : View) (l : A.keep w) := w.off P l.val
def feat (w : View) (v : B.Decoration d) (l : A.keep w) := v l.val

theorem incident (w : View) : Incident (A.role w) (A.X w) (A.m w) (A.h w) :=
  fun p r => w.site_incident P (B.incident_at p.val r)

theorem carries {p : A.marks w} {l : A.keep w} :
    Section.carries (A.role w) l p ↔ B.incident l.val p.val := by
  constructor
  · rintro ⟨r,rfl⟩
    exact B.incident_at _ _
  rintro ⟨r,hr⟩
  exact ⟨r,Subtype.ext hr⟩

theorem node_disk {p : B.Node} (hp : p ∈ A.marks w) :
    len2 (w.site P p) ≤ 3 := by
  obtain ⟨_,_,hx,_⟩ := A.mem_marks.mp hp
  exact hx.trans (by linarith only [A.upper,A.thin])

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

def registered (w : View) (l : A.keep w) (x : ℝ) :=
  univ.filter fun p : A.marks w => Section.carries (A.role w) l p ∧ |(A.X w p).1 - x| ≤ A.t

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

end FourLines.FiniteRank.Sweep
end
end SourceSweepRetain

section SourceSweepGood

open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Sweep
open Arrays

open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}

namespace Cut
variable (A : Cut P G)

def Suitable (w : View) := Section.Good (A.role w) (A.X w) (A.m w) (A.h w)
  L a A.ρ A.t A.c w.R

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

end FourLines.FiniteRank.Sweep
end
end SourceSweepGood

section SourceSweepMissing

open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Sweep
open Arrays

open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}

namespace Cut
variable (A : Cut P G)

def lost (w : View) := badNodes w G B A.K ∪
  (A.removed w).biUnion fun l => w.through A.K l

theorem lost_card (w : View) (Z : B.Routing) (hr : 0 < w.R) :
    (A.lost w).card ≤ (badNodes w G B A.K).card +
      (A.removed w).card * ((2*stepBound L A.K A.K+1)*w.R) := by
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  apply card_biUnion_le.trans
  simpa only [sum_const,smul_eq_mul] using
    sum_le_sum (s := A.removed w) (fun l _ => through_card Z l hr A.K)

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

theorem mem_of_disk (s : Survey P G F Y) :
    ∀ᶠ i in F, ∀ p : B.Node, len2 ((Y i).site P p) < A.ρ^2 → p ∈ (Y i).nodes B A.K := by
  filter_upwards [s.inside] with i hi
  intro p hp
  have hh := hi p (by linarith only [hp,A.upper])
  exact mem_nodes.mpr (box_mono (Nat.mul_le_mul_right _ A.big) (mem_nodes.mp hh))

theorem kept {p : B.Node} (hn : p ∈ w.nodes B A.K) (hp : len2 (w.site P p) < A.ρ^2)
    (hh : p ∉ A.lost w) (r : Fin 4) (hl : B.live D (B.atRole p r)) :
    B.atRole p r ∈ A.keep w := by
  have hb : ¬ B.bad G w.j p.val :=
    fun h => hh (mem_union_left _ (mem_bad.mpr ⟨hn,h⟩))
  exact A.mem_keep.mpr ⟨mem_active.mpr ⟨hl,(p,r),rfl,hn,hb⟩,
    (radius2_le (w.site_incident P (B.incident_at p r))).trans_lt hp,fun h =>
    hh (mem_union_right _ (mem_biUnion.mpr ⟨_,h,mem_through.mpr ⟨hn,B.incident_at _ _⟩⟩))⟩

theorem marked {p : B.Node} (hn : p ∈ w.nodes B A.K) (hp : len2 (w.site P p) < A.ρ^2)
    (hh : p ∉ A.lost w) (hc : B.chosen D p) :
    p ∈ A.marks w := by
  exact A.mem_marks.mpr ⟨hn,hc,hp.le.trans (le_add_of_nonneg_right (by unfold margin;positivity)),
    fun r => A.kept hn hp hh r (P.good.chosen_live hc _)⟩

theorem selected_live (w : View) (p : A.marks w) :
    B.chosen D p.val := (A.mem_marks.mp p.property).2.1

theorem used (hs : A.Suitable w) (l : A.keep w) : ∃ p r, A.role w p r = l := by
  have hh := hs.rich l (Section.foot _ _) (by
    rw [sub_self,abs_zero];exact mul_nonneg (by norm_num) A.length.le)
  have hr := hs.posR
  have hc := A.density
  have hp := lt_of_lt_of_le (by positivity : 0 < A.c*w.R) hh
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.cast_pos.mp hp)
  exact ⟨p,(mem_filter.mp hp).2.1⟩

end Cut

end FourLines.FiniteRank.Sweep
end
end SourceSweepMissing

section SourceSweepPopulations

open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Sweep
open Arrays

open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}

def bump {E : Type*} [PseudoMetricSpace E] (z : E) (r : ℝ) (x : E) : ℝ :=
  max 0 (r-dist x z)

theorem bump_zero {E : Type*} [PseudoMetricSpace E] (z : E) {r : ℝ} (hr : 0 < r) :
    0 < bump z r z := by simpa [bump] using hr

theorem bump_pos {E : Type*} [PseudoMetricSpace E] {z x : E} {r : ℝ} :
    0 < bump z r x ↔ dist x z < r := by simp [bump]

theorem continuous_bump {E : Type*} [PseudoMetricSpace E] (z : E) (r : ℝ) :
    Continuous (bump z r) := by unfold bump;fun_prop

theorem off_bump {z : Pt} {r : ℝ} (hz : ‖z‖ ≤ 1) (hr : r ≤ 1) : Off (bump z r) 3 := by
  intro x hx
  unfold bump
  exact max_eq_left (by rw [dist_eq_norm]; linarith [norm_sub_norm_le x z])

theorem sum_support_bound {α : Type*} {S : Finset α} (f : α → ℝ)
    {C : ℝ} (h : ∀ i ∈ S, f i ≤ C) :
    ∑ i ∈ S, f i ≤ ((S.filter fun i => 0 < f i).card:ℝ) * C := by
  rw [← sum_filter_add_sum_filter_not S (fun i => 0 < f i),← nsmul_eq_mul,← sum_const]
  exact (add_le_of_nonpos_right (sum_nonpos (fun _ hi => le_of_not_gt (mem_filter.mp hi).2))).trans
    (sum_le_sum (fun _ hi => h _ (mem_filter.mp hi).1))

theorem cells_bound {f : B.Node → ℝ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ p, |f p| ≤ M) (p : Index) :
    |B.cells f p| ≤ M := by
  unfold cells
  split
  · exact h _
  exact abs_zero.trans_le hM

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

end FourLines.FiniteRank.Sweep
end
end SourceSweepPopulations

section SourceSweepRecurrence

open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Sweep
open Arrays

open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}

namespace Cut
variable (A : Cut P G)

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

theorem recurrent (s : Survey P G F Y) (Z : B.Routing) (hv : P.Generic v)
    {p : B.Node} (hp : B.chosen D p)
    {U₀ : Set (Fin 4 → Feature d)} (hu : IsOpen U₀) (h : P.feature v ∘ B.atRole p ∈ U₀) :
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

end FourLines.FiniteRank.Sweep
end
end SourceSweepRecurrence

section SourceFiniteDecor

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace Rooted

variable {L a δ : ℝ} {S : Patches L a δ} (B : Rooted S)

variable (D : S.Data) {d : ℕ} (v : B.Decoration d)

def markValues (f : (Fin 4 → Fin d → ℝ) → ℝ) : Index → ℝ :=
  B.cells (fun p => if B.chosen D p then f (v ∘ B.atRole p) else 0)

structure MarkRegular : Prop where
  bounded : ∃ C : ℝ, 0 < C ∧ ∀ l, ∀ j, |v l j| ≤ C
  marks : ∀ f : (Fin 4 → Fin d → ℝ) → ℝ, Continuous f →
    ∃ c : ℝ, Homogeneous (B.markValues D v f) c ∧
      ((∀ x, 0 ≤ f x) → ∀ p, B.chosen D p → 0 < f (v ∘ B.atRole p) → 0 < c)

def Redraws : Prop :=
  ∀ p, B.chosen D p → ∀ j, detTest (B.slope ∘ B.atRole p) (fun r => v (B.atRole p r) j) = 0

def Spans : Prop :=
  ∀ θ : Fin d → ℝ, (∀ l, B.live D l → ∑ j, v l j * θ j = 0) → θ = 0

variable {B D v}

theorem Physical.Generic.regular {P : B.Physical D} (h : P.Generic v) : B.MarkRegular D v := by
  refine ⟨h.bounded,?_⟩
  intro f hf
  let g := fun x : Fin 4 → Feature d => f (fun r => (x r).1)
  have hg : Continuous g := hf.comp (continuous_pi fun r => (continuous_apply r).fst)
  obtain ⟨c,hc,he⟩ := h.marks g hg
  exact ⟨c,hc,fun hp => he (fun x => hp _)⟩

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteDecor

section SourceSweepLive

open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Sweep
open Arrays

open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}

abbrev Live (B : Rooted S) (D : S.Data) := {l : B.Carrier // B.live D l}
abbrev Chosen (B : Rooted S) (D : S.Data) := {p : B.Node // B.chosen D p}

def vec (D : S.Data) (v : B.Decoration d) (l : Live B D) : Fin d → ℝ := v l.val
def slope (B : Rooted S) (D : S.Data) (l : Live B D) := B.slope l.val

def liveRole (P : B.Physical D) (p : Chosen B D) (r : Fin 4) : Live B D :=
  ⟨B.atRole p.val r,P.good.chosen_live p.property r⟩

def View.height (w : View) (P : B.Physical D) (l : Live B D) := w.off P l.val

def Cut.window (A : Cut P G) (w : View) : Finset (Live B D) :=
  Finset.subtype (B.live D) (A.keep w)

theorem Cut.mem_window (A : Cut P G) {l : Live B D} :
    l ∈ A.window w ↔ l.val ∈ A.keep w := mem_subtype

def View.population (w : View) (G : Schedule D.tests) (B : Rooted S) (K : ℕ) :
    Finset (Live B D) := Finset.subtype (B.live D) (w.active G B K)

theorem mem_population {l : Live B D} :
    l ∈ w.population G B K ↔ l.val ∈ w.active G B K := mem_subtype

def group (I : Finset (Live B D)) (r : Fin 4) := I.filter fun l => B.role l.val = r

theorem mem_group {I : Finset (Live B D)} {r : Fin 4} {l : Live B D} :
    l ∈ group I r ↔ l ∈ I ∧ B.role l.val = r := mem_filter

end FourLines.FiniteRank.Sweep
end
end SourceSweepLive

section SourceSweepFlag

open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Sweep
open Arrays Rooted

variable {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}

def flagMean (w : View) (P : B.Physical D) (K:ℕ) (u : Live B D → Pt → ℝ) :=
  (∑ p ∈ w.nodes B K, ∑ r : Fin 4,
    if hl : B.live D (B.atRole p r) then
      P.speed (B.atRole p r) * u ⟨_,hl⟩ (w.pos P p)
    else 0) / (w.R:ℝ)^2

end FourLines.FiniteRank.Sweep
end
end SourceSweepFlag

section SourceSweepFlagSum

open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Sweep
open Arrays Rooted

variable {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}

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
      ∑ p ∈ w.nodes B K, ∑ r : Fin 4, f (B.atRole p r) p := by
    rw [role_sum, sum_comm (s := w.nodes B K)]
    exact sum_congr rfl fun r _ =>
      (sum_through w K W r f).trans (sum_congr rfl fun p _ => he _ p)
  change (∑ p ∈ w.nodes B K, ∑ r : Fin 4, f (B.atRole p r) p) / (w.R:ℝ)^2 = _
  rw [← hh, sq, div_mul_eq_div_div]
  unfold W
  rw [sum_image Subtype.val_injective.injOn, sum_div]
  congr 1
  apply sum_congr rfl
  intro l _
  simp only [f,dif_pos l.property,← mul_sum, ViewSample,mul_div_assoc]

theorem flagMean_weighted (w : View) (P : B.Physical D) (K : ℕ)
    (I : Finset (Live B D)) (g : Live B D → ℝ) (u : Live B D → Pt → ℝ)
    (hu : ∀ l ∉ I, ∀ z, u l z = 0) :
    flagMean w P K (fun l z => g l * u l z) =
      (∑ l ∈ I, g l * ViewSample w P K (u l) l.val) / w.R := by
  rw [flagMean_eq w P K I _ (fun l hl z => by rw [hu l hl z,mul_zero])]
  simp only [ViewSample,← mul_sum,mul_div_assoc,mul_left_comm (g _)]

end FourLines.FiniteRank.Sweep
end
end SourceSweepFlagSum

section SourceSweepFlagTests

open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Sweep
open Arrays Rooted

variable {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {T : Type*} [Fintype T]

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

theorem sample_tests (w : View) (P : B.Physical D) (K : ℕ)
    (f : T → Pt → ℝ) (c : T → ℝ) (l : B.Carrier) :
    ViewSample w P K (fun z => ∑ j, c j * f j z) l =
      ∑ j, c j * ViewSample w P K (f j) l := by
  unfold ViewSample
  rw [sum_comm, sum_div, mul_sum]
  exact sum_congr rfl fun j _ => by rw [← mul_sum]; ring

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

def monomialTest (f : Pt → ℝ) (j : Fin 3 × Fin 3) (z : Pt) :=
  f z * z.1^j.1.val * z.1^j.2.val

def pairCoeff (q q' : Polynomial ℝ) (j : Fin 3 × Fin 3) :=
  q.coeff j.1.val * q'.coeff j.2.val

theorem pairCoeff_le {q q' : Polynomial ℝ} (hq : Bounded 1 q) (hq' : Bounded 1 q')
    (j : Fin 3 × Fin 3) : |pairCoeff q q' j| ≤ 1 := by
  rw [pairCoeff,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hq.2 _ (Nat.le_of_lt_succ j.1.isLt))).trans
    (hq'.2 _ (Nat.le_of_lt_succ j.2.isLt))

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

end FourLines.FiniteRank.Sweep
end
end SourceSweepFlagTests

section SourceMomentGram

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Moment

variable {σ : Type*}

open MeasureTheory

def pair (ρ : ℝ) (p q : Poly) : ℝ := ∫ z : Pt, weighted ρ p z * value q z

theorem pair_integrable (ρ : ℝ) (p q : Poly) :
    Integrable (fun z => weighted ρ p z * value q z) volume :=
  ((continuous_weighted _ _).mul (continuous_value _)).integrable_of_hasCompactSupport
    (compact_of_off (ρ := ρ) fun _ hz => by rw [Pi.mul_apply,weighted_off _ hz,zero_mul])

theorem pair_comm (ρ : ℝ) (p q : Poly) : pair ρ p q = pair ρ q p := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by simp only [weighted]; ring

theorem pair_add (ρ : ℝ) (p q u : Poly) :
    pair ρ (p+q) u = pair ρ p u + pair ρ q u := by
  simp only [pair,weighted_add,Pi.add_apply,add_mul]
  exact integral_add (pair_integrable _ _ _) (pair_integrable _ _ _)

theorem pair_smul (ρ c : ℝ) (p q : Poly) : pair ρ (c • p) q = c * pair ρ p q := by
  simp only [pair,weighted_smul,Pi.smul_apply,smul_eq_mul,mul_assoc]
  exact integral_const_mul _ _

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

theorem gram_apply (ρ : ℝ) (D : ℕ) (p q : restrictTotalDegree (Fin 2) ℝ D) :
    gram ρ D p q = pair ρ q.val p.val := rfl

set_option maxHeartbeats 1000000 in
theorem gram_surjective {ρ : ℝ} (hρ : 0 < ρ) (D : ℕ) : Function.Surjective (gram ρ D) := by
  have hfin : Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ D) =
      Module.finrank ℝ (Module.Dual ℝ (restrictTotalDegree (Fin 2) ℝ D)) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := restrictTotalDegree (Fin 2) ℝ D)).symm
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro p hp
  apply Subtype.ext
  change p.val = 0
  by_contra hn
  have h : pair ρ p.val p.val = 0 := by
    have h0 := DFunLike.congr_fun hp p
    rw [LinearMap.zero_apply, gram_apply] at h0
    exact h0
  have hg := pair_pos hρ 0 hn
  rw [pow_zero,one_mul,h] at hg
  exact lt_irrefl _ hg

theorem gram_representation {ρ : ℝ} (hρ : 0 < ρ) (D : ℕ)
    (F : (Pt → ℝ) → ℝ) (hl : IsLinearMap ℝ (fun p : Poly => F (weighted ρ p))) :
    ∃ G : Poly, G.totalDegree ≤ D ∧
      ∀ p : Poly, p.totalDegree ≤ D → F (weighted ρ p) = pair ρ p G := by
  let L : Poly →ₗ[ℝ] ℝ := hl.mk' _
  obtain ⟨g,hg⟩ := gram_surjective hρ D (L.domRestrict _)
  refine ⟨g.val,(mem_restrictTotalDegree _ _ _).mp g.property,fun p hp => ?_⟩
  exact (DFunLike.congr_fun hg ⟨p,(mem_restrictTotalDegree _ _ _).mpr hp⟩).symm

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

end FourLines.FiniteRank.Moment
end
end SourceMomentGram

section SourceMomentParts

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Moment

variable {σ : Type*}

open Filter Topology MeasureTheory

private theorem cut_derivative {b f g : ℝ → ℝ} (hb : Continuous b)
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

private def sectionWeight (ρ m h : ℝ) (n : ℕ) (p : Poly) (x : ℝ) : ℝ :=
  weighted ρ (shell ρ ^ n * p) (x,m*x+h)

private theorem section_cut (ρ m h : ℝ) (n : ℕ) (p : Poly) :
    sectionWeight ρ m h n p =
      {x | 0 < ρ^2-x^2-(m*x+h)^2}.indicator
        (fun x => value (shell ρ ^ (n+1) * p) (x,m*x+h)) := by
  funext x
  rw [sectionWeight,← cut_shell,← mul_assoc,← pow_succ']
  exact (Set.indicator_comp_right (s := disk ρ) (g := value (shell ρ ^ (n+1) * p))
    (x := x) (fun u => (u,m*u+h))).symm

private theorem section_derivative (ρ m h : ℝ) (n : ℕ) (p : Poly) (x : ℝ) :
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

private theorem section_integrable (ρ m h : ℝ) (n : ℕ) (p : Poly) (q : Polynomial ℝ) :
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

private theorem line_parts (ρ m h : ℝ) (n : ℕ) (p : Poly) (q : Polynomial ℝ) :
    (∫ x, sectionWeight ρ m h n (step ρ m n p) x * q.eval x) =
      -(∫ x, sectionWeight ρ m h (n+1) p x * q.derivative.eval x) := by
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := sectionWeight ρ m h (n+1) p) (v := fun x => q.eval x)
    (u' := sectionWeight ρ m h n (step ρ m n p)) (v' := fun x => q.derivative.eval x)
    (fun x _ => section_derivative _ _ _ _ _ x) (fun x _ => q.hasDerivAt x)
    (section_integrable _ _ _ _ _ _) (section_integrable _ _ _ _ _ _)
    (section_integrable _ _ _ _ _ _)
  rw [h,neg_neg]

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

theorem line_test_zero (ρ : ℝ) (d : ℕ) (m h : ℝ) (p : Poly) (q : Polynomial ℝ)
    (hq : q.natDegree ≤ d) :
    (∫ x : ℝ, test ρ d m p (x,m*x+h) * q.eval x) = 0 := by
  rw [test_eq,line_shift,Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le hq)]
  simp

def shear (m : ℝ) : Pt ≃ₜ Pt where
  toFun z := (z.1,m*z.1+z.2)
  invFun z := (z.1,z.2-m*z.1)
  left_inv z := Prod.ext rfl (add_sub_cancel_left _ _)
  right_inv z := Prod.ext rfl (add_sub_cancel _ _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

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

theorem pair_shear (ρ m : ℝ) (p q : Poly) :
    pair ρ p q = ∫ h, ∫ x, weighted ρ p (x,m*x+h) * (line m h q).eval x := by
  simp_rw [line_eval]
  exact integral_shear m ((continuous_weighted _ _).mul (continuous_value _))
    (compact_weighted _ _).mul_right

theorem pair_shift (ρ m : ℝ) (n : ℕ) (p q : Poly) :
    pair ρ (shift ρ m n p) q =
      (-1)^n * pair ρ (shell ρ ^ n * p) ((dSlope m)^[n] q) := by
  rw [pair_shear ρ m,pair_shear ρ m,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun h => ?_
  dsimp only
  rw [line_shift,line_iterate]

end FourLines.FiniteRank.Moment
end
end SourceMomentParts

section SourceMomentOrthogonal

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Moment

variable {σ : Type*}

open MeasureTheory

variable [Fintype σ] {ρ : ℝ} {M : σ → σ → ℝ}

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

variable {Label Site : Type*} {atRole : Site → Fin 4 → Label}
    {m : Label → ℝ} {v : Label → σ → ℝ} {d : ℕ}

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

end FourLines.FiniteRank.Moment
end
end SourceMomentOrthogonal

section SourceFirstGram

open Finset MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.First
open Moment Transverse
open Arrays (U)

variable {Label σ : Type*} {G : Subalgebra ℝ (Label → ℝ)}
    {Λ : (Label → ℝ) → ℝ} {v : Label → σ → ℝ}

structure Faithful (G : Subalgebra ℝ (Label → ℝ)) (Λ : (Label → ℝ) → ℝ) : Prop where
  add : ∀ f ∈ G, ∀ g ∈ G, Λ (f+g) = Λ f + Λ g
  smul : ∀ c : ℝ, ∀ f ∈ G, Λ (c • f) = c * Λ f
  pos : ∀ f ∈ G, f ≠ 0 → 0 < Λ (f*f)

theorem Faithful.zero (H : Faithful G Λ) : Λ 0 = 0 := by
  simpa using H.smul 0 0 G.zero_mem

theorem Faithful.sub (H : Faithful G Λ) {f g : Label → ℝ} (hf : f ∈ G) (hg : g ∈ G) :
    Λ (f-g) = Λ f - Λ g := by
  rw [sub_eq_add_neg,H.add _ hf _ (G.neg_mem hg)]
  have he := H.smul (-1) _ hg
  rw [neg_one_smul,neg_one_mul] at he
  rw [he,sub_eq_add_neg]

theorem Faithful.sum (H : Faithful G Λ) {ι : Type*} (s : Finset ι) (f : ι → Label → ℝ)
    (hf : ∀ j ∈ s, f j ∈ G) : Λ (∑ j ∈ s, f j) = ∑ j ∈ s, Λ (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [H.zero]
  | @insert j s hj ih =>
    have hu : ∀ k ∈ s, f k ∈ G := fun _ h => hf _ (mem_insert_of_mem h)
    rw [sum_insert hj,sum_insert hj,H.add _ (hf _ (mem_insert_self _ _)) _ (G.sum_mem hu),ih hu]

abbrev col (v : Label → σ → ℝ) (j : σ) (i : Label) : ℝ := v i j

variable [Fintype σ]

def dot (v : Label → σ → ℝ) (x : σ → ℝ) : Label → ℝ :=
  ∑ j, x j • col v j

theorem dot_apply (v : Label → σ → ℝ) (x : σ → ℝ) (i : Label) :
    dot v x i = ∑ j, v i j * x j := by
  simp only [dot,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,col,mul_comm]

theorem dot_mem (hv : ∀ j, col v j ∈ G) (x : σ → ℝ) : dot v x ∈ G :=
  G.sum_mem fun j _ => G.smul_mem (hv j) _

def gram (Λ : (Label → ℝ) → ℝ) (v : Label → σ → ℝ) (j k : σ) : ℝ :=
  Λ (col v j * col v k)

theorem Faithful.expand (H : Faithful G Λ) (hv : ∀ j, col v j ∈ G)
    {g : Label → ℝ} (hg : g ∈ G) (x : σ → ℝ) :
    Λ (g * dot v x) = ∑ j, Λ (g * col v j) * x j := by
  simp only [dot,mul_sum,mul_smul_comm]
  rw [H.sum _ _ (fun j _ => G.smul_mem (G.mul_mem hg (hv j)) _)]
  exact sum_congr rfl fun j _ => (H.smul _ _ (G.mul_mem hg (hv j))).trans (mul_comm _ _)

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

def action (M : σ → σ → ℝ) : (σ → ℝ) →ₗ[ℝ] (σ → ℝ) where
  toFun x j := ∑ k, M j k * x k
  map_add' x y := by funext j; simp [mul_add,sum_add_distrib]
  map_smul' c x := by
    funext j
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable {M : σ → σ → ℝ}

theorem action_bijective (hp : Positive M) : Function.Bijective (action M) := by
  suffices hi : Function.Injective (action M) from
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  by_contra hn
  have hh : 0 < ∑ j, action M x j * x j := hp _ hn
  simp [hx] at hh

def solve (hp : Positive M) : (σ → ℝ) ≃ₗ[ℝ] (σ → ℝ) :=
  (LinearEquiv.ofBijective (action M) (action_bijective hp)).symm

theorem solve_spec (hp : Positive M) (b : σ → ℝ) (j : σ) :
    ∑ k, M j k * solve hp b k = b j := by
  exact congrFun ((LinearEquiv.ofBijective (action M) (action_bijective hp)).apply_symm_apply b) j

theorem Faithful.project (H : Faithful G Λ) (hv : ∀ j, col v j ∈ G) (hp : Positive (gram Λ v))
    {g : Label → ℝ} (hg : g ∈ G) :
    ∃ a : σ → ℝ, ∀ j, Λ ((g - dot v a) * col v j) = 0 := by
  let b := fun j => Λ (g * col v j)
  refine ⟨solve hp b,fun j => ?_⟩
  rw [sub_mul,H.sub (G.mul_mem hg (hv j)) (G.mul_mem (dot_mem hv _) (hv j)),
    mul_comm (dot v _),H.expand hv (hv j),sub_eq_zero]
  exact (solve_spec hp b j).symm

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

end FourLines.FiniteRank.First
end
end SourceFirstGram

section SourceFirstProjection

open Finset MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.First
open Moment Transverse
open Arrays (U)

variable {Label σ : Type*} {G : Subalgebra ℝ (Label → ℝ)}
    {Λ : (Label → ℝ) → ℝ} {v : Label → σ → ℝ}

variable [Fintype σ] {w : ℕ → Finset Label} {m : Label → ℝ} {h : ℕ → Label → ℝ}
    {Q : ℕ → Label → Polynomial ℝ} {ρ : ℝ} {d : ℕ}

def L (w : ℕ → Finset Label) (m : Label → ℝ) (h : ℕ → Label → ℝ)
    (Q : ℕ → Label → Polynomial ℝ) (ρ : ℝ) (g : Label → ℝ) (p : Poly) (n : ℕ) : ℝ :=
  (∑ i ∈ w n, g i * alongQ (weighted ρ p) (m i) (h n i) (Q n i)) / (n:ℝ)

theorem weighted_integrable (ρ m h : ℝ) (p : Poly) (q : Polynomial ℝ) :
    Integrable (fun x : ℝ => weighted ρ p (x,m*x+h) * q.eval x) := by
  have hc : Continuous (fun x => (x,m*x+h)) := by fun_prop
  have ho : Sweep.Off (fun x => weighted ρ p (x,m*x+h)) (|ρ|+1) :=
    fun x hx => off_graph ((fits_disk ρ).off (fun _ hz => weighted_off p hz)) _ _
      (by rwa [← Real.norm_eq_abs])
  exact (((continuous_weighted _ _).comp hc).mul q.continuous).integrable_of_hasCompactSupport
    ho.compact.mul_right

def lineForm (ρ m h : ℝ) (q : Polynomial ℝ) : Poly →ₗ[ℝ] ℝ where
  toFun p := alongQ (weighted ρ p) m h q
  map_add' p u := by
    simp only [alongQ,weighted_add,Pi.add_apply,add_mul]
    exact integral_add (weighted_integrable _ _ _ _ _) (weighted_integrable _ _ _ _ _)
  map_smul' c p := by
    simp only [alongQ,weighted_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc]
    exact integral_const_mul _ _

theorem L_add (w : ℕ → Finset Label) (m : Label → ℝ) (h : ℕ → Label → ℝ)
    (Q : ℕ → Label → Polynomial ℝ) (ρ : ℝ) (g : Label → ℝ) (p u : Poly) (n : ℕ) :
    L w m h Q ρ g (p+u) n = L w m h Q ρ g p n + L w m h Q ρ g u n := by
  have he (a b : ℝ) (q : Polynomial ℝ) :
      alongQ (weighted ρ (p+u)) a b q =
        alongQ (weighted ρ p) a b q + alongQ (weighted ρ u) a b q :=
    map_add (lineForm ρ a b q) p u
  simp only [L,he,mul_add,sum_add_distrib,add_div]

theorem L_smul (w : ℕ → Finset Label) (m : Label → ℝ) (h : ℕ → Label → ℝ)
    (Q : ℕ → Label → Polynomial ℝ) (ρ : ℝ) (g : Label → ℝ) (c : ℝ) (p : Poly) (n : ℕ) :
    L w m h Q ρ g (c • p) n = c * L w m h Q ρ g p n := by
  have he (a b : ℝ) (q : Polynomial ℝ) :
      alongQ (weighted ρ (c • p)) a b q = c * alongQ (weighted ρ p) a b q :=
    map_smul (lineForm ρ a b q) c p
  simp only [L,he,mul_left_comm (g _) c,← mul_sum,mul_div_assoc]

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

end FourLines.FiniteRank.First
end
end SourceFirstProjection

section SourceFirstIdentity

open Finset MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.First
open Moment Transverse
open Arrays (U)

variable {Label σ : Type*} {G : Subalgebra ℝ (Label → ℝ)}
    {Λ : (Label → ℝ) → ℝ} {v : Label → σ → ℝ}

variable [Fintype σ] {w : ℕ → Finset Label} {m : Label → ℝ} {h : ℕ → Label → ℝ}
    {Q : ℕ → Label → Polynomial ℝ} {ρ : ℝ} {d : ℕ}

variable {F : σ → (Pt → ℝ) → ℝ}

theorem combined {ι : Type*} (T : Poly →ₗ[ℝ] ℝ) (s : Finset ι) (c : ι → ℝ)
    (q : ι → Poly) :
    T (∑ k ∈ s, c k • q k) = ∑ k ∈ s, c k * T (q k) := by
  simp only [map_sum,map_smul,smul_eq_mul]

theorem test_combination (ρ : ℝ) (d : ℕ) (p : Poly) :
    ∃ (N : ℕ) (q : ℕ → Poly), ∀ t,
      test ρ d t p = weighted ρ (∑ k ∈ range N, t^k • q k) := by
  obtain ⟨N,q,hq⟩ := test_as_sum ρ d p
  refine ⟨N,q,fun t => ?_⟩
  funext z
  rw [hq]
  simp only [weighted,value,map_sum,← MvPolynomial.C_mul',map_mul,MvPolynomial.eval_C,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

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

def response (v : Label → σ → ℝ) (m : Label → ℝ) (F : σ → (Pt → ℝ) → ℝ)
    (ρ : ℝ) (N : ℕ) (q : ℕ → Poly) : Label → ℝ :=
  ∑ k ∈ range N, m^k * dot v (fun j => F j (weighted ρ (q k)))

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

end FourLines.FiniteRank.First
end
end SourceFirstIdentity

section SourceFirstMoment

open Finset MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.First
open Moment Transverse
open Arrays (U)

variable {Label σ : Type*} {G : Subalgebra ℝ (Label → ℝ)}
    {Λ : (Label → ℝ) → ℝ} {v : Label → σ → ℝ}

variable [Fintype σ] {w : ℕ → Finset Label} {m : Label → ℝ} {h : ℕ → Label → ℝ}
    {Q : ℕ → Label → Polynomial ℝ} {ρ : ℝ} {d : ℕ}

variable {F : σ → (Pt → ℝ) → ℝ}

theorem projected (T : Poly →ₗ[ℝ] ℝ) (a : σ → ℝ) (P : σ → Poly) :
    T (proj a P) = ∑ j, a j * T (P j) := by
  simp only [proj,MvPolynomial.C_mul',map_sum,map_smul,smul_eq_mul]

theorem finite_orthogonal (n : ℕ) (P : σ → Poly)
    (ho : ∑ i ∈ w n, alongQ (weighted ρ (proj (v i) P)) (m i) (h n i) (Q n i) = 0) :
    ∑ j, L w m h Q ρ (col v j) (P j) n = 0 := by
  simp only [L,← sum_div]
  rw [sum_comm]
  apply div_eq_zero_iff.mpr
  left
  refine Eq.trans (sum_congr rfl fun i _ => ?_) ho
  exact (projected (lineForm ρ (m i) (h n i) (Q n i)) (v i) P).symm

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

theorem first_vanish {Site : Type*} {atRole : Site → Fin 4 → Label}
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

end FourLines.FiniteRank.First
end
end SourceFirstMoment

section SourceTransverseDensity

open Finset MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Transverse
open Moment
open Sweep (Off along integral_difference sum_error to_zero close_limit)

variable {C M a ρ ε : ℝ}

def valueHom : Poly →ₐ[ℝ] C(Pt, ℝ) where
  toFun p := ⟨value p,continuous_value p⟩
  map_zero' := ContinuousMap.ext value_zero
  map_add' p q := ContinuousMap.ext (value_add p q)
  map_one' := ContinuousMap.ext fun z => by change value 1 z = 1; simp [value]
  map_mul' p q := ContinuousMap.ext (value_mul p q)
  commutes' c := ContinuousMap.ext fun z => by
    change value (algebraMap ℝ Poly c) z = c
    rw [MvPolynomial.algebraMap_eq,value_C]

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

theorem poly_approx {f : Pt → ℝ} (hf : Continuous f) {K : Set Pt} (hK : IsCompact K)
    (he : 0 < ε) : ∃ p : Poly, ∀ z ∈ K, |f z - value p z| ≤ ε := by
  obtain ⟨g,hm,hg⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      value_separates ⟨f,hf⟩ hK he
  obtain ⟨p,rfl⟩ := valueHom.mem_range.mp hm
  refine ⟨p,fun z hz => ?_⟩
  rw [abs_sub_comm,← Real.norm_eq_abs]
  exact (hg _ hz).le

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

end FourLines.FiniteRank.Transverse
end
end SourceTransverseDensity

section SourceTransverseApprox

open Finset MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Transverse
open Moment
open Sweep (Off along integral_difference sum_error to_zero close_limit)

variable {C M a ρ ε : ℝ}

variable {ι Label : Type*} {F : Filter ι} {I : ι → Finset Label} {R : ι → ℕ}
    {m g : Label → ℝ} {h : ι → Label → ℝ} {Q : ι → Label → Polynomial ℝ}
    {Ω : Set Pt} {A : ℝ} {φ : Pt → ℝ}

def average (I : ι → Finset Label) (R : ι → ℕ) (g m : Label → ℝ)
    (h : ι → Label → ℝ) (Q : ι → Label → Polynomial ℝ) (i : ι) (f : Pt → ℝ) : ℝ :=
  (∑ l ∈ I i, g l * alongQ f (m l) (h i l) (Q i l)) / (R i:ℝ)

def Control (C : ℝ) (I : Finset Label) (R : ℕ) (g m : Label → ℝ)
    (Q : Label → Polynomial ℝ) : Prop :=
  0 < R ∧ (I.card:ℝ) ≤ C*R ∧
  ∀ l ∈ I, |m l| ≤ C ∧ |g l| ≤ C ∧ Bounded C (Q l)

def Controlled (F : Filter ι) (M : ℝ) (T : ι → (Pt → ℝ) → ℝ) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ i in F, ∀ f u : Pt → ℝ, Continuous f → Continuous u →
    Off f M → Off u M → ∀ e : ℝ, 0 ≤ e → (∀ z, |f z - u z| ≤ e) →
      |T i f - T i u| ≤ L * e

def Weak (F : Filter ι) (Ω : Set Pt) (A : ℝ) (T : ι → (Pt → ℝ) → ℝ) : Prop :=
  ∀ f : Pt → ℝ, Continuous f → (∀ z ∉ Ω, f z = 0) →
    Tendsto (fun i => T i f) F (𝓝 (A * ∫ z, f z))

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

end FourLines.FiniteRank.Transverse
end
end SourceTransverseApprox

section SourceFirstBounded

open Finset MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.First
open Moment Transverse
open Arrays (U)

variable {Label σ : Type*} {G : Subalgebra ℝ (Label → ℝ)}
    {Λ : (Label → ℝ) → ℝ} {v : Label → σ → ℝ}

variable {w : ℕ → Finset Label} {m : Label → ℝ} {h : ℕ → Label → ℝ}
    {Q : ℕ → Label → Polynomial ℝ} {ρ : ℝ} {d : ℕ}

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

end FourLines.FiniteRank.First
end
end SourceFirstBounded
