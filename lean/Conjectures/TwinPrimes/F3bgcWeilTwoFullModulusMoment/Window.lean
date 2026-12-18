import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Jets
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.LocalPolynomials
import Mathlib.Analysis.SpecificLimits.Normed

namespace FullMoment.Window
open Filter Topology FullMoment.Affine
open scoped Classical
noncomputable section
variable {I J : Type} {d : I → ℕ} {r R C : ℝ} {n m : ℕ} {f g : I → K}

def Cut (d : I → ℕ) (n : ℕ) (f : I → K) := ∀ i, n ≤ d i → f i = 0
def Small (R : ℝ) (f : I → K) := ∀ i, ‖f i‖ ≤ R

lemma Cut.mono (h : Cut d n f) (hn : n ≤ m) : Cut d m f := fun i hi => h i (hn.trans hi)
lemma Cut.sub (h : Cut d n f) (k : Cut d n g) : Cut d n (f-g) := by
  intro i hi
  rw [Pi.sub_apply,h i hi,k i hi,sub_self]

lemma Small.mono (h : Small R f) (hR : R ≤ r) : Small r f := fun i => (h i).trans hR
lemma Small.sub (h : Small R f) (k : Small R g) : Small R (f-g) := by
  intro i
  rw [Pi.sub_apply,sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i) (by rw [norm_neg]; exact k i))

def clip (d : I → ℕ) (n : ℕ) (f : I → K) : I → K :=
  fun i => if d i < n then f i else 0

lemma cut_clip (d : I → ℕ) (n : ℕ) (f : I → K) : Cut d n (clip d n f) :=
  fun _ hi => ite_eq_right (Nat.not_lt.mpr hi)

lemma small_clip (hR : 0 ≤ R) (hf : Small R f) (d : I → ℕ) (n : ℕ) :
    Small R (clip d n f) := by
  intro i
  rw [clip]
  split
  · exact hf i
  · rwa [norm_zero]

lemma clip_error (hr : 0 < r) (hr' : r < 1) (hc : 0 ≤ C)
    (h : ∀ i, ‖f i‖ ≤ C * r^(d i)) (n : ℕ) :
    Small (C * r^n) (f-clip d n f) := by
  intro i
  rw [Pi.sub_apply,clip]
  split
  · rw [sub_self,norm_zero];positivity
  · rename_i hi
    rw [sub_zero]
    exact (h i).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr.le hr'.le (le_of_not_gt hi)) hc)

lemma decay_sq (hr : 0 < r) (hr' : r < 1) (hc : 0 ≤ C) :
    ∃ σ B : ℝ, 0 < σ ∧ σ < 1 ∧ 0 ≤ B ∧ ∀ n : ℕ, C*((n:ℝ)+1)^2*r^n ≤ B*σ^n := by
  obtain ⟨σ,hσ,hσ'⟩ := exists_between hr'
  have h0 := hr.trans hσ
  let q := r/σ
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1 := (div_lt_one h0).mpr hσ
  have hh : Tendsto (fun n : ℕ => ((n:ℝ)+1)^2*q^(n+1)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_const_mul_const_pow_of_lt_one 2 hq.le hq').comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨b,hb⟩ := hh.bddAbove_range
  have hu (n : ℕ) : ((n:ℝ)+1)^2*q^(n+1) ≤ b := hb (Set.mem_range_self n)
  have hb' : 0 ≤ b := by have := hu 0; exact le_trans (by positivity) this
  refine ⟨σ,C*b/q,h0,hσ',by positivity,fun n => ?_⟩
  calc
    _ = C * (((n:ℝ)+1)^2*q^(n+1))/q * σ^n := by
      rw [pow_succ,show q = r/σ from rfl,div_pow]
      field_simp
      ring
    _ ≤ _ := by gcongr; exact hu n

lemma steps_limit (x : ℕ → I → K) (hr : 0 < r) (hr' : r < 1) (hc : 0 ≤ C)
    (h : ∀ n : ℕ, Small (C*r^n) (x (n+1) - x n)) :
    ∃ y : I → K, ∀ n : ℕ, Small (C*r^n) (y - x n) := by
  have hn (n m : ℕ) (hm : n ≤ m) : Small (C*r^n) (x m - x n) := by
    induction m, hm using Nat.le_induction with
    | base => intro i; rw [Pi.sub_apply,sub_self,norm_zero]; positivity
    | succ m hm ih =>
      have hs := (h m).mono (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr'.le hm) hc)
      intro i
      rw [Pi.sub_apply,← sub_add_sub_cancel _ (x m i)]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hs i) (ih i))
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_mul C
  rw [mul_zero] at ht
  have hx (i : I) : CauchySeq (fun n => x n i) := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨n,hn'⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    refine ⟨n, fun m hm => ?_⟩
    rw [dist_eq_norm]
    exact (hn n m hm i).trans_lt hn'
  choose y hy using fun i => cauchySeq_tendsto_of_complete (hx i)
  refine ⟨y, fun n i => ?_⟩
  exact le_of_tendsto ((hy i).sub_const (x n i)).norm (eventually_atTop.mpr ⟨n,fun m hm =>
    hn n m hm i⟩)

end
end FullMoment.Window

namespace FullMoment.Window
open Filter Topology FullMoment.Affine
open scoped Classical
noncomputable section
variable {I J : Type} {d : I → ℕ} {e : J → ℕ} {T : (I → K) →ₗ[K] (J → K)}
    {r R C : ℝ} {L : ℕ} {f g : I → K}

def Contractive (T : (I → K) →ₗ[K] (J → K)) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∀ f, Small R f → Small R (T f)

def Controlled (T : (I → K) →ₗ[K] (J → K)) (d : I → ℕ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (R : ℝ), 0 ≤ R → ∀ f, Cut d n f → Small R (T f) →
    Small (A*((n:ℝ)+1)^2*R) f

def Approximate (T : (I → K) →ₗ[K] (J → K)) (d : I → ℕ) (e : J → ℕ) : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∀ (n : ℕ) (R : ℝ), 0 ≤ R → ∀ y, Cut e n y → Small R y →
    ∃ x, Cut d (L*n) x ∧ Small (R*(1/3:ℝ)^n) (y - T x)

lemma kernel (hT : Contractive T) (hu : Controlled T d) (hf : OC d f)
    (h : T f = 0) : f = 0 := by
  obtain ⟨r,C,hr,hr',hc,hf⟩ := hf
  obtain ⟨A,hA,ha⟩ := hu
  obtain ⟨σ,B,hσ,hσ',hb,hb'⟩ := decay_sq hr hr' (show 0 ≤ A*C by positivity)
  have hx (n : ℕ) : Small (B*σ^n) (clip d n f) := by
    have ht := hT _ (by positivity) _ (clip_error hr hr' hc hf n)
    rw [map_sub,h,zero_sub] at ht
    have ht' : Small (C*r^n) (T (clip d n f)) := by
      intro i
      simpa only [Pi.neg_apply,norm_neg] using ht i
    refine (ha n _ (by positivity) _ (cut_clip d n f) ht').mono ?_
    convert hb' n using 1
    ring
  funext i
  apply norm_le_zero_iff.mp
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hσ.le hσ').const_mul B
  rw [mul_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop (d i)] with n hn
  simpa only [clip,ite_eq_left hn] using hx n i

lemma limit_oc (x : ℕ → I → K) (hl : 0 < L) (hx : ∀ n, Cut d (L*n) (x n))
    (hr : 0 < r) (hr' : r < 1) (hc : 0 ≤ C)
    (hf : ∀ n, Small (C*r^n) (f - x n)) : OC d f := by
  obtain ⟨σ,hσ,hσ',he⟩ := shrink_exp hr hr' hl
  refine ⟨σ,C/r,hσ,hσ',by positivity,fun i => ?_⟩
  let n := d i / L
  have hn : L*n ≤ d i := Nat.mul_div_le _ _
  have hb := hf n i
  rw [Pi.sub_apply,hx n i hn,sub_zero] at hb
  refine hb.trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hr,mul_assoc,mul_comm (r^n),← pow_succ',← he,← pow_mul]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hσ.le hσ'.le (Nat.lt_mul_div_succ _ hl).le) hc

lemma lift_sequence (hT : Contractive T) (hu : Controlled T d) (y : J → K)
    (x : ℕ → I → K) (hl : 0 < L) (hx : ∀ n, Cut d (L*n) (x n))
    (hr : 0 < r) (hr' : r < 1) (hc : 0 ≤ C)
    (hy : ∀ n, Small (C*r^n) (y - T (x n))) : ∃ f, OC d f ∧ T f = y := by
  obtain ⟨A,hA,ha⟩ := hu
  obtain ⟨σ,B,hσ,hσ',hb,hb'⟩ := decay_sq hr hr' (show 0 ≤ A*((L:ℝ)+1)^2*C by positivity)
  have hstep (n : ℕ) : Small (B * σ^n) (x (n+1) - x n) := by
    have ht := (hy n).sub ((hy (n+1)).mono (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr.le hr'.le (Nat.le_succ n)) hc))
    rw [sub_sub_sub_cancel_left,← map_sub] at ht
    refine (ha _ _ (by positivity) _ ((hx (n+1)).sub ((hx n).mono
      (Nat.mul_le_mul_left _ (Nat.le_succ _)))) ht).mono ?_
    refine le_trans ?_ (hb' n)
    push_cast
    calc
      _ ≤ A * (((L:ℝ)+1)*((n:ℝ)+1))^2 * (C*r^n) := by
        gcongr
        linarith [Nat.cast_nonneg (α:=ℝ) n]
      _ = _ := by ring
  obtain ⟨f,hf⟩ := steps_limit x hσ hσ' hb hstep
  refine ⟨f,limit_oc x hl hx hσ hσ' hb hf,?_⟩
  funext j
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hσ.le hσ').const_mul B).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_mul C)
  rw [mul_zero,mul_zero,add_zero] at ht
  apply ge_of_tendsto ht
  refine Eventually.of_forall fun n => ?_
  have h1 := hT _ (by positivity) _ (hf n) j
  rw [map_sub,Pi.sub_apply] at h1
  rw [← sub_add_sub_cancel _ (T (x n) j)]
  exact (norm_add_le _ _).trans (add_le_add h1 (by rw [norm_sub_rev]; exact hy n j))

lemma onto (hT : Contractive T) (hu : Controlled T d) (hv : Approximate T d e)
    (y : J → K) (hy : OC e y) : ∃ f, OC d f ∧ T f = y := by
  obtain ⟨r,C,hr,hr',hc,hy⟩ := hy
  obtain ⟨L,hl,hv⟩ := hv
  have ha : Small C y := fun i => (hy i).trans
    (mul_le_of_le_one_right hc (pow_le_one₀ hr.le hr'.le))
  choose x hx hxy using fun n => hv n C hc _ (cut_clip e n y) (small_clip hc ha e n)
  let ρ := max r (1/3:ℝ)
  have hρ : 0 < ρ := lt_of_lt_of_le hr (le_max_left _ _)
  have hρ' : ρ < 1 := max_lt hr' (by norm_num)
  apply lift_sequence hT hu y x hl hx hρ hρ' hc
  intro n j
  rw [Pi.sub_apply,← sub_add_sub_cancel _ (clip e n y j)]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  exact max_le ((clip_error hr hr' hc hy n j).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (le_max_left _ _) n) hc))
    ((hxy n j).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (le_max_right _ _) n) hc))

end
end FullMoment.Window

namespace FullMoment.Kummer
open Polynomial Finset Filter Dwork FullMoment.Germ FullMoment.Forms
open scoped Classical
noncomputable section

abbrev Resid := AlgebraicClosure (ZMod 3)

lemma Bound.eval_le {p : Polynomial K} {L : ℝ} {t : K} (hp : Bound p L) (ht : ‖t‖ ≤ 1) :
    ‖p.eval t‖ ≤ L := by
  rw [← taylor_coeff_zero]
  exact (hp.translate ht) 0

lemma teich_sep {x y : Resid} (h : x ≠ y) :
    ‖teichLift 3 x - teichLift 3 y‖ = 1 := by
  refine le_antisymm ?_ (not_lt.mp (fun hl => h ?_))
  · rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (norm_teichLift_le_one _) (by rw [norm_neg]; exact norm_teichLift_le_one _))
  apply padicResidueLift_injective 3
  rw [← padicRed_teichLift x, ← padicRed_teichLift y]
  exact (padicRed_eq_iff 3 _ _).mpr hl

lemma teich_bound (p : Polynomial K) :
    ∀ᶠ x : Resid in cofinite, Bound p ‖p.eval (teichLift 3 x)‖ := by
  induction p using (measure (fun f : Polynomial K => f.natDegree)).wf.induction with
  | h p ih =>
    by_cases h : ∀ x : Resid, Bound p ‖p.eval (teichLift 3 x)‖
    · exact Eventually.of_forall h
    obtain ⟨y,hy⟩ := not_forall.mp h
    let c := teichLift 3 y
    let f := p /ₘ (X-C c)
    have he : p = (X-C c)*f + C (p.eval c) := by
      rw [add_comm, ← modByMonic_X_sub_C_eq_C_eval]
      exact (modByMonic_add_div p _).symm
    have hpos : 0 < p.natDegree := by
      by_contra hn
      have hp := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (not_lt.mp hn))
      apply hy
      rw [hp,eval_C]
      exact Bound.const le_rfl
    have hf : f.natDegree < p.natDegree := by
      unfold f
      rw [natDegree_divByMonic _ (monic_X_sub_C c), natDegree_X_sub_C]
      omega
    filter_upwards [ih f hf, eventually_cofinite_ne y] with x hx hxy
    let t := teichLift 3 x
    have hf' : ‖f.eval t‖ ≤ max ‖p.eval t‖ ‖p.eval c‖ := by
      have ha : (t-c)*f.eval t = p.eval t - p.eval c := by
        apply eq_sub_of_add_eq
        simpa only [eval_add,eval_mul,eval_sub,eval_X,eval_C] using
          congrArg (eval t) he.symm
      rw [← one_mul ‖f.eval t‖, ← teich_sep hxy, ← norm_mul, ha,sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (le_of_eq (by rw [norm_neg]))
    have hp : Bound p (max ‖p.eval t‖ ‖p.eval c‖) := by
      apply (congrArg (fun r => Bound r (max ‖p.eval t‖ ‖p.eval c‖)) he).mpr
      exact (Bound.mul_left (Bound.var.sub (Bound.const (norm_teichLift_le_one y)))
        (hx.mono hf')).add (Bound.const (le_max_right _ _))
    rcases max_choice ‖p.eval t‖ ‖p.eval c‖ with hm | hm
    · rw [hm] at hp
      exact hp
    · rw [hm] at hp
      exact (hy hp).elim

lemma int_unit {z : ℤ} (h : (z : ZMod 3) ≠ 0) : ‖(z:K)‖ = 1 := by
  have he : ((z^2:ℤ):ZMod 3) = 1 := by
    rw [Int.cast_pow]
    exact (show ∀ x : ZMod 3, x ≠ 0 → x^2 = 1 by decide) _ h
  have ht := teichCoeff_norm 1 (z^2)
  rw [he, teichCoeff_one, Int.cast_pow] at ht
  have hh := unit_norm_one (ht.trans_lt (by norm_num))
  rw [norm_pow] at hh
  nlinarith [norm_nonneg (z:K)]

lemma diff_lc_norm {A B : Poly} (h : A ≠ B) :
    ‖(liftUni A - liftUni B).leadingCoeff‖ = 1 := by
  rw [liftUni,liftUni,← Polynomial.map_sub,
    leadingCoeff_map_of_injective (f := Int.castRingHom K) Int.cast_injective]
  exact int_unit (intRepresentative_diff_unit h)

lemma eval_lift_le (A : Poly) {t : K} (ht : ‖t‖ ≤ 1) : ‖(liftUni A).eval t‖ ≤ 1 :=
  Bound.eval_le (liftUni_norm A) ht

lemma eval_lift_diff {A B : Poly} (h : A ≠ B) :
    ∀ᶠ x : Resid in cofinite,
      ‖(liftUni A).eval (teichLift 3 x) - (liftUni B).eval (teichLift 3 x)‖ = 1 := by
  filter_upwards [teich_bound (liftUni A - liftUni B)] with x hx
  rw [← eval_sub]
  refine le_antisymm (Bound.eval_le
    (Bound.sub (liftUni_norm A) (liftUni_norm B)) (norm_teichLift_le_one _)) ?_
  have hh := hx (liftUni A - liftUni B).natDegree
  rwa [coeff_natDegree, diff_lc_norm h] at hh

variable {ι : Type} [Fintype ι] {b : ι → Poly} {p q v : Affine.BiPoly}
    {a n e : ℕ} {L : ℝ}

lemma eval_lift_separated (hb : Function.Injective b) :
    ∀ᶠ x : Resid in cofinite, ∀ i j, i ≠ j →
      ‖(liftUni (b i)).eval (teichLift 3 x) - (liftUni (b j)).eval (teichLift 3 x)‖ = 1 := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i = j
  · exact Eventually.of_forall fun _ h' => (h' h).elim
  exact (eval_lift_diff (hb.ne h)).mono (fun _ hh _ => hh)

def atT (t : K) (p : Affine.BiPoly) : Polynomial K := p.map (evalRingHom t)

lemma atT_coeff (t : K) (p : Affine.BiPoly) (i : ℕ) :
    (atT t p).coeff i = (p.coeff i).eval t := by
  rw [atT,coeff_map]
  rfl

lemma atT_roots (b : ι → Poly) (t : K) :
    atT t (biRoots (liftUni ∘ b)) = ∏ i, (X+C ((liftUni (b i)).eval t)) := by
  simp only [atT,biRoots,Polynomial.map_prod,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
  rfl

lemma atT_smul (t z : K) (p : Affine.BiPoly) : atT t (z • p) = z • atT t p := by
  rw [Algebra.smul_def]
  change atT t (C (C z) * p) = z • _
  rw [atT, Polynomial.map_mul, Polynomial.map_C, smul_eq_C_mul]
  change C (eval t (C z)) * _ = _
  rw [eval_C]
  rfl

lemma atT_eq {G : Affine.BiPoly} (he : p = Connection.kov G a q + G^a*v) (t : K) :
    atT t p = atT t G * derivative (atT t q) +
      (1/2-(a:K)) • (derivative (atT t G) * atT t q) + atT t G^a * atT t v := by
  have hh : (Connection.halfShift a • (derivative G * q)).map (evalRingHom t) =
      Connection.halfShift a • (derivative G * q).map (evalRingHom t) :=
    atT_smul t _ _
  rw [he,Connection.kov]
  simp only [atT,Polynomial.map_add,hh,Polynomial.map_mul,Polynomial.map_pow, derivative_map]
  rfl

lemma cofinite_to_coeff (h : ∀ᶠ x : Resid in cofinite, Bound (atT (teichLift 3 x) p) L) :
    ∀ i j, ‖(p.coeff i).coeff j‖ ≤ L := by
  intro i j
  obtain ⟨x,hx,hxi⟩ := (h.and (teich_bound (p.coeff i))).exists
  have hc := hx i
  rw [atT_coeff] at hc
  exact (hxi j).trans hc

theorem t_coefficient_bound_nat (hb : Function.Injective b)
    (hcard : Fintype.card ι = e) (he : 0 < e)
    (hq : q.natDegree ≤ n) (hv : v.natDegree+1 < e)
    (heq : p = Connection.kov (biRoots (liftUni ∘ b)) a q + (biRoots (liftUni ∘ b))^a * v)
    (hp : ∀ i j, ‖(p.coeff i).coeff j‖ ≤ L) :
    (∀ i j, ‖(q.coeff i).coeff j‖ ≤ (2*(n:ℝ)+e+1)*((2*(a:ℝ)+1)*L)) ∧
    (∀ i j, ‖(v.coeff i).coeff j‖ ≤ (2*(n:ℝ)+e+1)*((2*(a:ℝ)+1)*L)) := by
  let R := (2*(n:ℝ)+e+1)*((2*(a:ℝ)+1)*L)
  have h : ∀ᶠ x : Resid in cofinite, Bound (atT (teichLift 3 x) q) R ∧
      Bound (atT (teichLift 3 x) v) R := by
    filter_upwards [eval_lift_separated hb] with x hx
    have ht := norm_teichLift_le_one (p := 3) x
    let t := teichLift 3 x
    have htp : Bound (atT t p) L := by
      intro i
      rw [atT_coeff]
      exact Bound.eval_le (hp i) ht
    have htq : (atT t q).natDegree ≤ n := natDegree_map_le.trans hq
    have htv : (atT t v).natDegree+1 < e :=
      lt_of_le_of_lt (Nat.add_le_add_right natDegree_map_le 1) hv
    exact coefficient_bound_nat (fun i => eval_lift_le (b i) ht) hx
      hcard he (atT_roots b t) htq htv (atT_eq heq t) htp
  exact ⟨cofinite_to_coeff (h.mono fun _ => And.left), cofinite_to_coeff (h.mono fun _ => And.right)⟩


end
end FullMoment.Kummer
