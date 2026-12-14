import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.FactorSimplexCount
import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BTResult

open Finset Filter Real MeasureTheory
open scoped Classical Topology
noncomputable section
namespace PrimeSimplex
variable {k m x d l r : ℕ} {p : Fin k → ℕ} {P : (Fin (k+1) → ℝ) → Prop}
variable {δ : ℝ} {A : Fin m → Fin (k+1) → ℝ} {c : Fin m → ℝ}

lemma cover (P : (Fin (k+1) → ℝ) → Prop) (hx : 2 ≤ x) :
    (∑ p ∈ active P x, volume.real (box x p)) ≤ 1 := by
  have hdis : Set.PairwiseDisjoint (active P x : Set (Fin k → ℕ)) (box x) := by
    intro p _ q _ hpq
    exact Set.disjoint_left.mpr fun _ hu hv => hpq (funext fun i =>
      unique_bin hx (Set.mem_univ_pi.mp hu i) (Set.mem_univ_pi.mp hv i))
  have hsub : (⋃ p ∈ active P x, box x p) ⊆ cube k :=
    Set.iUnion_subset fun _ => Set.iUnion_subset fun hp => in_cube hx hp
  rw [←measureReal_biUnion_finset hdis (fun _ _ => meas_box)
    (fun _ hp => ne_top_of_le_ne_top cube_finite (measure_mono (in_cube hx hp)))]
  apply (measureReal_mono hsub cube_finite).trans_eq
  simp [Measure.real_def,cube,volume_pi_pi,volume_Ioc]

lemma active_size (hd : 0 < δ) (hx : 4 ≤ x) (hp : p ∈ active (S δ A c) x) (i : Fin k) :
    (x:ℝ)^(δ/2) < p i := by
  obtain ⟨q,hq⟩ := (mem_filter.mp hp).2.2
  have h := (classified (P:=S δ A c) (p:=p) (q:=q) (x:=x)).mpr ⟨hp,hq⟩
  simpa only [put_cast] using size_coord hx hd h i.castSucc

lemma eligible (hd : 0 < δ) (hx : 4 ≤ x) (hy : y x ≤ (x:ℝ)^(δ/2))
    (hp : p ∈ active (S δ A c) x) : ∀ t ∈ small x, ¬t ∣ num p := by
  intro t ht h
  have hpr := (mem_filter.mp hp).2.1
  obtain ⟨h₁,h₂⟩ := mem_filter.mp ht
  have hm := (Nat.mem_primeFactorsList_iff_dvd (num_pos hpr).ne' h₂).mpr h
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp ((ofFn hpr).mem_iff.mpr hm)
  have hl : (t:ℝ) < y x := Nat.lt_ceil.mp (mem_range.mp h₁)
  rw [←hi] at hl
  exact (active_size hd hx hp i).not_ge (hl.le.trans hy)

lemma interval_data (hk : 1 ≤ k) (hd : 0 < δ) (hs : Sym (S δ A c))
    (hx : 4 ≤ x) (hx' : 2 ≤ (x:ℝ)^(δ/4)) (hp : p ∈ active (S δ A c) x) :
    ∃ l r : ℕ, endings (S δ A c) x p = (Ioc l r).filter Nat.Prime ∧
      (x:ℝ)^(δ/4) < l ∧ l ≤ r ∧ (x:ℝ)^(δ/2) < r ∧ num p*r ≤ x := by
  let P := S δ A c
  have h : num p ∈ labels P x := mem_image_of_mem _ hp
  obtain ⟨hl,hr,_,hl',_,_,_,hpr⟩ := windows hk hd hx h
  refine ⟨lo P x (num p),hi P x (num p),?_,?_,hr.le,?_,hpr⟩
  · rw [←span h]
    exact same_endings hs hp (pick_spec h).1 (pick_spec h).2.symm
  · have he : (x:ℝ)^(δ/2) = ((x:ℝ)^(δ/4))^2 := by
      rw [←Real.rpow_mul_natCast (by positivity : (0:ℝ)≤x)]
      congr 1
      push_cast
      ring
    rw [he] at hl'
    nlinarith only [hx',hl']
  exact (power_bounds hk hd hx h (bounds h).2.2.2).2.1

end PrimeSimplex
end

open Finset Filter Real MeasureTheory
open scoped Classical Topology
noncomputable section
namespace PrimeSimplex
variable {k m x l r : ℕ} {p : Fin k → ℕ} {P : (Fin (k+1) → ℝ) → Prop}
variable {δ : ℝ} {A : Fin m → Fin (k+1) → ℝ} {c : Fin m → ℝ}

lemma segment_estimate (η ε : ℝ) (hη : 0 < η) (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ d l r : ℕ, 0 < d → (∀ t ∈ small x, ¬t ∣ d) →
      (x:ℝ)^η < l → l ≤ r → d*r ≤ x →
      |(∑ q ∈ (Ioc l r).filter Nat.Prime, b x (d*q)) -
        (((Ioc l r).filter Nat.Prime).card:ℝ)| ≤ ε*(r:ℝ)/log r :=
  Boundary.transfer η hη ε he

lemma factor_cost (hd : 0 < δ) (hx : 4 ≤ x) (hH : H x/log x ≤ 2)
    (hp : p ∈ active (S δ A c) x) (hr : (x:ℝ)^(δ/2) < r)
    (hx' : num p*r ≤ x) :
    (r:ℝ) / log r ≤ majorant k δ * Z x * volume.real (box x p) := by
  have hpr := (mem_filter.mp hp).2.1
  have ht : 2 ≤ x := by omega
  have hd' : 0 < (num p:ℝ) := by exact_mod_cast num_pos hpr
  have hl := log_pos (by exact_mod_cast ht : (1:ℝ)<x)
  have hlog := log_lt_log (by positivity) hr
  rw [log_rpow (by positivity)] at hlog
  have hn : (r:ℝ) ≤ x/(num p:ℝ) := by
    rw [le_div_iff₀ hd',mul_comm]
    exact_mod_cast hx'
  have hj := (coord_jac hd hx hH hp).1
  rw [box_vol ht hpr]
  calc
    _ ≤ ((x:ℝ)/num p) / (δ/2 * log x) :=
      div_le_div₀ (by positivity) hn (by positivity) hlog.le
    _ = 2 / (δ/2) / (δ/4)^k * Z x * ((δ/4)^k / num p) := by
      rw [Z]
      field_simp
    _ ≤ _ := by
      unfold majorant
      have hz := Z_pos ht
      have hj' : 0 < jac x p := jac_pos ht hpr
      gcongr
      norm_num

lemma transfer_error (hk : 1 ≤ k) (hd : 0 < δ) (hs : Sym (S δ A c)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ p ∈ active (S δ A c) x,
      |(∑ q ∈ endings (S δ A c) x p, b x (num p*q)) - ((endings (S δ A c) x p).card:ℝ)| ≤
        ε * majorant k δ * Z x * volume.real (box x p) := by
  have hη : 0 < δ/4 := by positivity
  filter_upwards [eventually_ge_atTop 4, small_power (by positivity : 0<δ/2),
    ((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2,
    H_ratio.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)), segment_estimate _ _ hη he]
    with x hx hy hx' hH h
  intro p hp
  obtain ⟨l,r,hE,hl,hlr,hr,hr'⟩ := interval_data hk hd hs hx hx' hp
  rw [hE]
  apply (h _ _ _ (num_pos (mem_filter.mp hp).2.1) (eligible hd hx hy.2 hp) hl hlr hr').trans
  rw [mul_div_assoc,mul_assoc ε,mul_assoc ε]
  exact mul_le_mul_of_nonneg_left (factor_cost hd hx hH.le hp hr hr') he.le

end PrimeSimplex
end

open Finset Filter Real MeasureTheory
open scoped Classical Topology
noncomputable section
namespace PrimeSimplex
variable {k m x : ℕ} {δ : ℝ} {A : Fin m → Fin (k+1) → ℝ} {c : Fin m → ℝ}

theorem summed_transfer (hk : 1 ≤ k) (hd : 0 < δ) (hs : Sym (S δ A c)) (ε : ℝ) (he : 0 < ε) :
    let P := S δ A c
    ∀ᶠ x : ℕ in atTop, |score P x (b x) - score P x (fun _ => 1)| ≤ ε := by
  have hM : 0 < majorant k δ := by unfold majorant; positivity
  have hf : 1 ≤ ((k+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  intro P
  filter_upwards [eventually_ge_atTop 2,transfer_error hk hd hs (ε/majorant k δ)
    (by positivity)] with x hx ht
  have hz := Z_pos hx
  have hf' : 0 < ((k+1).factorial:ℝ) := zero_lt_one.trans_le hf
  rw [score,score,←sub_div,←sub_div,abs_div,abs_div,abs_of_pos hf',abs_of_pos hz,
    div_le_iff₀ hz,div_le_iff₀ hf',decompose P x (b x),decompose P x (fun _ => 1),←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ p ∈ active P x, ε / majorant k δ * majorant k δ * Z x *
    volume.real (box x p))
  · apply sum_le_sum
    intro p hp
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact ht p hp
  rw [←mul_sum,div_mul_cancel₀ _ hM.ne']
  exact mul_le_mul_of_nonneg_left ((cover P hx).trans hf) (by positivity)

theorem ordered_model_limit (hk : 1 ≤ k) (hd : 0 < δ) (hs : Sym (S δ A c)) :
    Tendsto (fun x => score (S δ A c) x (b x)) atTop (𝓝 (mass (S δ A c))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [summed_transfer hk hd hs (ε/2) (by positivity),
    Metric.tendsto_nhds.mp (ordered_limit (A:=A) (c:=c) hd) (ε/2) (by positivity)] with x h₁ h₂
  rw [Real.dist_eq] at h₂ ⊢
  apply lt_of_le_of_lt (abs_sub_le _ (score (S δ A c) x (fun _ => 1)) _)
  linarith

theorem model_limit (hk : 1 ≤ k) (hd : 0 < δ) (hs : Sym (S δ A c)) :
    Tendsto (fun x => (∑ n ∈ select (S δ A c) x, b x n)/Z x) atTop (𝓝 (mass (S δ A c))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [three_errors hd hs,err_tiny hd he,
    Metric.tendsto_nhds.mp (ordered_model_limit hk hd hs) (ε/2) (by positivity)] with x ht he' h₂
  rw [Real.dist_eq] at h₂ ⊢
  apply lt_of_le_of_lt (abs_sub_le _ (score (S δ A c) x (b x)) _)
  have h₁ := ht.2.1.trans he'
  rw [err,abs_sub_comm] at h₁
  linarith

theorem first_two (hk : 1 ≤ k) (hd : 0 < δ) (hs : Sym (S δ A c)) :
    let P := S δ A c
    let μ := mass P
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, 2 ≤ x₀ ∧ ∀ x ≥ x₀,
      |((select P x).card:ℝ)/Z x-μ| ≤ ε ∧ |(∑ n ∈ select P x,b x n)/Z x-μ| ≤ ε := by
  intro P μ ε hε
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp (count_limit hd hs) _ hε).and
    (Metric.tendsto_nhds.mp (model_limit hk hd hs) _ hε))
  refine ⟨max 2 M,le_max_left _ _,fun x hx => ?_⟩
  obtain ⟨h₁,h₂⟩ := hM x (by omega)
  rw [Real.dist_eq] at h₁ h₂
  exact ⟨h₁.le,h₂.le⟩

def PrimeBound : Prop :=
  ∀ (k m : ℕ) (δ : ℝ) (A : Fin m → Fin (k+1) → ℝ) (c : Fin m → ℝ),
    1 ≤ k → 0 < δ → Sym (S δ A c) →
    let P := S δ A c
    let μ := mass P
    0 < μ → ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, slice P x (a x) ≤ 4*μ + ε

theorem prime_iff : Statement ↔ PrimeBound := by
  rw [reflections_iff]
  constructor
  · intro h k m δ A c hk hd hs P μ hμ ε he
    exact (h k m δ A c hk hd hs hμ ε he).mono (fun _ hx => hx.2)
  intro h k m δ A c hk hd hs P μ hμ ε he
  filter_upwards [h k m δ A c hk hd hs hμ ε he, Metric.tendsto_nhds.mp
    (ordered_model_limit hk hd hs) _ he] with x hx ht
  refine ⟨?_,hx⟩
  simpa only [Real.dist_eq,exact_slice hs] using ht.le
end PrimeSimplex
end
