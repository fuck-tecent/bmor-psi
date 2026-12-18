import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination

/-!
Choose successive radii at which the largest Taylor term changes.
Their unboundedness is important later. Normalizing by a largest term
bounds the coefficients by one. The angular bound transfers to the
normalized sequences by finite Fourier averages.
-/

/-!
The maximum term problem. The use of successive tied radii follows W. Howe,
G. Huffman, J. Kohlmeyer and L. Kruer, The sharp constant in the Erdős
maximum-term problem, Section 5 (Hexagon 2611.00583).
-/
noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

def cf (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f 0 * (Nat.factorial n : ℂ)⁻¹

def weight (a : ℕ → ℂ) (r : ℝ) (n : ℕ) : ℝ := ‖a n‖ * r ^ n

def top (a : ℕ → ℂ) (r : ℝ) : ℝ := ⨆ n, weight a r n

def modulus (f : ℂ → ℂ) (r : ℝ) : ℝ := ⨆ z : {z : ℂ // ‖z‖ = r}, ‖f z‖

def ratio (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  (⨆ n : ℕ, ‖cf f n * (r : ℂ) ^ n‖) / modulus f r

structure Profile where
  a : ℕ → ℂ
  f : ℂ → ℂ
  represents : ∀ z : ℂ, HasSum (fun n => a n * z ^ n) (f z)
  unbounded : ∀ k : ℕ, ∃ n > k, a n ≠ 0
  threshold : ℝ
  tpos : 0 < threshold
  cap : ∀ r ≥ threshold, ∀ z : ℂ, ‖z‖ = r →
    ‖f z‖ ≤ (10000 / 5851) * top a r

theorem taylor {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    HasSum (fun n => cf f n * z ^ n) (f z) := by
  convert! Complex.hasSum_taylorSeries_of_entire hf 0 z using 1
  ext1 n
  simp only [cf, sub_zero, smul_eq_mul]
  ring

theorem large {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ∀ p : Polynomial ℂ, f ≠ fun z : ℂ => Polynomial.eval z p) (k : ℕ) :
    ∃ n > k, cf f n ≠ 0 := by
  by_contra! h
  apply hn (∑ i ∈ range (k + 1), Polynomial.C (cf f i) * Polynomial.X ^ i)
  funext z
  rw [← (taylor hf z).tsum_eq, Polynomial.eval_finsetSum,
    tsum_eq_sum (s := range (k+1)) (fun i hi => by
      rw [mem_range] at hi
      rw [h i (by omega), zero_mul])]
  simp

theorem norm_term (a : ℕ → ℂ) {z : ℂ} {r : ℝ} (hz : ‖z‖ = r) (i : ℕ) :
    ‖a i * z ^ i‖ = weight a r i := by
  rw [norm_mul, norm_pow, hz, weight]

theorem wt_sum {a : ℕ → ℂ} {f : ℂ → ℂ}
    (h : ∀ z : ℂ, HasSum (fun n => a n * z ^ n) (f z))
    {r : ℝ} (hr : 0 < r) : Summable (weight a r) := by
  have hz : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  exact ((h r).summable.norm).congr fun n => norm_term a hz n

theorem circle_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r : ℝ} {z : ℂ} (hz : ‖z‖ = r) : ‖f z‖ ≤ modulus f r := by
  have hb : BddAbove (Set.range (fun w : {w : ℂ // ‖w‖ = r} => ‖f w‖)) := by
    apply BddAbove.mono _ ((isCompact_sphere (0 : ℂ) r).bddAbove_image
      hf.continuous.norm.continuousOn)
    rintro _ ⟨⟨w, hw⟩, rfl⟩
    exact ⟨w, by simpa [Metric.mem_sphere] using hw, rfl⟩
  exact le_ciSup hb (⟨z,hz⟩ : {w : ℂ // ‖w‖ = r})

theorem profile_of_ratio {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ∀ p : Polynomial ℂ, f ≠ fun z : ℂ => Polynomial.eval z p)
    (hr : (0.5851 : ℝ) < liminf (ratio f) atTop) : Nonempty Profile := by
  have he : ∀ᶠ r : ℝ in atTop, 0 ≤ ratio f r := by
    filter_upwards [eventually_gt_atTop 0] with r hr
    apply div_nonneg
    · have hb := ((taylor hf (r : ℂ)).summable.norm.tendsto_atTop_zero).bddAbove_range
      exact le_trans (norm_nonneg _) (le_ciSup hb 0)
    · have hz : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact le_trans (norm_nonneg _) (circle_le hf hz)
  have hev := eventually_lt_of_lt_liminf hr (show atTop.IsBoundedUnder (· ≥ ·) (ratio f)
    from ⟨0, he⟩)
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hev.and (eventually_gt_atTop 0))
  refine ⟨⟨cf f, f, taylor hf, large hf hn, R, (hR R le_rfl).2, ?_⟩⟩
  intro r hr z hz
  obtain ⟨hl,hp⟩ := hR r hr
  have hnr : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hp.le]
  have hu := circle_le hf hz
  have hpos := (norm_nonneg _).trans hu
  have hne : 0 < modulus f r := by
    refine hpos.lt_of_ne ?_
    intro h
    simp only [ratio, ← h, div_zero] at hl
    norm_num at hl
  have htop : ratio f r = top (cf f) r / modulus f r := by
    simp only [ratio, top, norm_term (cf f) hnr]
  rw [htop, lt_div_iff₀ hne] at hl
  linarith

theorem bound_of_no_profile (h : ¬ Nonempty Profile) :
    ¬ (0.5851 : ℝ) < ⨆ f : {f : ℂ → ℂ // Differentiable ℂ f ∧
      ∀ p : Polynomial ℂ, f ≠ fun z : ℂ => Polynomial.eval z p},
        liminf (ratio f) atTop := by
  let T := {f : ℂ → ℂ // Differentiable ℂ f ∧
      ∀ p : Polynomial ℂ, f ≠ fun z : ℂ => Polynomial.eval z p}
  apply not_lt.mpr
  cases isEmpty_or_nonempty T with
  | inl he =>
    change (⨆ f : T, liminf (ratio f) atTop) ≤ (0.5851 : ℝ)
    simp only [iSup, Set.range_eq_empty, Real.sSup_empty]
    norm_num
  | inr he =>
    change (⨆ f : T, liminf (ratio f) atTop) ≤ (0.5851 : ℝ)
    apply ciSup_le
    intro f
    exact not_lt.mp (fun ht => h (profile_of_ratio f.property.1 f.property.2 ht))

end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

def Wins (a : ℕ → ℂ) (r : ℝ) (n : ℕ) : Prop :=
  ∀ i, weight a r i ≤ weight a r n

theorem Wins.eq_top {a : ℕ → ℂ} {r : ℝ} {n : ℕ} (h : Wins a r n) :
    top a r = weight a r n := by
  exact le_antisymm (ciSup_le h) (le_ciSup ⟨weight a r n, by
    rintro _ ⟨i, rfl⟩
    exact h i⟩ n)

theorem wt_mono (a : ℕ → ℂ) (i : ℕ) {r s : ℝ} (hr : 0 < r) (h : r ≤ s) :
    weight a r i ≤ weight a s i :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h _) (norm_nonneg _)

theorem wt_cross (a : ℕ → ℂ) {i n : ℕ} {r s : ℝ} (hr : 0 < r)
    (hrs : r ≤ s) (hi : i ≤ n) (h : weight a r i ≤ weight a r n) :
    weight a s i ≤ weight a s n := by
  have hd : 1 ≤ s / r := (le_div_iff₀ hr).2 (by simpa)
  have ht := mul_le_mul h (pow_le_pow_right₀ hd hi)
    (by positivity : 0 ≤ (s / r) ^ i) (show 0 ≤ weight a r n from by unfold weight; positivity)
  simp only [weight, mul_assoc, ← mul_pow, mul_div_cancel₀ _ hr.ne'] at ht
  exact ht

namespace Profile

variable (P : Profile)

theorem wt_tends {r : ℝ} (hr : 0 < r) : Tendsto (weight P.a r) atTop (𝓝 0) :=
  (wt_sum P.represents hr).tendsto_atTop_zero

theorem positive {r : ℝ} (hr : 0 < r) {n : ℕ} (h : Wins P.a r n) :
    0 < weight P.a r n := by
  obtain ⟨j, _, hj⟩ := P.unbounded 0
  exact lt_of_lt_of_le (mul_pos (norm_pos_iff.mpr hj) (pow_pos hr j)) (h j)

theorem last {r : ℝ} (hr : 0 < r) :
    ∃ n, Wins P.a r n ∧ ∀ i > n, weight P.a r i < weight P.a r n := by
  obtain ⟨j, _, hj⟩ := P.unbounded 0
  have hp : 0 < weight P.a r j := mul_pos (norm_pos_iff.mpr hj) (pow_pos hr j)
  obtain ⟨K,hK⟩ := eventually_atTop.1 ((P.wt_tends hr).eventually (gt_mem_nhds hp))
  let J := range (K+j+1)
  have hjJ : j ∈ J := mem_range.2 (by omega)
  obtain ⟨m, hm, hmax⟩ := J.exists_max_image (weight P.a r) ⟨j,hjJ⟩
  let T := J.filter (fun i => weight P.a r m ≤ weight P.a r i)
  have hT : T.Nonempty := ⟨m, mem_filter.2 ⟨hm,le_rfl⟩⟩
  let n := T.max' hT
  have hn : n ∈ T := T.max'_mem hT
  have hmn := (mem_filter.1 hn).2
  have hw : Wins P.a r n := by
    intro i
    by_cases hi : i ∈ J
    · exact (hmax i hi).trans hmn
    · have hk : K ≤ i := by
        simp only [J,mem_range] at hi
        omega
      exact le_trans (le_of_lt (hK i hk)) ((hmax j hjJ).trans hmn)
  refine ⟨n,hw,?_⟩
  intro i hni
  by_contra! he
  have hi : i ∈ J := by
    apply mem_range.2
    by_contra! he'
    have ht : weight P.a r i < weight P.a r j := hK i (by omega)
    exact ht.not_ge ((hw j).trans he)
  exact hni.not_ge (T.le_max' _ (mem_filter.2 ⟨hi,hmn.trans he⟩))

theorem overtake {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∃ s > r, ∃ j > n, weight P.a s n < weight P.a s j := by
  obtain ⟨j, hnj, hj⟩ := P.unbounded n
  let b := ‖P.a n‖ / ‖P.a j‖
  have hb : 0 ≤ b := by unfold b; positivity
  let s := r + b + 1
  have hs : 1 < s := by dsimp [s]; linarith
  have hs' : r < s := by dsimp [s]; linarith
  have hjs : 0 < ‖P.a j‖ := norm_pos_iff.mpr hj
  have hm : ‖P.a n‖ < ‖P.a j‖ * s := by
    rw [mul_comm, ← div_lt_iff₀ hjs]
    change b < s
    unfold s
    linarith
  refine ⟨s,hs',j,hnj,?_⟩
  calc
    weight P.a s n < ‖P.a j‖ * s * s ^ n :=
      mul_lt_mul_of_pos_right hm (pow_pos (hr.trans hs') _)
    _ = ‖P.a j‖ * s ^ (n+1) := by ring
    _ ≤ weight P.a s j := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs.le hnj) hjs.le

theorem transition {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : Wins P.a r n)
    (hl : ∀ i > n, weight P.a r i < weight P.a r n) :
    ∃ t > r, ∃ m > n, Wins P.a t n ∧ Wins P.a t m := by
  obtain ⟨s,hrs,j,hnj,hj⟩ := P.overtake hr n
  obtain ⟨K,hK⟩ := eventually_atTop.1
    ((P.wt_tends (hr.trans hrs)).eventually (gt_mem_nhds (P.positive hr hn)))
  let J := Ioc n (K+j)
  have hm : j ∈ J := mem_Ioc.2 ⟨hnj,by omega⟩
  have hJ : J.Nonempty := ⟨j,hm⟩
  let u (i : ℕ) (t : ℝ) := weight P.a t i
  let g := J.sup' hJ u
  have hu (i : ℕ) : Continuous (u i) := by unfold u weight; fun_prop
  have hg : Continuous g := Continuous.finset_sup' hJ fun i _ => hu i
  have hval (t : ℝ) : g t = J.sup' hJ (fun i => weight P.a t i) := by
    exact Finset.sup'_apply hJ u t
  have ha : g r < weight P.a r n := by
    rw [hval]
    exact (sup'_lt_iff hJ).2 fun i hi => hl i (mem_Ioc.1 hi).1
  have hb : weight P.a s n < g s := by
    rw [hval]
    exact hj.trans_le (le_sup' _ hm)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hrs.le (hg.sub (hu n)).continuousOn
    (show (0 : ℝ) ∈ Set.Icc (g r - weight P.a r n) (g s - weight P.a s n)
      from ⟨sub_nonpos.2 ha.le, sub_nonneg.2 hb.le⟩)
  change g t - weight P.a t n = 0 at he
  have heq := sub_eq_zero.1 he
  have htt : r < t := ht.1.lt_of_ne fun h => ha.ne (h.symm ▸ heq)
  rw [hval] at heq
  obtain ⟨m, hm', he'⟩ := exists_mem_eq_sup' hJ (weight P.a t)
  have htwin : Wins P.a t n := by
    intro i
    by_cases hi : i ≤ n
    · exact wt_cross _ hr ht.1 hi (hn i)
    by_cases hupper : i ≤ K + j
    · exact (le_sup' _ (mem_Ioc.2 ⟨lt_of_not_ge hi,hupper⟩ : i ∈ J)).trans heq.le
    · have hkt : weight P.a s i < weight P.a r n := hK i (by omega)
      exact (wt_mono _ _ (hr.trans htt) ht.2).trans
        (hkt.le.trans (wt_mono _ _ hr ht.1))
  refine ⟨t, htt, m, (mem_Ioc.1 hm').1, htwin, ?_⟩
  intro i
  exact (htwin i).trans (heq.symm.trans he').le

end Profile
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

open Polynomial

def cut (a : ℕ → ℂ) (r : ℝ) (N : ℕ) : Polynomial ℂ :=
  ∑ i ∈ range N, C (a i * (r:ℂ) ^ i) * X ^ i

theorem cut_coeff (a : ℕ → ℂ) (r : ℝ) {N i : ℕ} (hi : i < N) :
    (cut a r N).coeff i = a i * (r:ℂ) ^ i := by
  rw [cut, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, sum_ite_eq, mem_range, hi, ↓reduceIte]

theorem cut_norm (a : ℕ → ℂ) {r : ℝ} (hr : 0 < r) {N i : ℕ} (hi : i < N) :
    ‖(cut a r N).coeff i‖ = weight a r i := by
  rw [cut_coeff a r hi]
  exact norm_term _ (by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]) _

theorem cut_eval (a : ℕ → ℂ) (r : ℝ) (N : ℕ) (z : ℂ) :
    eval z (cut a r N) = ∑ i ∈ range N, a i * ((r:ℂ) * z) ^ i := by
  simp [cut, eval_finsetSum, mul_pow, mul_assoc]

def Bounded (p : Polynomial ℂ) (c : ℝ) : Prop := ∀ z : ℂ, ‖z‖ = 1 → ‖eval z p‖ ≤ c

def c₀ : ℝ := 170911 / 100000

theorem poly_bessel {p : Polynomial ℂ} {c : ℝ} (hp : Bounded p c) (I : Finset ℕ) :
    ∑ i ∈ I, ‖p.coeff i‖ ^ 2 ≤ c ^ 2 := by
  calc
    _ = ∑ i ∈ I ∩ p.support, ‖p.coeff i‖ ^ 2 := by
      symm
      refine sum_subset (inter_subset_left) ?_
      intro i hi hn
      simp [mem_inter,hi,mem_support_iff] at hn
      simp [hn]
    _ ≤ ∑ i ∈ p.support, ‖p.coeff i‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => sq_nonneg _)
    _ ≤ c ^ 2 := by
      rw [sum_sq_norm_coeff_eq_circleAverage]
      refine Real.circleAverage_mono_on_of_le_circle
        (ContinuousOn.circleIntegrable' (p.continuous.norm.pow 2).continuousOn) ?_
      intro x hx
      exact pow_le_pow_left₀ (norm_nonneg _) (hp x (by simpa [Metric.mem_sphere] using hx)) 2

namespace Profile
variable (P : Profile)

theorem cut_difference {r : ℝ} (hr : 0 < r) (N : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖P.f ((r : ℂ) * z) - eval z (cut P.a r N)‖ ≤ ∑' i, weight P.a r (i + N) := by
  let w := (r:ℂ) * z
  have hw : ‖w‖ = r := by simp [w, hz, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have ht := P.represents w
  have hs := ht.summable.sum_add_tsum_nat_add N
  rw [ht.tsum_eq] at hs
  rw [cut_eval, sub_eq_iff_eq_add'.2 hs.symm]
  have h : Summable (fun i => ‖P.a (i+N) * w ^ (i+N)‖) :=
    ht.summable.norm.comp_injective (i := fun i => i + N) (by exact add_left_injective N)
  exact le_trans (norm_tsum_le_tsum_norm h)
    (le_of_eq (tsum_congr fun i => norm_term _ hw _))

theorem eventually_bounded {r : ℝ} (hr : P.threshold ≤ r) {n : ℕ}
    (hn : Wins P.a r n) :
    ∀ᶠ N in atTop, Bounded (cut P.a r N) (c₀ * weight P.a r n) := by
  have hpos := P.tpos.trans_le hr
  have he : 0 < (c₀ - 10000/5851) * weight P.a r n :=
    mul_pos (by norm_num [c₀]) (P.positive hpos hn)
  filter_upwards [(tendsto_sum_nat_add (weight P.a r)).eventually (gt_mem_nhds he)] with N hN
  change ∑' i, weight P.a r (i+N) < _ at hN
  intro z hz
  have h := P.cap r hr ((r:ℂ)*z) (by simp [hz,Complex.norm_real,
    Real.norm_of_nonneg hpos.le])
  rw [hn.eq_top] at h
  have h1 := (P.cut_difference hpos N hz).trans hN.le
  rw [norm_sub_rev] at h1
  exact (norm_le_norm_sub_add _ (P.f ((r:ℂ)*z))).trans (by linarith)

theorem no_three {r : ℝ} (hr : P.threshold ≤ r) {i j k : ℕ} (hij : i < j) (hjk : j < k)
    (hi : Wins P.a r i) (hj : Wins P.a r j) (hk : Wins P.a r k) : False := by
  have hpos := P.tpos.trans_le hr
  have hp := P.positive hpos hi
  obtain ⟨N,hN,hgt⟩ := ((P.eventually_bounded hr hi).and (eventually_gt_atTop k)).exists
  have h := poly_bessel hN {i, j, k}
  have h1 : i ∉ ({j,k} : Finset ℕ) := by simp [hij.ne, (hij.trans hjk).ne]
  have h2 : j ∉ ({k} : Finset ℕ) := by simp [hjk.ne]
  rw [sum_insert h1, sum_insert h2, sum_singleton, cut_norm _ hpos (hij.trans (hjk.trans hgt)),
    cut_norm _ hpos (hjk.trans hgt), cut_norm _ hpos hgt, ← hj.eq_top, ← hk.eq_top, hi.eq_top,
    mul_pow] at h
  exact h.not_gt (by nlinarith [mul_pos (show 0 < 3 - c₀ ^ 2 by norm_num [c₀]) (pow_pos hp 2)])

end Profile
end MaxTerm513
end

noncomputable section
namespace MaxTerm513.Profile
open Filter Finset
open scoped Topology

structure Contact (P : Profile) where
  time : ℝ
  index : ℕ
  late : P.threshold ≤ time
  wins : Wins P.a time index
  finalMax : ∀ i > index, weight P.a time i < weight P.a time index

variable (P : Profile)

theorem present : Nonempty (Contact P) := by
  obtain ⟨i, hw, hf⟩ := P.last P.tpos
  exact ⟨⟨_,i,le_rfl,hw,hf⟩⟩

theorem Contact.later (s : Contact P) : ∃ u : Contact P,
    s.time < u.time ∧ s.index < u.index ∧ Wins P.a u.time s.index := by
  obtain ⟨t,ht,j,hj,hs,hnew⟩ :=
    P.transition (P.tpos.trans_le s.late) s.wins s.finalMax
  have hl : P.threshold ≤ t := s.late.trans ht.le
  have hlast : ∀ i > j, weight P.a t i < weight P.a t j := by
    intro i hi
    by_contra! he
    exact P.no_three hl hj hi hs hnew (fun a => (hnew a).trans he)
  exact ⟨⟨t,j,hl,hnew,hlast⟩,ht,hj,hs⟩

def seq : ℕ → Contact P
  | 0 => Classical.choice P.present
  | n + 1 => Classical.choose (Contact.later P (seq n))

def idx (n : ℕ) := (P.seq n).index

def rad (n : ℕ) := (P.seq (n+1)).time

def gap (n : ℕ) := P.idx (n+1) - P.idx n

theorem steps (n : ℕ) :
    (P.seq n).time < P.rad n ∧ P.idx n < P.idx (n+1) ∧ Wins P.a (P.rad n) (P.idx n) := by
  unfold rad idx
  simp only [seq]
  exact Classical.choose_spec (Contact.later P (P.seq n))

theorem idx_mono : StrictMono P.idx :=
  strictMono_nat_of_lt_succ fun i => (P.steps i).2.1

theorem rad_mono : StrictMono P.rad :=
  strictMono_nat_of_lt_succ fun i => (P.steps (i+1)).1

theorem rad_late (n : ℕ) : P.threshold ≤ P.rad n := (P.seq (n+1)).late

theorem rad_pos (n : ℕ) : 0 < P.rad n := P.tpos.trans_le (P.rad_late n)

theorem left (n : ℕ) : Wins P.a (P.rad n) (P.idx n) := (P.steps n).2.2

theorem right (n : ℕ) : Wins P.a (P.rad n) (P.idx (n+1)) := (P.seq (n+1)).wins

theorem gap_pos (n : ℕ) : 0 < P.gap n := Nat.sub_pos_of_lt (P.steps n).2.1

theorem idx_succ (n : ℕ) : P.idx (n+1) = P.idx n + P.gap n :=
  (Nat.add_sub_of_le (P.steps n).2.1.le).symm

theorem rad_unbounded : Tendsto P.rad atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro b
  let s := max b P.threshold
  have hs : 0 < s := lt_of_lt_of_le P.tpos (le_max_right _ _)
  obtain ⟨m,hm,hf⟩ := P.last hs
  filter_upwards [eventually_gt_atTop m] with i hi
  by_contra! he
  have hrs : P.rad i ≤ s := he.le.trans (le_max_left _ _)
  have hmi := hi.trans_le (P.idx_mono.id_le i)
  have h := wt_cross P.a (P.rad_pos i) hrs hmi.le (P.left i m)
  exact (hf _ hmi).not_ge h

theorem knot_ne_zero (n : ℕ) : P.a (P.idx n) ≠ 0 := by
  have hp := P.positive (P.rad_pos n) (P.left n)
  intro h
  simp [weight,h] at hp

theorem knot_eq (n : ℕ) :
    weight P.a (P.rad n) (P.idx (n+1)) = weight P.a (P.rad n) (P.idx n) :=
  (P.right n).eq_top.symm.trans (P.left n).eq_top

end MaxTerm513.Profile
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

open Polynomial

def Contract (v : ℤ → ℂ) (c : ℝ) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → ℤ) (g : κ → ℤ),
  Function.Injective f → Function.Injective g → ∀ u : ι → ℂ,
  ∑ k, ‖∑ i, u i * v (g k - f i)‖ ^ 2 ≤ c ^ 2 * ∑ i, ‖u i‖ ^ 2

def extend (a : ℕ → ℂ) (i : ℤ) := if 0 ≤ i then a i.toNat else 0

theorem coeff_energy (p : Polynomial ℂ) (s : Finset ℕ) :
    ∑ k ∈ s, ‖p.coeff k‖ ^ 2 ≤ ∑ k ∈ p.support, ‖p.coeff k‖ ^ 2 := by
  calc
    _ = ∑ k ∈ s ∩ p.support, ‖p.coeff k‖ ^ 2 := by
      symm
      refine sum_subset inter_subset_left ?_
      intro i hi hn
      simp [mem_inter, hi, mem_support_iff] at hn
      simp [hn]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => sq_nonneg _)

theorem bounded_mul {p : Polynomial ℂ} {c : ℝ} (hp : Bounded p c) (q : Polynomial ℂ) :
    ∑ k ∈ (q * p).support, ‖(q * p).coeff k‖ ^ 2 ≤
      c ^ 2 * ∑ k ∈ q.support, ‖q.coeff k‖ ^ 2 := by
  rw [sum_sq_norm_coeff_eq_circleAverage, sum_sq_norm_coeff_eq_circleAverage]

  rw [← smul_eq_mul (c ^ 2), ← Real.circleAverage_fun_smul]
  apply Real.circleAverage_mono
  · exact ContinuousOn.circleIntegrable' ((q * p).continuous.norm.pow 2).continuousOn
  · exact ContinuousOn.circleIntegrable'
      ((continuous_const (y := c^2)).smul (q.continuous.norm.pow 2)).continuousOn
  intro z hz
  simp only [smul_eq_mul, eval_mul, norm_mul, mul_pow]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hp z (by simpa [Metric.mem_sphere] using hz)) 2)
    (sq_nonneg _)

theorem bounded_matrix {p : Polynomial ℂ} {c : ℝ} (hp : Bounded p c)
    {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → ℕ) (g : κ → ℕ)
    (hf : Function.Injective f) (hg : Function.Injective g) (u : ι → ℂ) :
    ∑ k, ‖∑ i, u i * extend p.coeff ((g k:ℤ) - f i)‖ ^ 2 ≤ c ^ 2 * ∑ i, ‖u i‖ ^ 2 := by
  classical
  let q : Polynomial ℂ := ∑ i, C (u i) * X ^ f i
  have hq : ∀ i, q.coeff (f i) = u i := by
    intro i
    dsimp [q]
    rw [finsetSum_coeff]
    simp [hf.eq_iff]
  have hs : q.support ⊆ univ.image f := by
    intro k hk
    contrapose hk
    simp only [mem_image,mem_univ,true_and,not_exists] at hk
    simp [mem_support_iff,q, fun i => Ne.symm (hk i)]
  have ho (k : κ) : (q * p).coeff (g k) =
      ∑ i, u i * extend p.coeff ((g k:ℤ) - f i) := by
    dsimp [q]
    rw [sum_mul,finsetSum_coeff]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc, mul_comm (_ ^ _), coeff_C_mul, coeff_mul_X_pow']
    congr 1
    simp [extend]
  have he := (coeff_energy (q*p) (univ.image g)).trans (bounded_mul hp q)
  have he' := sum_le_sum_of_subset_of_nonneg (f := fun k => ‖q.coeff k‖ ^ 2)
    hs (fun _ _ _ => sq_nonneg _)
  rw [sum_image hg.injOn] at he
  rw [sum_image hf.injOn] at he'
  simp_rw [ho] at he
  simp_rw [hq] at he'
  exact he.trans (mul_le_mul_of_nonneg_left he' (sq_nonneg _))

theorem bounded_contract {p : Polynomial ℂ} {c : ℝ} (hp : Bounded p c) :
    Contract (extend p.coeff) c := by
  intro ι κ _ _ f g hf hg u
  have h : ∀ᶠ x : ℤ in atTop, (∀ i, 0 ≤ f i + x) ∧ ∀ k, 0 ≤ g k + x := by
    refine Eventually.and (Filter.eventually_all.mpr fun i => ?_)
      (Filter.eventually_all.mpr fun k => ?_)
    · filter_upwards [eventually_ge_atTop (-f i)] with x hx using by omega
    · filter_upwards [eventually_ge_atTop (-g k)] with x hx using by omega
  obtain ⟨x,h1,h2⟩ := h.exists
  have hu := bounded_matrix hp (fun i => (f i + x).toNat) (fun k => (g k + x).toNat)
    (fun i j e => hf (by have := h1 i; have := h1 j; simp at e; omega))
    (fun i j e => hg (by have := h2 i; have := h2 j; simp at e; omega)) u
  simpa only [Int.toNat_of_nonneg (h1 _), Int.toNat_of_nonneg (h2 _), add_sub_add_right_eq_sub] using hu

theorem Contract.div_const {v : ℤ → ℂ} {c : ℝ} {b : ℂ} (h : Contract v (c * ‖b‖))
    (hb : b ≠ 0) : Contract (fun i => v i / b) c := by
  intro ι κ _ _ f g hf hg u
  simp_rw [← mul_div_assoc, ← Finset.sum_div, norm_div, div_pow, ← Finset.sum_div]
  rw [div_le_iff₀ (by positivity)]
  exact (h f g hf hg u).trans_eq (by ring)

theorem Contract.translate {v : ℤ → ℂ} {c : ℝ} (h : Contract v c) (a : ℤ) :
    Contract (fun i => v (a + i)) c := by
  intro ι κ _ _ f g hf hg u
  simpa only [add_sub_assoc] using
    h f (fun k => a + g k) hf ((add_right_injective a).comp hg) u

theorem Contract.flip {v : ℤ → ℂ} {c : ℝ} (h : Contract v c) :
    Contract (fun i => v (-i)) c := by
  intro ι κ _ _ f g hf hg u
  simpa only [neg_sub_neg, neg_sub] using
    h (fun i => -f i) (fun k => -g k) (neg_injective.comp hf) (neg_injective.comp hg) u

def term (a : ℕ → ℂ) (r : ℝ) (n : ℤ) := extend a n * (r:ℂ) ^ n

theorem term_nat (a : ℕ → ℂ) (r : ℝ) (n : ℕ) :
    term a r n = a n * (r:ℂ)^n := by simp [term,extend]

theorem norm_term_nat (a : ℕ → ℂ) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ‖term a r n‖ = weight a r n := by
  rw [term_nat]
  exact norm_term _ (by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]) _

theorem Profile.term_contract (P : Profile) {n : ℕ} {r : ℝ} (hr : P.threshold ≤ r)
    (hw : Wins P.a r n) : Contract (term P.a r) (c₀ * weight P.a r n) := by
  intro ι κ _ _ f g hf hg u
  have h : ∀ᶠ N : ℕ in atTop,
      ∀ k i, extend (cut P.a r N).coeff (g k - f i) = term P.a r (g k - f i) := by
    refine Filter.eventually_all.mpr fun k => Filter.eventually_all.mpr fun i => ?_
    filter_upwards [eventually_gt_atTop (g k - f i).toNat] with N hN
    by_cases hn : 0 ≤ g k - f i
    · rw [show g k - f i = ((g k-f i).toNat:ℤ) from (Int.toNat_of_nonneg hn).symm, term_nat]
      simp only [extend, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, cut_coeff _ _ hN]
    · simp only [term,extend,hn,↓reduceIte,zero_mul]
  obtain ⟨N,hN,hc⟩ := (h.and (P.eventually_bounded hr hw)).exists
  simpa only [hN] using bounded_contract hc f g hf hg u

end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

open scoped ComplexConjugate

def root (L : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / L)

def point (L k : ℕ) := root L ^ k

def avg (L : ℕ) (f : ℕ → ℂ) := (∑ i ∈ range L, f i) / (L : ℂ)

theorem avg_congr {L : ℕ} {f g : ℕ → ℂ} (e : ∀ k, f k = g k) : avg L f = avg L g :=
  congrArg (avg L) (funext e)

theorem avg_sum {ι : Type} {L : ℕ} (s : Finset ι) (f : ℕ → ι → ℂ) :
    avg L (fun k => ∑ i ∈ s, f k i) = ∑ i ∈ s, avg L (fun k => f k i) := by
  simp only [avg, ← Finset.sum_div]
  rw [sum_comm]

theorem avg_mul {L : ℕ} (a : ℂ) (f : ℕ → ℂ) :
    avg L (fun k => a * f k) = a * avg L f := by rw [avg,avg,← mul_sum,mul_div_assoc]

theorem avg_add {L : ℕ} (f g : ℕ → ℂ) :
    avg L (fun k => f k + g k) = avg L f + avg L g := by
  rw [avg, avg, avg, sum_add_distrib, add_div]

theorem root_prim {L : ℕ} (hL : 0 < L) : IsPrimitiveRoot (root L) L :=
  Complex.isPrimitiveRoot_exp L hL.ne'

theorem unit_ne {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 :=
  norm_pos_iff.mp (by rw [hz]; norm_num)

theorem unit_conj {z : ℂ} (hz : ‖z‖ = 1) : conj z = z⁻¹ := by
  have h : z * conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,hz]; norm_num
  exact eq_inv_of_mul_eq_one_right h

theorem norm_point {L : ℕ} (hL : 0 < L) (k : ℕ) : ‖point L k‖ = 1 := by
  rw [point,norm_pow,(root_prim hL).norm'_eq_one hL.ne',one_pow]

theorem avg_char {L : ℕ} {w : ℂ} (hw : IsPrimitiveRoot w L) (hL : 0 < L)
    {n : ℤ} (hn : n.natAbs < L) :
    avg L (fun k => (w ^ k) ^ n) = if n = 0 then 1 else 0 := by
  have hl : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  by_cases e : n = 0
  · simp [e,avg,hl]
  rw [ite_eq_right e]
  have hu : w ^ n ≠ 1 := fun he =>
    e (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((hw.zpow_eq_one_iff_dvd _).mp he)
      (by simpa using hn))
  have hp (k : ℕ) : (w ^ k) ^ n = (w ^ n) ^ k := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  simp only [avg,hp,geom_sum_eq hu,← hp L,hw.pow_eq_one,one_zpow,sub_self,zero_div]

def spectral (v : ℤ → ℂ) (c : ℝ) : Prop :=
  ∀ s : Finset ℤ, ∀ᶠ L : ℕ in atTop, ∀ w : ℂ, IsPrimitiveRoot w L →
    ∃ h : ℕ → ℂ, (∀ k, ‖h k‖ ≤ c) ∧
      ∀ n ∈ s, avg L (fun k => h k * (w ^ k) ^ (-n)) = v n

theorem spectral.flip {v : ℤ → ℂ} {c : ℝ} (hv : spectral v c) :
    spectral (fun n => v (-n)) c := by
  intro s
  filter_upwards [hv (s.image Neg.neg)] with L hL
  intro w hw
  obtain ⟨h,hb,he⟩ := hL _ hw.inv
  refine ⟨h,hb,fun n hn => ?_⟩
  simpa using he (-n) (mem_image_of_mem Neg.neg hn)

theorem spectral.translate {v : ℤ → ℂ} {c : ℝ} (hv : spectral v c) (a : ℤ) :
    spectral (fun i => v (a+i)) c := by
  intro s
  filter_upwards [hv (s.image (a + ·)),eventually_gt_atTop 0] with L hL h
  intro w hw
  obtain ⟨f,hb,he⟩ := hL w hw
  refine ⟨fun k => f k * (w ^ k) ^ (-a),?_,fun n hn => ?_⟩
  · intro k
    rw [norm_mul,norm_zpow,norm_pow,hw.norm'_eq_one h.ne',one_pow,one_zpow,mul_one]
    exact hb k
  rw [← he (a+n) (mem_image_of_mem (a + ·) hn)]
  apply avg_congr
  intro k
  have hnz := unit_ne (hw.norm'_eq_one h.ne')
  rw [mul_assoc,← zpow_add₀ (pow_ne_zero k hnz), neg_add]

theorem spectral.div {v : ℤ → ℂ} {c : ℝ} {b : ℂ} (hv : spectral v (c * ‖b‖))
    (hb : b ≠ 0) : spectral (fun n => v n / b) c := by
  intro s
  filter_upwards [hv s] with L hL
  intro w hw
  obtain ⟨f,hf,he⟩ := hL w hw
  refine ⟨fun k => f k / b,?_,fun n hn => ?_⟩
  · intro k
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hb)]
    exact hf k
  rw [← he n hn]
  simp only [avg,div_mul_eq_mul_div,← Finset.sum_div]
  ring

theorem Profile.term_spectral (P : Profile) {n : ℕ} {r : ℝ} (hr : P.threshold ≤ r)
    (hw : Wins P.a r n) : spectral (term P.a r) (c₀ * weight P.a r n) := by
  intro s
  have hs : ∀ᶠ N : ℕ in atTop, ∀ j ∈ s, j.natAbs < N :=
    (Finset.eventually_all s).mpr fun j _ => eventually_gt_atTop _
  obtain ⟨N,hb,hn⟩ := ((P.eventually_bounded hr hw).and hs).exists
  filter_upwards [eventually_gt_atTop (N + N)] with L hl
  intro w h
  have hu := h.norm'_eq_one (by omega)
  have hw0 := unit_ne hu
  refine ⟨fun k => Polynomial.eval (w ^ k) (cut P.a r N),
    fun k => hb _ (by rw [norm_pow, hu, one_pow]), fun i hi => ?_⟩
  have e (k : ℕ) :
      Polynomial.eval (w ^ k) (cut P.a r N) * (w ^ k) ^ (-i) =
      ∑ j ∈ range N, P.a j * (r:ℂ) ^ j * (w ^ k) ^ ((j:ℤ) - i) := by
    rw [cut_eval,sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [sub_eq_add_neg,zpow_add₀ (pow_ne_zero k hw0),zpow_natCast,mul_pow]
    ring
  simp_rw [e]
  rw [avg_sum]
  have hni := hn i hi
  calc
    _ = ∑ j ∈ range N, if (j:ℤ) = i then P.a j * (r:ℂ) ^ j else 0 := by
      refine sum_congr rfl fun j hj => ?_
      have hjn := mem_range.mp hj
      rw [avg_mul,avg_char h (by omega) (by omega)]
      simp [sub_eq_zero,mul_ite]
    _ = _ := by
      by_cases ho : 0 ≤ i
      · have hsub : i.toNat ∈ range N := mem_range.mpr (by omega)
        rw [sum_eq_single_of_mem i.toNat hsub (by
          intro j _ hne
          rw [ite_eq_right (by omega)]), ite_eq_left (by omega)]
        exact (by rw [← term_nat, Int.toNat_of_nonneg ho])
      · rw [sum_eq_zero (fun j _ => ite_eq_right (by omega))]
        simp only [term, extend, ite_eq_right ho,zero_mul]

end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

open scoped ComplexConjugate

structure Law where
  size : ℕ
  w : ℕ → ℝ
  pos : ∀ i, 0 ≤ w i
  total : ∑ i ∈ range size, w i = 1

namespace Law
variable (P : Law)

def ev (f : ℕ → ℝ) := ∑ k ∈ range P.size, P.w k * f k
def av (f : ℕ → ℂ) := ∑ k ∈ range P.size, (P.w k : ℂ) * f k

theorem ev_const (c : ℝ) : P.ev (fun _ => c) = c := by
  simp only [ev, ← sum_mul,P.total,one_mul]

theorem av_const (c : ℂ) : P.av (fun _ => c) = c := by
  simp only [av, ← sum_mul, ← Complex.ofReal_sum,P.total,Complex.ofReal_one,one_mul]

theorem ev_add (f g : ℕ → ℝ) :
    P.ev (fun k => f k + g k) = P.ev f + P.ev g := by
  simp only [ev,mul_add,sum_add_distrib]

theorem av_add (f g : ℕ → ℂ) :
    P.av (fun k => f k + g k) = P.av f + P.av g := by
  simp only [av,mul_add,sum_add_distrib]

theorem ev_sub (f g : ℕ → ℝ) :
    P.ev (fun k => f k - g k) = P.ev f - P.ev g := by
  simp only [ev,mul_sub,sum_sub_distrib]

theorem av_sub (f g : ℕ → ℂ) :
    P.av (fun k => f k - g k) = P.av f - P.av g := by
  simp only [av,mul_sub,sum_sub_distrib]

theorem ev_mul (c : ℝ) (f : ℕ → ℝ) : P.ev (fun k => c * f k) = c * P.ev f := by
  simp only [ev,mul_sum,mul_left_comm c]

theorem av_mul (c : ℂ) (f : ℕ → ℂ) : P.av (fun k => c * f k) = c * P.av f := by
  simp only [av,mul_sum,mul_left_comm c]

theorem ev_sum {ι : Type} (s : Finset ι) (f : ℕ → ι → ℝ) :
    P.ev (fun k => ∑ i ∈ s, f k i) = ∑ i ∈ s, P.ev (fun k => f k i) := by
  simp only [ev, mul_sum]
  rw [sum_comm]

theorem av_sum {ι : Type} (s : Finset ι) (f : ℕ → ι → ℂ) :
    P.av (fun k => ∑ i ∈ s, f k i) = ∑ i ∈ s, P.av (fun k => f k i) := by
  simp only [av, mul_sum]
  rw [sum_comm]

theorem av_re (f : ℕ → ℂ) : (P.av f).re = P.ev (fun k => (f k).re) := by
  simp [av,ev,Complex.re_sum]

theorem av_conj (f : ℕ → ℂ) : P.av (fun k => conj (f k)) = conj (P.av f) := by
  simp [av]

theorem mono {f g : ℕ → ℝ} (h : ∀ k, f k ≤ g k) : P.ev f ≤ P.ev g :=
  sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (P.pos k)

theorem ev_congr {f g : ℕ → ℝ} (h : ∀ k, f k = g k) : P.ev f = P.ev g :=
  congrArg P.ev (funext h)

theorem av_congr {f g : ℕ → ℂ} (h : ∀ k, f k = g k) : P.av f = P.av g :=
  congrArg P.av (funext h)

theorem ev_sq (f : ℕ → ℝ) : (P.ev f)^2 ≤ P.ev (fun k => f k ^ 2) := by
  have h := P.mono (f := fun k => 2 * P.ev f * f k - (P.ev f)^2)
    (g := fun k => f k ^ 2) (fun k => by nlinarith [sq_nonneg (f k - P.ev f)])
  rw [ev_sub,ev_mul,ev_const] at h
  linarith

theorem norm_av (f : ℕ → ℂ) : ‖P.av f‖ ≤ P.ev (fun k => ‖f k‖) := by
  exact (norm_sum_le _ _).trans (sum_le_sum fun k _ => by
    rw [norm_mul, Complex.norm_real,Real.norm_of_nonneg (P.pos k)])

theorem dot_bound {f : ℕ → ℂ} {c : ℝ} (hf : ∀ k, ‖f k‖ ≤ c) (g : ℕ → ℂ) :
    (P.av (fun k => f k * conj (g k))).re ≤ c * P.ev (fun k => ‖g k‖) := by
  rw [av_re,← ev_mul]
  apply P.mono
  intro k
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_mul_of_nonneg_right (hf k) (norm_nonneg _)

end Law
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

open scoped ComplexConjugate

structure Window where
  base : Finset ℤ
  u : ℤ → ℝ
  pos : 0 < ∑ i ∈ base, u i ^ 2
  span : Finset ℤ
  diff : ∀ i ∈ base, ∀ j ∈ base, i - j ∈ span

namespace Window
variable (W : Window)

def energy := ∑ i ∈ W.base, W.u i ^ 2

def corr (n : ℤ) : ℝ :=
  (∑ j ∈ W.base, if n+j ∈ W.base then W.u (n+j) * W.u j else 0) / W.energy

theorem energy_pos : 0 < W.energy := W.pos

theorem corr_zero : W.corr 0 = 1 := by
  unfold corr
  have he : (∑ j ∈ W.base, if (0:ℤ)+j ∈ W.base then W.u (0+j) * W.u j else 0) =
      W.energy := sum_congr rfl fun j hj => by simp [hj,sq]
  rw [he, div_self W.energy_pos.ne']

theorem zero_span : 0 ∈ W.span := by
  have : W.base.Nonempty := by
    by_contra! h
    have hp := W.pos
    simp [h] at hp
  obtain ⟨i,hi⟩ := this
  simpa using W.diff i hi i hi

theorem corr_sum (f : ℤ → ℂ) :
    ∑ n ∈ W.span, (W.corr n : ℂ) * f n =
      (∑ i ∈ W.base, ∑ j ∈ W.base, (W.u i:ℂ) * W.u j * f (i-j)) / W.energy := by
  have realigned (j : ℤ) (hj : j ∈ W.base) :
      ∑ n ∈ W.span, ((if n+j ∈ W.base then W.u (n+j) * W.u j else 0 : ℝ) : ℂ) * f n =
        ∑ i ∈ W.base, (W.u i:ℂ) * W.u j * f (i-j) := by
    symm
    rw [← sum_filter_of_ne (s := W.span) (p := fun n => n+j ∈ W.base)
      (f := fun n => ((if n+j ∈ W.base then W.u (n+j) * W.u j else 0 : ℝ) : ℂ) * f n)
      (by intro n hn hne; by_contra h; simp [h] at hne)]
    refine sum_bij' (fun i _ => i-j) (fun n _ => n+j)
      (fun i hi => mem_filter.mpr ⟨W.diff i hi j hj, by simpa using hi⟩)
      (fun n hn => (mem_filter.mp hn).2) (fun i _ => sub_add_cancel _ _)
      (fun n _ => add_sub_cancel_right _ _) ?_
    intro i hi
    simp [hi]
  simp only [corr,Complex.ofReal_div,Complex.ofReal_sum,div_mul_eq_mul_div,
    sum_mul,← Finset.sum_div]
  rw [sum_comm,sum_comm (s := W.base) (t := W.base)]
  exact congrArg (· / (W.energy:ℂ)) (sum_congr rfl realigned)

def filterSum (z : ℂ) := ∑ i ∈ W.base, (W.u i:ℂ) * z ^ i

theorem positiveKernel {z : ℂ} (hz : ‖z‖ = 1) :
    ∑ n ∈ W.span, (W.corr n : ℂ) * z ^ n =
      ((‖W.filterSum z‖ ^ 2 / W.energy : ℝ) : ℂ) := by
  rw [W.corr_sum,Complex.ofReal_div,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
    filterSum,map_sum,sum_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul,Complex.conj_ofReal,map_zpow₀,unit_conj hz,inv_zpow,
    zpow_sub₀ (unit_ne hz)]
  ring

end Window
end MaxTerm513
end
