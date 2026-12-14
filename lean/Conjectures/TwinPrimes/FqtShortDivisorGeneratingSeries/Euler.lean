import Conjectures.TwinPrimes.FqtShortDivisorGeneratingSeries.Coefficients

noncomputable section
open Finset Polynomial Filter UniqueFactorizationMonoid
open scoped Classical Topology

namespace FqtShort

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def cut (s : Finset F[X]) (b : F[X] → ℝ) (p : F[X]) : ℝ := if p ∈ s then b p else 0

def total (s : Finset F[X]) (b : F[X] → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  ∑ f ∈ upto F n, weight (cut s b) f * x ^ f.natDegree

def euler (b : F[X] → ℝ) (x : ℝ) (p : F[X]) : ℝ :=
  1 + x ^ p.natDegree * b p / (1 - x ^ p.natDegree)

theorem cut_full {s : Finset F[X]} (b : F[X] → ℝ) {f : F[X]} (hf : pr f ⊆ s) :
    weight (cut s b) f = weight b f :=
  prod_congr rfl fun p hp => if_pos (hf hp)

theorem cut_zero {s : Finset F[X]} (b : F[X] → ℝ) {f p : F[X]} (hp : p ∈ pr f)
    (hn : p ∉ s) : weight (cut s b) f = 0 :=
  prod_eq_zero hp (if_neg hn)

theorem cut_same {s : Finset F[X]} (b : F[X] → ℝ) {f p : F[X]} (hp : p ∉ pr f) :
    weight (cut (insert p s) b) f = weight (cut s b) f := by
  refine prod_congr rfl fun r hr => ?_
  have hne : r ≠ p := by rintro rfl; exact hp hr
  simp [cut, hne]

theorem total_empty (b : F[X] → ℝ) (x : ℝ) (n : ℕ) : total ∅ b x n = 1 := by
  unfold total
  rw [sum_eq_single_of_mem 1 (mem_upto.mpr ⟨monic_one, by simp⟩)]
  · simp [weight, pr]
  · intro f hf hne
    have hm := (mem_upto.mp hf).1
    obtain ⟨p, hp, hi, hd⟩ := exists_monic_irreducible_factor f (fun hu => hne (hm.eq_one_of_isUnit hu))
    rw [cut_zero b ((mem_pr hm.ne_zero).mpr ⟨⟨hp, hi⟩, hd⟩) (notMem_empty _), zero_mul]

theorem pr_mul {p g : F[X]} (hp : p.Monic ∧ Irreducible p) (hg : g.Monic) :
    pr (p * g) = insert p (pr g) := by
  ext r
  simp [pr, normalizedFactors_mul hp.1.ne_zero hg.ne_zero, normalizedFactors_irreducible hp.2,
    hp.1.normalize_eq_self]

theorem cut_mul {s : Finset F[X]} (b : F[X] → ℝ) {p g : F[X]} (hp : p.Monic ∧ Irreducible p)
    (hps : p ∉ s) (hg : g.Monic) :
    weight (cut (insert p s) b) (p * g) - weight (cut s b) (p * g) =
      weight (cut (insert p s) b) g - weight (cut s b) g + b p * weight (cut s b) g := by
  have hd : p ∈ pr (p * g) := by rw [pr_mul hp hg]; exact mem_insert_self _ _
  rw [cut_zero b hd hps, sub_zero]
  by_cases hpg : p ∈ pr g
  · rw [cut_zero b hpg hps, sub_zero, mul_zero, add_zero]
    simp only [weight, pr_mul hp hg, insert_eq_of_mem hpg]
  · rw [cut_same b hpg, sub_self, zero_add, ← cut_same (s := s) b hpg]
    rw [weight, pr_mul hp hg, prod_insert hpg, weight, cut, if_pos (mem_insert_self _ _)]

theorem mul_mem_upto {p g : F[X]} (hp : p.Monic) (n : ℕ) :
    p * g ∈ upto F (n + p.natDegree) ↔ g ∈ upto F n := by
  rw [mem_upto, mem_upto]
  constructor
  · rintro ⟨hm, hd⟩
    have hg := Monic.of_mul_monic_left hp hm
    rw [natDegree_mul hp.ne_zero hg.ne_zero] at hd
    exact ⟨hg, by omega⟩
  · rintro ⟨hg, hd⟩
    exact ⟨hp.mul hg, by rw [natDegree_mul hp.ne_zero hg.ne_zero]; omega⟩

theorem total_step {s : Finset F[X]} (b : F[X] → ℝ) {p : F[X]} (hp : p.Monic ∧ Irreducible p)
    (hps : p ∉ s) (x : ℝ) (n : ℕ) :
    total (insert p s) b x (n + p.natDegree) - total s b x (n + p.natDegree) =
      x ^ p.natDegree * (total (insert p s) b x n - total s b x n + b p * total s b x n) := by
  let diff := fun f : F[X] => (weight (cut (insert p s) b) f - weight (cut s b) f) * x ^ f.natDegree
  have hdiff (k : ℕ) : total (insert p s) b x k - total s b x k = ∑ f ∈ upto F k, diff f := by
    simp only [total, diff, sub_mul, sum_sub_distrib]
  rw [hdiff, hdiff, total, mul_sum, ← sum_add_distrib, mul_sum]
  let all := upto F (n + p.natDegree)
  have hr : ∑ f ∈ all, diff f = ∑ f ∈ all.filter (fun f => p ∣ f), diff f := by
    symm
    refine sum_subset (filter_subset _ _) fun f hf hn => ?_
    have hnot : p ∉ pr f := fun hm => hn (mem_filter.mpr ⟨hf,
      ((mem_pr (mem_upto.mp hf).1.ne_zero).mp hm).2⟩)
    simp only [diff, cut_same b hnot, sub_self, zero_mul]
  rw [hr]
  symm
  refine sum_bij (fun g _ => p * g) ?_ ?_ ?_ ?_
  · exact fun g hg => mem_filter.mpr ⟨(mul_mem_upto hp.1 n).mpr hg, dvd_mul_right _ _⟩
  · exact fun _ _ _ _ he => mul_left_cancel₀ hp.1.ne_zero he
  · intro f hf
    obtain ⟨hf, g, rfl⟩ := mem_filter.mp hf
    exact ⟨g, (mul_mem_upto hp.1 n).mp hf, rfl⟩
  · intro g hg
    have hm := (mem_upto.mp hg).1
    simp only [diff, cut_mul b hp hps hm, natDegree_mul hp.1.ne_zero hm.ne_zero, pow_add]
    ring

theorem weight_nonneg {b : F[X] → ℝ} (hb : ∀ p, 0 ≤ b p) (s : Finset F[X]) (f : F[X]) :
    0 ≤ weight (cut s b) f := by
  exact prod_nonneg fun p _ => by unfold cut; split; exact hb p; exact le_rfl

theorem pow_deg_lt {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) {p : F[X]}
    (hp : p.Monic ∧ Irreducible p) : x ^ p.natDegree < 1 :=
  pow_lt_one₀ hx hx1 (hp.1.natDegree_pos_of_not_isUnit hp.2.not_isUnit).ne'

theorem total_le {s : Finset F[X]} (hs : Good s) {b : F[X] → ℝ} (hb : ∀ p, 0 ≤ b p)
    {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (n : ℕ) : total s b x n ≤ ∏ p ∈ s, euler b x p := by
  induction s using Finset.induction_on with
  | empty => simp [total_empty]
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self _ _)
    have hden := sub_pos.mpr (pow_deg_lt hx hx1 hp)
    have hmono : total (insert p s) b x n - total s b x n ≤
        total (insert p s) b x (n + p.natDegree) - total s b x (n + p.natDegree) := by
      unfold total
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      apply sum_le_sum_of_subset_of_nonneg
      · intro f hf
        exact mem_upto.mpr ⟨(mem_upto.mp hf).1, (mem_upto.mp hf).2.trans (Nat.le_add_right _ _)⟩
      · intro f _ _
        by_cases hpf : p ∈ pr f
        · rw [cut_zero b hpf hps, zero_mul, sub_zero]
          exact mul_nonneg (weight_nonneg hb _ _) (pow_nonneg hx _)
        · rw [cut_same b hpf, sub_self]
    rw [total_step b hp hps x n] at hmono
    have he : 0 ≤ euler b x p := by
      unfold euler
      have := hb p
      positivity
    rw [prod_insert hps]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (hs.mono (subset_insert p s))) he)
    rw [euler, add_mul, one_mul, div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hden]
    linarith only [hmono]

theorem shell_le_prod {s : Finset F[X]} (hs : Good s) (b : F[X] → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) (n : ℕ) :
    ‖shell (cut s b) (t * t) n‖ ≤ (∏ p ∈ s, euler (fun p => |b p|) t p) * t ^ n := by
  let a := fun p => |b p|
  have ha : ∀ p, 0 ≤ a p := fun _ => abs_nonneg _
  have hsub : mon F n ⊆ upto F n := fun f hf =>
    mem_upto.mpr ⟨(mem_mon.mp hf).1, (mem_mon.mp hf).2.le⟩
  have hle : (∑ f ∈ mon F n, weight (cut s a) f * t ^ f.natDegree) ≤ total s a t n :=
    sum_le_sum_of_subset_of_nonneg hsub fun f _ _ =>
      mul_nonneg (weight_nonneg ha _ _) (pow_nonneg ht _)
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (hle.trans (total_le hs ha ht ht1 n)) (pow_nonneg ht n)))
  rw [sum_mul]
  refine sum_le_sum fun f hf => ?_
  have he : |weight (cut s b) f| = weight (cut s a) f := by
    rw [weight, abs_prod, weight]
    exact prod_congr rfl fun p _ => by simp [cut, a, apply_ite abs]
  rw [Real.norm_eq_abs, abs_mul, he, abs_of_nonneg (pow_nonneg (mul_nonneg ht ht) _),
    mul_pow, (mem_mon.mp hf).2, mul_assoc]

theorem total_tendsto {s : Finset F[X]} (hs : Good s) (b : F[X] → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    Tendsto (total s b (t * t)) atTop (𝓝 (∑' n, shell (cut s b) (t * t) n)) := by
  have hsum : Summable (shell (cut s b) (t * t)) :=
    ((summable_geometric_of_lt_one ht ht1).mul_left _).of_norm_bounded (shell_le_prod hs b ht ht1)
  refine (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr' ?_
  exact Eventually.of_forall fun n => (sum_upto (fun f => weight (cut s b) f * (t * t) ^ f.natDegree) n).symm

theorem finite_euler {s : Finset F[X]} (hs : Good s) (b : F[X] → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    (∑' n, shell (cut s b) (t * t) n) = ∏ p ∈ s, euler b (t * t) p := by
  induction s using Finset.induction_on with
  | empty =>
    apply tendsto_nhds_unique (total_tendsto hs b ht ht1)
    rw [show total ∅ b (t * t) = fun _ => 1 from funext (total_empty b (t * t)), prod_empty]
    exact tendsto_const_nhds
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self _ _)
    have hg := hs.mono (subset_insert p s)
    have hlim := (total_tendsto hs b ht ht1).sub (total_tendsto hg b ht ht1)
    have hshift := hlim.comp (tendsto_add_atTop_nat p.natDegree)
    have hrec := (hlim.add ((total_tendsto hg b ht ht1).const_mul (b p))).const_mul
      ((t * t) ^ p.natDegree)
    have heq := tendsto_nhds_unique hshift (hrec.congr'
      (Eventually.of_forall fun n => (total_step b hp hps (t * t) n).symm))
    have hden := sub_pos.mpr (pow_deg_lt (mul_nonneg ht ht)
      ((mul_le_of_le_one_right ht ht1.le).trans_lt ht1) hp)
    rw [ih hg] at heq
    rw [prod_insert hps, euler, add_mul, one_mul, div_mul_eq_mul_div, ← sub_eq_iff_eq_add',
      eq_div_iff hden.ne']
    linarith only [heq]

end FqtShort
