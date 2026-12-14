import Mathlib

namespace Conjectures.Goldbach.LiuSmoothArecover_aux
open Filter Set Topology MeasureTheory
noncomputable section

abbrev Smooth (W : ℝ → ℂ) := ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W
abbrev Test (W : ℝ → ℂ) := (Smooth W ∧ HasCompactSupport W ∧ tsupport W ⊆ Ioi 0) ∧ tsupport W ⊆ Ioo 0 1

abbrev P (B : ℝ) := Icc (0:ℝ) B × Icc (-1:ℝ) 1
def d (i : ℕ) : ℝ := (1/2:ℝ)^i
def summand {B : ℝ} (W : ℝ → ℂ) (p : P B) (i : ℕ) (x : ℝ) : ℂ :=
  (d i * p.2.val) • W (p.1.val * x)
def series {B : ℝ} (W : ℝ → ℂ) (z : ℕ → P B) (x : ℝ) :=
  ∑' i, summand W (z i) i x

lemma sd : Summable d := summable_geometric_of_lt_one (by norm_num) (by norm_num)
lemma dp (i : ℕ) : 0 < d i := by unfold d; positivity
lemma coeff {B : ℝ} (p : P B) (i : ℕ) : ‖d i * p.2.val‖ ≤ d i := by
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (dp i), Real.norm_eq_abs]
  exact mul_le_of_le_one_right (dp i).le (abs_le.mpr p.2.property)

variable {W : ℝ → ℂ} {B : ℝ}

lemma ser_props (h : Smooth W) (hc : HasCompactSupport W) :
    Continuous (fun t : (ℕ → P B) × ℝ => series W t.1 t.2) ∧
    ∀ (z : ℕ → P B) (x : ℝ), Summable (fun i => summand W (z i) i x) := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous h.continuous
  have bd (i : ℕ) (p : P B) (x : ℝ) : ‖summand W p i x‖ ≤ d i * C := by
    unfold summand
    rw [norm_smul]
    exact mul_le_mul (coeff p i) (hC _) (norm_nonneg _) (dp i).le
  constructor
  · unfold series
    refine continuous_tsum (fun i => ?_) (sd.mul_right C) (fun i t => bd i (t.1 i) t.2)
    unfold summand
    have hw := h.continuous
    fun_prop
  · exact fun z x => .of_norm_bounded (sd.mul_right C) (fun i => bd i (z i) x)

lemma ser_smooth (h : Smooth W) (hc : HasCompactSupport W) (z : ℕ → P B) :
    Smooth (series W z) := by
  have hk (k : ℕ) : (k : WithTop ENat) ≤ ↑(⊤ : ENat) := by exact WithTop.coe_le_coe.mpr le_top
  choose C hC using fun k : ℕ =>
    (hc.iteratedFDeriv (𝕜 := ℝ) k).exists_bound_of_continuous (h.continuous_iteratedFDeriv (hk k))
  refine contDiff_tsum (f := fun i => summand W (z i) i)
    (v := fun k i => d i * (B^k * C k)) (fun i => ?_) (fun k _ => sd.mul_right _) ?_
  · exact (h.comp (contDiff_const.mul contDiff_id)).const_smul _
  intro k i x _
  let a := (z i).1.val
  have ha : 0 ≤ a := (z i).1.property.1
  have hb : a ≤ B := (z i).1.property.2
  have hg : ContDiff ℝ k (fun t : ℝ => W (a • t)) :=
    (h.of_le (hk k)).comp (contDiff_id.const_smul a)
  change ‖iteratedFDeriv ℝ k (fun t => (d i * (z i).2.val) • W (a • t)) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' hg.contDiffAt, iteratedFDeriv_comp_const_smul a (h.of_le (hk k)),
    norm_smul, norm_smul, Real.norm_eq_abs (a^k), abs_of_nonneg (pow_nonneg ha k)]
  exact mul_le_mul (coeff _ _) (mul_le_mul (pow_le_pow_left₀ ha hb k) (hC k _)
    (norm_nonneg _) (pow_nonneg (ha.trans hb) _)) (by positivity) (dp i).le

lemma update_mem {A : Type} [TopologicalSpace A] {z : ℕ → A} {U : Set (ℕ → A)}
    (hz : U ∈ 𝓝 z) : ∃ i, ∀ a, Function.update z i a ∈ U := by
  classical
  by_contra! h
  choose a ha using h
  have ht : Tendsto (fun i => Function.update z i (a i)) atTop (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro j
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop j] with i hi
    simp [hi.ne]
  exact (ht.eventually hz).exists.elim fun i hi => ha i hi

def cut (b : ContDiffBump (1/2 : ℝ)) (F : ℝ → ℂ) (x : ℝ) := b x • F x

lemma updated (h : Smooth W) (hc : HasCompactSupport W) (b : ContDiffBump (1/2 : ℝ))
    (z : ℕ → P B) (i : ℕ) (y : Icc (0:ℝ) B) (r : Icc (-1:ℝ) 1) :
    cut b (series W (Function.update z i (y,r))) =
    fun x => cut b (series W (Function.update z i (y,⟨0, by norm_num⟩))) x +
      (d i * r.val) • cut b (fun t => W (y.val*t)) x := by
  funext x
  have hh := ((ser_props h hc).2 (Function.update z i (y,⟨0, by norm_num⟩)) x).hasSum.add
    (hasSum_ite_eq i ((d i * r.val) • W (y.val*x)))
  have he : series W (Function.update z i (y,r)) x =
      series W (Function.update z i (y,⟨0, by norm_num⟩)) x + (d i * r.val) • W (y.val*x) := by
    refine HasSum.tsum_eq ?_
    apply hh.congr_fun
    intro j
    by_cases hj : j = i
    · subst j; simp [summand]
    · simp [hj]
  unfold cut
  rw [he, smul_add, smul_comm (b x)]

def pair (F : ℝ → ℂ) (x y : ℝ) := F x * star (F y)
def V (m : ℕ) := ArithmeticFunction.vonMangoldt m
def R (F : ℝ → ℂ) (X : ℝ) (n : ℕ) :=
  ∑ m ∈ Finset.Icc 1 (n-1), (V m:ℂ)*V (n-m)*pair F (m/X) ((n-m:ℕ)/X)
def D (F : ℝ → ℂ) (y : ℝ) := ∫ x in (0:ℝ)..y, pair F x (y-x)
def E (S : ℕ → ℝ) (F : ℝ → ℂ) (X : ℝ) (n : ℕ) :=
  R F X n - (X:ℂ)*S n*D F (n/X)
def Q (S : ℕ → ℝ) (F : ℝ → ℂ) (n : ℕ) :=
  R F n n - (n:ℂ)*S n*D F 1

lemma pc {T : Type} [TopologicalSpace T] {F : T → ℝ → ℂ}
    (hf : Continuous (Function.uncurry F)) {x y : T → ℝ} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => pair (F t) (x t) (y t)) :=
  (hf.comp (continuous_id.prodMk hx)).mul (hf.comp (continuous_id.prodMk hy)).star

lemma qc {T : Type} [TopologicalSpace T] {F : T → ℝ → ℂ}
    (S : ℕ → ℝ) (n : ℕ) (hf : Continuous (Function.uncurry F)) :
    Continuous (fun t => Q S (F t) n) := by
  refine Continuous.sub (continuous_finsetSum _ fun m _ =>
    continuous_const.mul (pc hf continuous_const continuous_const)) (continuous_const.mul ?_)
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun t x => pair (F t) x (1-x)) _ continuous_const
  exact (hf.mul (hf.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))).star)

def shift (F G : ℝ → ℂ) (r : ℝ) (x : ℝ) := F x + r • G x

lemma pol (F G : ℝ → ℂ) (r x y : ℝ) :
    pair (shift F G r) x y + pair (shift F G (-r)) x y =
    (2:ℂ)*pair F x y + (2:ℂ)*(r:ℂ)^2*pair G x y := by
  simp [shift, pair, Complex.real_smul]
  ring

lemma quad (S : ℕ → ℝ) (n : ℕ) {F G : ℝ → ℂ} (hf : Continuous F) (hg : Continuous G) (r : ℝ) :
    Q S (shift F G r) n + Q S (shift F G (-r)) n =
    2*Q S F n + 2*(r:ℂ)^2*Q S G n := by
  have hr : R (shift F G r) n n + R (shift F G (-r)) n n =
      2*R F n n + 2*(r:ℂ)^2*R G n n := by
    unfold R
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_add, pol]
    ring
  have hi (H : ℝ → ℂ) (hh : Continuous H) :
      IntervalIntegrable (fun x => pair H x (1-x)) volume 0 1 :=
    (hh.mul (hh.comp (continuous_const.sub continuous_id)).star).intervalIntegrable _ _
  have hs (s : ℝ) : Continuous (shift F G s) := hf.add (hg.const_smul s)
  have hd : D (shift F G r) 1 + D (shift F G (-r)) 1 =
      2*D F 1 + 2*(r:ℂ)^2*D G 1 := by
    unfold D
    rw [← intervalIntegral.integral_add (hi _ (hs _)) (hi _ (hs _)),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hi F hf).const_mul _) ((hi G hg).const_mul _)]
    exact intervalIntegral.integral_congr fun x _ => pol F G r x _
  unfold Q
  linear_combination hr - (n:ℂ)*S n*hd

lemma quad_bd (S : ℕ → ℝ) (n : ℕ) {F G : ℝ → ℂ} (hf : Continuous F) (hg : Continuous G)
    {r A : ℝ} (hr : 0 < r)
    (h₁ : ‖Q S (shift F G r) n‖ ≤ A)
    (h₂ : ‖Q S (shift F G (-r)) n‖ ≤ A)
    (h₀ : ‖Q S F n‖ ≤ A) :
    ‖Q S G n‖ ≤ 2*A/r^2 := by
  have hq := quad S n hf hg r
  have hle := (norm_sub_le (Q S (shift F G r) n + Q S (shift F G (-r)) n)
    (2*Q S F n)).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [hq, add_sub_cancel_left, norm_mul, norm_mul, norm_mul (2:ℂ), norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.norm_ofNat] at hle
  apply (le_div_iff₀ (by positivity : 0 < r^2)).mpr
  linarith

set_option maxHeartbeats 600000 in
lemma uniform (S : ℕ → ℝ) (p : ℝ) (hB : 0 < B) (h : Smooth W) (hc : HasCompactSupport W)
    (b : ContDiffBump (1/2:ℝ)) (hb : tsupport b ⊆ Ioo 0 1)
    (diag : ∀ F, Test F → ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
        ‖Q S F n‖ ≤ C*(n:ℝ)^p) :
    ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ n : ℕ, M ≤ n → ∀ y : Icc (0:ℝ) B,
      ‖Q S (cut b (fun t => W (y.val*t))) n‖ ≤ C*(n:ℝ)^p := by
  classical
  let F := fun z : ℕ → P B => cut b (series W z)
  have ht (z : ℕ → P B) : Test (F z) := by
    have hs : tsupport (F z) ⊆ Ioo 0 1 :=
      (tsupport_smul_subset_left b (series W z)).trans hb
    exact ⟨⟨b.contDiff.smul (ser_smooth h hc z), b.hasCompactSupport.smul_right,
      fun x hx => (hs hx).1⟩,hs⟩
  have hf : Continuous (Function.uncurry F) :=
    (b.contDiff (n := ⊤)).continuous.comp continuous_snd |>.smul (ser_props h hc).1
  let U := fun k : ℕ => ⋂ n : ℕ, ⋂ _ : k ≤ n,
    {z : ℕ → P B | ‖Q S (F z) n‖ ≤ (k:ℝ)*(n:ℝ)^p}
  have closed (k : ℕ) : IsClosed (U k) := isClosed_iInter fun n =>
    isClosed_iInter fun _ => isClosed_le (qc S n hf).norm continuous_const
  have cov : ⋃ k, U k = univ := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨C,_,M,hM⟩ := diag _ (ht z)
    obtain ⟨k,hk⟩ := exists_nat_gt C
    refine mem_iUnion.mpr ⟨max k M, mem_iInter.mpr fun n => mem_iInter.mpr fun hn => ?_⟩
    exact (hM n (le_trans (le_max_right _ _) hn)).trans
      (mul_le_mul_of_nonneg_right (hk.le.trans (Nat.cast_le.mpr (le_max_left _ _))) (by positivity))
  let : Nonempty (P B) := ⟨(⟨0,le_rfl,hB.le⟩,⟨0,by norm_num⟩)⟩
  obtain ⟨k,z,hz⟩ := nonempty_interior_of_iUnion_of_closed closed cov
  obtain ⟨i,hi⟩ := update_mem (mem_interior_iff_mem_nhds.mp hz)
  have hd := dp i
  refine ⟨2*((k:ℝ)+1)/(d i)^2, by positivity, k, ?_⟩
  intro n hn y
  let z₀ := Function.update z i (y,⟨0,by norm_num⟩)
  let G := cut b (fun t => W (y.val*t))
  have bound (r : Icc (-1:ℝ) 1) :
      ‖Q S (shift (F z₀) G (d i * r.val)) n‖ ≤ ((k:ℝ)+1)*(n:ℝ)^p := by
    have hu : ‖Q S (cut b (series W (Function.update z i (y,r)))) n‖ ≤ (k:ℝ)*(n:ℝ)^p :=
      mem_iInter.mp (mem_iInter.mp (hi (y,r)) n) hn
    rw [updated h hc b z i y r] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have cg : Continuous G := (b.contDiff (n := ⊤)).continuous.smul
    (h.continuous.comp (continuous_const.mul continuous_id))
  rw [div_mul_eq_mul_div, mul_assoc]
  apply quad_bd S n (ht z₀).1.1.continuous cg hd
  · simpa using bound ⟨1,by norm_num⟩
  · simpa using bound ⟨-1,by norm_num⟩
  · have he : shift (F z₀) G 0 = F z₀ := by funext t; simp [shift]
    simpa only [mul_zero, he] using bound ⟨0,by norm_num⟩

lemma bounds (hc : HasCompactSupport W) (hs : tsupport W ⊆ Ioi 0) :
    ∃ a B : ℝ, 0 < a ∧ 2*a < B ∧ ∀ x, W x ≠ 0 → a ≤ x ∧ 2*x ≤ B := by
  have hm := hc.isCompact.insert (1:ℝ)
  obtain ⟨a,ha,hmin⟩ := hm.exists_isMinOn (insert_nonempty _ _) continuousOn_id
  obtain ⟨b,_,hmax⟩ := hm.exists_isMaxOn (insert_nonempty _ _) continuousOn_id
  have hab : a ≤ b := hmax ha
  refine ⟨a,2*b+1,?_,by linarith,?_⟩
  · rcases ha with ha | ha
    · change a = 1 at ha; linarith
    · exact hs ha
  intro x hx
  have hx' : x ∈ insert 1 (tsupport W) := mem_insert_of_mem _ (subset_tsupport W hx)
  have : x ≤ b := hmax hx'
  exact ⟨hmin hx',by linarith⟩

lemma make_cut {a : ℝ} (ha : 0 < a) (hab : 2*a < B) :
    ∃ b : ContDiffBump (1/2:ℝ), tsupport b ⊆ Ioo 0 1 ∧
      ∀ t : ℝ, a/B ≤ t → a/B ≤ 1-t → b t = 1 := by
  have hB : 0 < B := by linarith
  have hp := div_pos ha hB
  have hlt : a/B < 1/2 := (div_lt_iff₀ hB).mpr (by linarith)
  let b : ContDiffBump (1/2:ℝ) := ⟨1/2-a/B,1/2-a/B/2,by linarith,by linarith⟩
  refine ⟨b,?_,?_⟩
  · rw [b.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le] at hx
    change -(1/2-a/B/2) ≤ x-1/2 ∧ x-1/2 ≤ 1/2-a/B/2 at hx
    exact ⟨by linarith,by linarith⟩
  intro t ht hu
  apply b.one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
  change -(1/2-a/B) ≤ t-1/2 ∧ t-1/2 ≤ 1/2-a/B
  constructor <;> linarith

lemma cut_pair {a y : ℝ} (ha : 0 < a) (hB : 0 < B) (hy : y ≤ B)
    (hw : ∀ x, W x ≠ 0 → a ≤ x ∧ 2*x ≤ B)
    (b : ContDiffBump (1/2:ℝ)) (hb : ∀ t : ℝ, a/B ≤ t → a/B ≤ 1-t → b t = 1)
    {u v : ℝ} (huv : u+v=1) :
    pair (cut b (fun t => W (y*t))) u v = pair W (y*u) (y*v) := by
  by_cases hu : W (y*u) = 0
  · simp [pair,cut,hu]
  by_cases hv : W (y*v) = 0
  · simp [pair,cut,hv]
  have h₁ := (hw _ hu).1
  have h₂ := (hw _ hv).1
  have hpos : 0 < y := by nlinarith [congrArg (y * ·) huv]
  have aux (t : ℝ) (ht : a ≤ y*t) : a/B ≤ t := by
    have ht' : 0 ≤ t := nonneg_of_mul_nonneg_right (ha.le.trans ht) hpos
    exact (div_le_iff₀ hB).mpr (by nlinarith)
  have bu := hb u (aux u h₁) (by linarith [aux v h₂])
  have bv := hb v (aux v h₂) (by linarith [aux u h₁])
  simp [pair,cut,bu,bv]

lemma outside (S : ℕ → ℝ) (X : ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a)
    (hw : ∀ x, W x ≠ 0 → a ≤ x ∧ 2*x ≤ B) (ho : ¬ (a ≤ n/X ∧ n/X ≤ B)) :
    E S W X n = 0 := by
  have hz (u v : ℝ) (huv : u + v = n/X) : pair W u v = 0 := by
    by_cases hu : W u = 0
    · simp [pair, hu]
    by_cases hv : W v = 0
    · simp [pair, hv]
    exact (ho ⟨by linarith [hw _ hu, hw _ hv], by linarith [hw _ hu, hw _ hv]⟩).elim
  have hd : D W (n/X) = 0 := by
    unfold D
    simp_rw [show ∀ x : ℝ, pair W x (n/X-x) = 0 from fun x => hz _ _ (by ring)]
    simp
  have hr : R W X n = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm' : m ≤ n := (Finset.mem_Icc.mp hm).2.trans (Nat.sub_le ..)
    rw [hz, mul_zero]
    rw [Nat.cast_sub hm']
    ring
  simp [E,hr,hd]

lemma rescale (S : ℕ → ℝ) {X : ℝ} (hx : 0 < X) (n : ℕ) (hn : 0 < n)
    {a : ℝ} (ha : 0 < a) (hB : 0 < B) (hy : n/X ≤ B)
    (hw : ∀ x, W x ≠ 0 → a ≤ x ∧ 2*x ≤ B)
    (b : ContDiffBump (1/2:ℝ)) (hb : ∀ t : ℝ, a/B ≤ t → a/B ≤ 1-t → b t = 1) :
    E S W X n = Q S (cut b (fun t => W (n/X*t))) n := by
  let y := (n:ℝ)/X
  have yn : y ≠ 0 := by unfold y; positivity
  have hn' : (n:ℝ) ≠ 0 := by positivity
  let G := cut b (fun t => W (y*t))
  have hr : R G n n = R W X n := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ n := (Finset.mem_Icc.mp hm).2.trans (Nat.sub_le ..)
    have hc : (m:ℝ)/n + ((n-m:ℕ):ℝ)/n = 1 := by
      rw [Nat.cast_sub hm', ← add_div, add_sub_cancel, div_self hn']
    unfold G
    rw [cut_pair ha hB hy hw b hb hc]
    have eq (u : ℝ) : y*(u/n) = u/X := by unfold y; field_simp
    rw [eq,eq]
  have hd : D G 1 = (y⁻¹:ℝ) • D W y := by
    calc
      _ = ∫ x in (0:ℝ)..1, (fun u => pair W u (y-u)) (y*x) := by
        apply intervalIntegral.integral_congr
        intro x _
        dsimp only [G,y]
        rw [cut_pair ha hB hy hw b hb (show x + (1-x) = 1 by ring)]
        rw [mul_sub,mul_one]
      _ = _ := by
        rw [intervalIntegral.integral_comp_mul_left (fun u => pair W u (y-u)) yn, mul_zero, mul_one]
        rfl
  change R W X n - (X:ℂ)*S n*D W y = R G n n - (n:ℂ)*S n*D G 1
  rw [hr,hd,Complex.real_smul]
  unfold y
  push_cast
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

lemma recover (S : ℕ → ℝ) (p : ℝ) (hp : 0 < p) (hc : Smooth W)
    (hk : HasCompactSupport W) (hs : tsupport W ⊆ Ioi 0)
    (diag : ∀ F, Test F → ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
        ‖Q S F n‖ ≤ C*(n:ℝ)^p) :
    ∃ C X₀ : ℝ, 0 < C ∧ ∀ X : ℝ, X₀ ≤ X → ∀ n : ℕ, 0 < n →
      ‖E S W X n‖ ≤ C*X^p := by
  obtain ⟨a,B,ha,hab,hw⟩ := bounds hk hs
  have hB : 0 < B := by linarith
  obtain ⟨b,hb,hcut⟩ := make_cut ha hab
  obtain ⟨C,hC,M,hM⟩ := uniform S p hB hc hk b hb diag
  refine ⟨C*B^p, (M:ℝ)/a+1, by positivity, ?_⟩
  intro X hX n hn
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hX
  by_cases hy : a ≤ (n:ℝ)/X ∧ (n:ℝ)/X ≤ B
  · have hm : (M:ℝ) ≤ n := calc
      _ ≤ X*a := (div_le_iff₀ ha).mp (by linarith)
      _ = a*X := mul_comm _ _
      _ ≤ _ := (le_div_iff₀ hx).mp hy.1
    rw [rescale S hx n hn ha hB hy.2 hw b hcut]
    refine (hM n (by exact_mod_cast hm) ⟨_,ha.le.trans hy.1,hy.2⟩).trans ?_
    rw [mul_assoc, ← Real.mul_rpow hB.le hx.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hx).mp hy.2) hp.le) hC.le
  · rw [outside S X n ha hw hy, norm_zero]
    positivity

end
end Conjectures.Goldbach.LiuSmoothArecover_aux

open Conjectures.Goldbach.LiuSmoothArecover_aux

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.LiuSmoothArecover : (by
  classical
  exact
    let twin : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let S : ℕ → ℝ := fun n => if Even n then 2*twin*∏ p ∈ n.primeFactors, if 2<p then ((p:ℝ)-1)/(p-2:ℝ) else 1 else 0
    let V := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let R := fun (W : ℝ → ℂ) (X : ℝ) (h : ℕ) => ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))
    let Good := fun W : ℝ → ℂ => ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    let Diag := ∀ W, Small W → ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∃ M : ℕ, ∀ n : ℕ, M≤n →
      ‖R W n n - (n:ℂ)*S n*D W 1‖ ≤ C*(n:ℝ)^((1:ℝ)/2+ε)
    let Plus := ∀ W, Good W → ∀ ε : ℝ, 0<ε → ∃ C X₀ : ℝ, 0<C ∧ ∀ X : ℝ, X₀≤X → ∀ h : ℕ, 0<h →
      ‖R W X h - (X:ℂ)*S h*D W (h/X)‖ ≤ C*X^((1:ℝ)/2+ε)
    Diag → Plus) := by
  intro twin S V₀ R₀ Good Small D₀ J Diag Plus diag W hW ε hε
  have er (F : ℝ → ℂ) (X : ℝ) (n : ℕ) : R₀ F X n = R F X n := by
    refine Finset.sum_congr rfl fun m _ => ?_
    exact mul_assoc _ _ _
  have hd : ∀ F, Test F → ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
      ‖Q S F n‖ ≤ C*(n:ℝ)^((1:ℝ)/2+ε) := by
    intro F hF
    obtain ⟨C,hC,M,hM⟩ := diag F hF ε hε
    refine ⟨C,hC,M,fun n hn => ?_⟩
    have h := hM n hn
    rw [er] at h
    exact h
  obtain ⟨C,X₀,hC,h⟩ := recover S _ (by positivity) hW.1 hW.2.1 hW.2.2 hd
  refine ⟨C,X₀,hC,fun X hX n hn => ?_⟩
  rw [er]
  exact h X hX n hn
