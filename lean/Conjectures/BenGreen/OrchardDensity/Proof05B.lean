import Conjectures.BenGreen.OrchardDensity.Proof05A

noncomputable section
section
section SourceFiniteFailures

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Tests (Ω : ℕ → Type*) := ℕ → ℕ → Mask Ω
variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def failures (T : Tests Ω) (j m k : ℕ) : Mask Ω :=
  fun n x => ∃ a : ℕ, m ≤ a ∧ a ≤ k ∧ ¬ T j a n x
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Valid (T : Tests Ω) : Prop :=
  ∀ j : ℕ, ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, ∀ k : ℕ, ∀ᶠ n in U, freq (failures T j m k n) ≤ δ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Schedule (T : Tests Ω) where
  start : ℕ → ℕ
  stop : ℕ → ℕ
  large : Tendsto stop U atTop
  rare : ∀ j, ∀ᶠ n in U, freq (failures T j (start j) (stop n) n) ≤ (dyad j)^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Profile.valid {F : ℕ → Values Ω} {g : Values Ω} (h : Profile F g) :
    Valid (fun j k n x => |F k n x - g n x| ≤ dyad j) := by
  intro j δ hδ
  unfold failures
  simpa only [not_le] using h _ (dyad_pos j) δ hδ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Valid.and {A B : Tests Ω} (h : Valid A) (h' : Valid B) :
    Valid (fun j k n x => A j k n x ∧ B j k n x) := by
  intro j δ hδ
  obtain ⟨a, ha⟩ := h j _ (half_pos hδ)
  obtain ⟨b, hb⟩ := h' j _ (half_pos hδ)
  refine ⟨max a b, ?_⟩
  intro k
  filter_upwards [ha k, hb k] with n hn hn'
  apply le_trans _ ((freq_or _ _).trans ((add_le_add hn hn').trans (by linarith)))
  apply freq_mono
  rintro x ⟨l, hl, hl', hx⟩
  rcases not_and_or.mp hx with hx | hx
  · exact .inl ⟨l, (max_le_iff.mp hl).1, hl', hx⟩
  · exact .inr ⟨l, (max_le_iff.mp hl).2, hl', hx⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Valid.schedule {T : Tests Ω} (h : Valid T) : Nonempty (Schedule T) := by
  choose m hm using fun j => h j _ (pow_pos (dyad_pos j) 2)
  let p := fun k n => ∀ j ≤ k, freq (failures T j (m j) k n) ≤ (dyad j)^2
  have hp (k) : ∀ᶠ n in U, p k n :=
    (eventually_all_finite (Set.finite_Iic k)).mpr fun j _ => hm j k
  obtain ⟨ν, hν, hv⟩ := slow p hp
  refine ⟨⟨m, ν, hν, ?_⟩⟩
  intro j
  filter_upwards [hv, hν.eventually (eventually_ge_atTop j)] with n hn hj
  exact hn (ν n) le_rfl _ hj
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem dyad_le_one (j : ℕ) : dyad j ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)
end Arrays
variable {L a δ : ℝ} {S : Patches L a δ}
namespace Patches.Data
variable (D : S.Data)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def tests : Tests S.Flags := fun j k n f =>
  (|forwardSlope S.shift S.first k n f - D.w n f| ≤ dyad j ∧
   |backwardSlope S.shift S.first k n f - D.w n f| ≤ dyad j) ∧
  (|forwardSlope S.shift S.second k n f - D.z n f| ≤ dyad j ∧
   |backwardSlope S.shift S.second k n f - D.z n f| ≤ dyad j) ∧
  (|shifts S.shift D.marked k n f - D.keep.p n f| ≤ dyad j ∧
   |act (inv S.shift) (shifts (inv S.shift) D.marked k) n f - D.keep.p n f| ≤ dyad j)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem tests_valid : Valid D.tests :=
  (D.speedX.plus.valid.and D.speedX.minus.valid).and
    ((D.speedY.plus.valid.and D.speedY.minus.valid).and
      (D.count_forward.valid.and D.count_backward.valid))
variable {D} (G : Schedule D.tests)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def badFlags (j : ℕ) : Mask S.Flags :=
  fun n => failures D.tests j (G.start j) (G.stop n) n
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def badSites (j : ℕ) : Mask S.Sites :=
  fun n s => ∃ i, badFlags G j n (s,i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def badCells (j : ℕ) : Mask S.Cells := S.liftMask (badSites G j)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem bad_bound (j : ℕ) : ∀ᶠ n in U, freq (badCells G j n) ≤ 4 * (dyad j)^2 := by
  filter_upwards [G.rare j] with n hn
  rw [badCells, S.freq_liftMask]
  apply (mul_le_of_le_one_left (freq_nonneg _) (S.fraction_le n)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hn (show (0 : ℝ) ≤ 4 by norm_num))
  let f := fun x => gate (badFlags G j n x)
  change freq (badSites G j n) ≤ 4 * 𝔼 x, f x
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) ≤ 4) (expect_nonneg (fun _ _ => gate_nonneg _)))
  rw [← role_sum f, freq, ← S.role_expect]
  apply expect_le_expect
  intro x _
  have hf (i : Fin 3) (_ : i ∈ univ) : 0 ≤ f (x.1, i) := gate_nonneg _
  by_cases h : badSites G j n x.1
  · rw [gate_of h]
    obtain ⟨i, hi⟩ := h
    exact (gate_of hi).ge.trans (single_le_sum hf (mem_univ i))
  · rw [gate_of_not h]
    exact sum_nonneg hf
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem typical_tail :
    Typical (fun r : Root S.Cells => ∀ᶠ j in atTop, ∀ᶠ n in U, ¬ badCells G j n (r n)) := by
  apply Typical.tail (C := 4) (by norm_num)
  intro j
  filter_upwards [bad_bound G j] with n hn
  exact hn.trans (mul_le_mul_of_nonneg_left
    (by rw [sq]; exact mul_le_of_le_one_right (dyad_pos j).le (dyad_le_one j)) (by norm_num))
end Patches.Data
namespace Arrays
variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def observed (T : Plane Ω) (r : Root Ω) (A : Mask Ω) (p : Index) : Prop :=
  ∀ᶠ n in U, A n (move (T.translate p) r n)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)] in
theorem observed_gate (T : Plane Ω) (r : Root Ω) (A : Mask Ω) :
    T.field r (light A) = fun p => gate (observed T r A p) := by
  funext p
  exact (gate_limit (fun n => A n (move (T.translate p) r n))).limUnder_eq
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Recurrent (T : Plane Ω) (r : Root Ω) (A : Mask Ω) : Prop :=
  ∃ c : ℝ, Homogeneous (fun p => gate (observed T r A p)) c ∧
    ∀ p : Index, observed T r A p → 0 < c
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem typical_mask (T : Plane Ω) (A : Mask Ω) : Typical (fun r => Recurrent T r A) := by
  obtain ⟨g, hg⟩ := predict T (light_bounded A)
  apply (hg.positive_density (fun _ _ => gate_nonneg _)).mono
  rintro r ⟨hr, hr'⟩
  rw [observed_gate] at hr hr'
  exact ⟨_, hr, fun p hp => hr' p (zero_lt_one.trans_eq (gate_of hp).symm)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sparse_means (T : Plane Ω) (A : ℕ → Mask Ω) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j, ∀ᶠ n in U, freq (A j n) ≤ C * (dyad j)^2) :
    Typical (fun r => ∀ᶠ j in atTop, ∃ c : ℝ, |c| ≤ dyad j ∧
      Homogeneous (fun p => gate (observed T r (A j) p)) c) := by
  choose g hg using fun j => predict T (light_bounded (A j))
  let E := fun j n (x : Ω n) => dyad j < |g j n x|
  have he (j) : ∀ᶠ n in U, freq (E j n) ≤ (C+1) * dyad j := by
    have hj := dyad_pos j
    filter_upwards [h j, (hg j).mass_bound (pow_pos hj 2)] with n hn hn'
    have hm : mass (light (A j)) n = freq (A j n) :=
      expect_congr rfl fun _ _ => abs_of_nonneg (gate_nonneg _)
    rw [hm] at hn'
    apply (freq_markov hj (fun x => abs_nonneg (g j n x)) (fun _ hx => hx.le)).trans
    rw [div_le_iff₀ hj]
    change mass (g j) n ≤ _
    linarith only [hn, hn']
  have ht := Typical.tail (A := E) (C := C+1) (by linarith) he
  apply (ht.and (Typical.nat (fun j => (hg j).homogeneous))).mono
  rintro r ⟨hr, hh⟩
  filter_upwards [hr] with j hj
  refine ⟨here r (g j), ?_, ?_⟩
  · exact le_of_tendsto ((hg j).output.sample_limit r).abs
      (hj.mono fun _ hn => le_of_not_gt hn)
  · rw [← observed_gate]
    exact hh j
end Arrays
namespace Rooted
open Patches.Data
variable (B : Rooted S) {D : S.Data} (G : Schedule D.tests)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def bad (j : ℕ) (p : Index) : Prop := observed S.plane B.root (badCells G j) p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem tested {i : B.Incident} {j k : ℕ} (h : ¬ B.bad G j i.1.val) (hk : G.start j ≤ k) :
    ∀ᶠ n in U, D.tests j k n (B.flag i n) := by
  have hh : ∀ᶠ n in U, ¬badCells G j n (S.atIndex B.root i.1 n) :=
    Ultrafilter.eventually_not.mpr h
  filter_upwards [hh, i.1.2, G.large.eventually (eventually_ge_atTop k)] with n hn ho hk'
  by_contra ht
  exact hn ⟨ho, i.2, k, hk, hk', ht⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Accurate (R : B.Routing) (i : B.Incident) (j k : ℕ) : Prop where
  xp : |(R.slopeAt i k).1 - B.wx D (B.carrier i)| ≤ dyad j
  xm : |(R.slopeAt i (-(k : ℤ))).1 - B.wx D (B.carrier i)| ≤ dyad j
  yp : |(R.slopeAt i k).2 - B.wy D (B.carrier i)| ≤ dyad j
  ym : |(R.slopeAt i (-(k : ℤ))).2 - B.wy D (B.carrier i)| ≤ dyad j
  cp : |R.countPlus D i k - B.rate D (B.carrier i)| ≤ dyad j
  cm : |R.countMinus D i k - B.rate D (B.carrier i)| ≤ dyad j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem accurate (h : B.Good D) (R : B.Routing) {i : B.Incident} {j k : ℕ}
    (hn : ¬ B.bad G j i.1.val) (hk : G.start j ≤ k) : B.Accurate (D := D) R i j k := by
  have ht := B.tested G (i := i) hn hk
  have hu := R.forward_limit i k
  have hv := R.backward_limit i k
  exact ⟨le_of_tendsto (hu.fst_nhds.sub (h.wx_limit i)).abs (ht.mono fun _ he => he.1.1),
    le_of_tendsto (hv.fst_nhds.sub (h.wx_limit i)).abs (ht.mono fun _ he => he.1.2),
    le_of_tendsto (hu.snd_nhds.sub (h.wy_limit i)).abs (ht.mono fun _ he => he.2.1.1),
    le_of_tendsto (hv.snd_nhds.sub (h.wy_limit i)).abs (ht.mono fun _ he => he.2.1.2),
    le_of_tendsto ((R.countPlus_limit D i k).sub (h.rate_limit i)).abs
      (ht.mono fun _ he => he.2.2.1),
    le_of_tendsto ((R.countMinus_limit D i k).sub (h.rate_limit i)).abs
      (ht.mono fun _ he => he.2.2.2)⟩
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteFailures
section SourceFiniteSupport
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Attributes := Fin 3 → Fin 3 → ℝ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev QAttributes := Fin 3 → Fin 3 → ℚ
variable {L a δ : ℝ} {S : Patches L a δ} {D : S.Data}
namespace Patches.Data
variable (D)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def attrs (n : ℕ) (s : S.Sites n) : Attributes := fun i =>
  ![S.slope n (s,i), D.w n (s,i), D.z n (s,i)]
variable {D} (G : Schedule D.tests)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def pattern (q : QAttributes) (k j : ℕ) : Mask S.Cells :=
  S.liftMask (fun n s => D.chosen n s ∧ ¬ badSites G j n s ∧
    ∀ i c, |D.attrs n s i c - (q i c : ℝ)| < dyad k)
end Patches.Data
namespace Rooted
open Patches.Data
variable (B : Rooted S)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def attr (D : S.Data) (p : B.Node) : Attributes := fun i =>
  ![B.slope (B.atRole p i), B.wx D (B.atRole p i), B.wy D (B.atRole p i)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Good.attr_limit {B : Rooted S} (h : B.Good D) (p : B.Node) (i : Fin 3) (c : Fin 3) :
    Tendsto (fun n => D.attrs n (B.site p n) i c) U (𝓝 (B.attr D p i c)) := by
  fin_cases c
  · exact B.slope_limit (p,i)
  · exact h.wx_limit (p,i)
  · exact h.wy_limit (p,i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem observed_site {A : Mask S.Sites} {p : Index}
    (h : observed S.plane B.root (S.liftMask A) p) :
    ∃ q : B.Node, q.val = p ∧ ∀ᶠ n in U, A n (B.site q n) :=
  ⟨⟨p, h.mono fun _ hn => hn.1⟩, rfl, h.mono fun _ hn => hn.2⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem observed_at (A : Mask S.Sites) (p : B.Node) :
    observed S.plane B.root (S.liftMask A) p ↔ ∀ᶠ n in U, A n (B.site p n) :=
  ⟨fun h => h.mono fun _ hn => hn.2, fun h => (p.2.and h).mono fun _ hn => hn⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem observed_origin (h : B.Good D) :
    observed S.plane B.root D.markedCells (0,0) :=
  (B.observed_at D.chosen B.center).mpr h.origin
variable (G : Schedule D.tests)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem not_bad (p : B.Node) (j : ℕ) :
    ¬ B.bad G j p ↔ ∀ᶠ n in U, ¬ badSites G j n (B.site p n) := by
  rw [bad, badCells, B.observed_at, Ultrafilter.eventually_not]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Rich : Prop where
  good : B.Good D
  marks : Recurrent S.plane B.root D.markedCells
  localPattern : ∀ q k j, Recurrent S.plane B.root (pattern G q k j)
  tail : ∀ p : Index, ∀ᶠ j in atTop, ¬ B.bad G j p
  sparse : ∀ᶠ j in atTop, ∃ c : ℝ, |c| ≤ dyad j ∧
    Homogeneous (fun p => gate (B.bad G j p)) c
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rich_exists {P : Root S.Cells → Prop} (hp : Typical P) :
    ∃ B : Rooted S, B.Rich G ∧ P B.root := by
  have hm := typical_mask S.plane D.markedCells
  have ht := S.typical_everywhere (typical_tail G)
  have hs := sparse_means S.plane (badCells G) (by norm_num : (0 : ℝ) ≤ 4) (Patches.Data.bad_bound G)
  have hr := Typical.all (fun q : QAttributes => Typical.nat (fun k => Typical.nat
    (fun j => typical_mask S.plane (pattern G q k j))))
  obtain ⟨B,hB,hp',hm',hr',ht',hs'⟩ :=
    generic_exists D (hp.and (hm.and (hr.and (ht.and hs))))
  refine ⟨B, ⟨hB, hm', hr', ?_, hs'⟩, hp'⟩
  intro p
  filter_upwards [ht' p] with j hj
  exact Ultrafilter.eventually_not.mp hj
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def similar (D : S.Data) (p q : B.Node) (ε : ℝ) : Prop :=
  ∀ i c, |B.attr D p i c - B.attr D q i c| < ε
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem near_pattern (h : B.Good D) (q : QAttributes) (k j : ℕ) {p : Index}
    (hp : observed S.plane B.root (pattern G q k j) p) :
    ∃ r : B.Node, r.val = p ∧ B.chosen D r ∧ ¬ B.bad G j p ∧
      ∀ i c, |B.attr D r i c - (q i c : ℝ)| ≤ dyad k := by
  obtain ⟨r, rfl, hr⟩ := B.observed_site hp
  refine ⟨r, rfl, hr.mono (fun _ hn => hn.1), (B.not_bad G r j).mpr ?_, ?_⟩
  · exact hr.mono fun _ hn => hn.2.1
  · intro i c
    apply le_of_tendsto ((h.attr_limit r i c).sub_const _).abs
    exact hr.mono fun _ hn => (hn.2.2 i c).le
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem in_pattern (h : B.Good D) (q : QAttributes) (k j : ℕ) {p : B.Node}
    (hp : B.chosen D p) (hj : ¬ B.bad G j p)
    (hq : ∀ i c, |B.attr D p i c - (q i c : ℝ)| < dyad k) :
    observed S.plane B.root (pattern G q k j) p := by
  rw [pattern, B.observed_at]
  refine hp.and (((B.not_bad G p j).mp hj).and ?_)
  exact eventually_all.mpr fun i => eventually_all.mpr fun c =>
    (tendsto_order.mp ((h.attr_limit p i c).sub_const _).abs).2 _ (hq i c)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rational_box (v : Attributes) (k : ℕ) :
    ∃ q : QAttributes, ∀ i c, |v i c - (q i c : ℝ)| < dyad k := by
  have hh (i c) : ∃ q : ℚ, |v i c - (q : ℝ)| < dyad k := by
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_add_of_pos_right (v i c) (dyad_pos k))
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith [dyad_pos k]⟩⟩
  choose q hq using hh
  exact ⟨q,hq⟩
namespace Rich
variable {B G} (h : B.Rich G)
include h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem density :
    ∃ c : ℝ, 0 < c ∧ Homogeneous (fun p => gate (observed S.plane B.root D.markedCells p)) c := by
  obtain ⟨c, hc, hc'⟩ := h.marks
  exact ⟨c, hc' _ (B.observed_origin h.good), hc⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem support {p : B.Node} (hp : B.chosen D p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ E : Index → Prop, ∃ c : ℝ, 0 < c ∧
      Homogeneous (fun x => gate (E x)) c ∧
      ∀ x, E x → ∃ q : B.Node, q.val = x ∧ B.chosen D q ∧ ¬ B.bad G j x ∧
        B.similar D q p ε := by
  obtain ⟨k, hk⟩ := ((tendsto_order.mp dyad_zero).2 _ (half_pos hε)).exists
  obtain ⟨q, hq⟩ := rational_box (B.attr D p) k
  filter_upwards [h.tail p] with j hj
  obtain ⟨c, hc, hc'⟩ := h.localPattern q k j
  have he := hc' p (B.in_pattern G h.good q k j hp hj hq)
  refine ⟨_, c, he, hc, ?_⟩
  intro x hx
  obtain ⟨r, hr, hm, hb, ha⟩ := B.near_pattern G h.good q k j hx
  refine ⟨r, hr, hm, hb, ?_⟩
  intro i s
  apply lt_of_le_of_lt (abs_sub_le _ (q i s : ℝ) _)
  rw [abs_sub_comm (q i s : ℝ)]
  linarith only [ha i s, hq i s, hk]
end Rich
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteSupport
section SourceFiniteDensity
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def initial (n : ℕ) : Finset ℤ := (range n).image (fun i : ℕ => (i : ℤ))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def corner (i j : ℕ) : Finset Index := initial i ×ˢ initial j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def votes (A : Index → Prop) (i j : ℕ) := (corner i j).filter A
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_votes {A : Index → Prop} {p : Index} {i j : ℕ} :
    p ∈ votes A i j ↔ p ∈ corner i j ∧ A p := Finset.mem_filter
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_initial {x : ℤ} {n : ℕ} : x ∈ initial n ↔ 0 ≤ x ∧ x < n := by
  rw [initial, mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [mem_range] at hk
    omega
  · intro hx
    exact ⟨x.toNat, mem_range.mpr (by omega), by omega⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_corner {p : Index} {i j : ℕ} :
    p ∈ corner i j ↔ (0 ≤ p.1 ∧ p.1 < i) ∧ (0 ≤ p.2 ∧ p.2 < j) := by
  rw [corner, mem_product, mem_initial, mem_initial]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem corner_subset (n : ℕ) : corner n n ⊆ box (0,0) n := by
  intro p hp
  rw [mem_corner] at hp
  rw [mem_box]
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem gate_sum {α : Type*} (A : α → Prop) (X : Finset α) :
    ∑ x ∈ X, gate (A x) = ((X.filter A).card : ℝ) := by
  unfold gate
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem initial_sum (f : ℤ → ℝ) (i : ℕ) :
    ∑ x ∈ initial i, f x = ∑ j ∈ range i, f j := by
  rw [initial, sum_image]
  · exact (show Function.Injective (fun i : ℕ => (i : ℤ)) from by intro i j he; change (i : ℤ) = j at he; omega).injOn
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem corner_sum (f : Index → ℝ) (i j : ℕ) :
    ∑ x ∈ corner i j, f x = ∑ b ∈ range j, ∑ a ∈ range i, f (a,b) := by
  rw [corner, sum_product_right, initial_sum]
  exact sum_congr rfl fun _ _ => initial_sum _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem corner_rectangle (f : Index → ℝ) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    ∑ x ∈ corner i j, f x = rectangle f true true i j * i * j := by
  rw [corner_sum]
  simp only [rectangle, signed, if_true, expect_eq_sum_div_card, card_range, ← sum_div]
  field_simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem votes_formula (A : Index → Prop) {n : ℕ} (hn : 0 < n) :
    ((votes A n n).card : ℝ) = rectangle (fun x => gate (A x)) true true n n * (n : ℝ)^2 := by
  rw [votes, ← gate_sum, corner_rectangle _ hn hn]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem votes_sub (A B : Index → Prop) (n : ℕ) :
    ((votes A n n).card : ℝ) - (votes B n n).card ≤ (votes (fun x => A x ∧ ¬ B x) n n).card := by
  unfold votes
  rw [← gate_sum, ← gate_sum, ← gate_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro x _
  by_cases hb : B x
  · rw [gate_of hb]
    exact (sub_nonpos.mpr (gate_le _)).trans (gate_nonneg _)
  · rw [gate_of_not hb, sub_zero, show (A x ∧ ¬B x) ↔ A x by simp [hb]]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem RectMean.votes_near {A : Index → Prop} {c : ℝ}
    (h : RectMean (fun p => gate (A p)) c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (c-ε) * (n : ℝ)^2 ≤ (votes A n n).card ∧
      ((votes A n n).card : ℝ) ≤ (c+ε) * (n : ℝ)^2 := by
  obtain ⟨m, hm⟩ := h true true ε hε
  filter_upwards [eventually_ge_atTop m, eventually_gt_atTop 0] with n hn hn'
  rw [votes_formula A hn']
  obtain ⟨h₁, h₂⟩ := abs_lt.mp (hm n hn n hn)
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _),
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)⟩
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} {D : S.Data} {G : Schedule D.tests}
    {B : Rooted S}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem nodes_of_finite {B : Rooted S} (V : Finset Index)
    (h : ∀ p ∈ V, S.active (S.atIndex B.root p)) :
    ∃ T : Finset B.Node, T.card = V.card ∧ ∀ p ∈ T, p.val ∈ V := by
  let f : ↥V → B.Node := fun p => ⟨p.val, h p p.2⟩
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun q : B.Node => q.val) he)
  refine ⟨univ.image f, ?_, ?_⟩
  · rw [card_image_of_injective _ hf, card_univ, Fintype.card_coe]
  · intro p hp
    obtain ⟨q, _, rfl⟩ := mem_image.mp hp
    exact q.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Rich.populations (h : B.Rich G) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, ∀ᶠ n : ℕ in atTop, ∃ T : Finset B.Node,
      c * (n : ℝ)^2 ≤ T.card ∧ ∀ p ∈ T, p.val ∈ box (0,0) n ∧
        B.chosen D p ∧ ¬ B.bad G j p := by
  obtain ⟨c, hc, hm⟩ := h.density
  have he : 0 < c/4 := by positivity
  refine ⟨c/4, he, ?_⟩
  filter_upwards [h.sparse, (tendsto_order.mp dyad_zero).2 _ he] with j hj hj'
  obtain ⟨d, hd, hs⟩ := hj
  let A := observed S.plane B.root D.markedCells
  let E := B.bad G j
  filter_upwards [RectMean.votes_near hm.1 he, RectMean.votes_near hs.1 he] with n hn hn'
  let V := votes (fun p => A p ∧ ¬ E p) n n
  have hv (p) (hp : p ∈ V) : S.active (S.atIndex B.root p) :=
    (mem_votes.mp hp).2.1.mono fun _ hr => hr.1
  obtain ⟨T, ht, hT⟩ := nodes_of_finite (B := B) V hv
  refine ⟨T, ?_, ?_⟩
  · rw [ht]
    apply le_trans _ (votes_sub A E n)
    apply le_trans _ (sub_le_sub hn.1 hn'.2)
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self d]) (sq_nonneg _)
  · intro p hp
    obtain ⟨hp', hA, hE⟩ := mem_votes.mp (hT p hp)
    exact ⟨corner_subset n hp', (B.observed_at D.chosen p).mp hA, hE⟩
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteDensity
section SourceSweepTypical
open Filter Topology Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Τ := ℕ × ℕ × Index
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def typical (K : ℕ) : Filter Τ where
  sets := {s | ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop, ∀ᶠ R in U,
    (((box 0 (K*R)).filter (fun q => (T,R,q) ∉ s)).card : ℝ) < ε * (R:ℝ)^2}
  univ_sets := by
    intro ε hε
    refine .of_forall fun T => ?_
    filter_upwards [(eventually_gt_atTop 0).filter_mono U_le] with R hR
    simp only [Set.mem_univ, not_true_eq_false, filter_false, card_empty, Nat.cast_zero]
    positivity
  sets_of_superset := by
    intro s t hs hst ε hε
    filter_upwards [hs ε hε] with T ht
    filter_upwards [ht] with R hR
    apply lt_of_le_of_lt _ hR
    exact Nat.cast_le.mpr (card_le_card (monotone_filter_right _ fun _ _ ht => fun hs' => ht (hst hs')))
  inter_sets := by
    intro s t hs ht ε hε
    filter_upwards [hs _ (half_pos hε), ht _ (half_pos hε)] with T hs' ht'
    filter_upwards [hs',ht'] with R a b
    let B := box 0 (K*R)
    refine lt_of_le_of_lt (b := (((B.filter (fun q => (T,R,q) ∉ s)).card +
      (B.filter (fun q => (T,R,q) ∉ t)).card : ℕ) : ℝ)) ?_ ?_
    · apply Nat.cast_le.mpr
      refine le_trans (card_le_card ?_) (card_union_le _ _)
      intro q hq
      simp only [mem_filter, Set.mem_inter_iff, mem_union] at hq ⊢
      tauto
    rw [Nat.cast_add]
    linarith
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem eventually_typical {K : ℕ} {P : Τ → Prop} :
    (∀ᶠ x in typical K, P x) ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop, ∀ᶠ R in U,
    (((box 0 (K*R)).filter (fun q => ¬ P (T,R,q))).card : ℝ) < ε * (R:ℝ)^2 := Iff.rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem typical_global (K : ℕ) : Tendsto (fun x : Τ => x.2.1) (typical K) U := by
  refine tendsto_def.mpr fun s hs => eventually_typical.mpr fun ε hε => ?_
  refine .of_forall fun _ => ?_
  filter_upwards [hs,(eventually_gt_atTop 0).filter_mono U_le] with R hr hR
  simp only [hr, not_true_eq_false, filter_false, card_empty, Nat.cast_zero]
  positivity
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem typical_local (K : ℕ) : Tendsto (fun x : Τ => x.1) (typical K) atTop := by
  refine tendsto_def.mpr fun s hs => eventually_typical.mpr fun ε hε => ?_
  filter_upwards [hs] with T ht
  filter_upwards [(eventually_gt_atTop 0).filter_mono U_le] with R hR
  simp only [ht, not_true_eq_false, filter_false, card_empty, Nat.cast_zero]
  positivity
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem typical_center (K : ℕ) :
    ∀ᶠ x in typical K, x.2.2 ∈ box 0 (K*x.2.1) := by
  refine eventually_typical.mpr fun ε hε => .of_forall fun T => ?_
  filter_upwards [(eventually_gt_atTop 0).filter_mono U_le] with R hR
  apply lt_of_le_of_lt (b := 0)
  · apply Nat.cast_nonpos.mpr
    apply card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    simp only [Finset.mem_filter] at hq
    exact hq.2 hq.1
  positivity
end OrchardTriple.FiniteRank
end
end SourceSweepTypical
section SourceFiniteStrip
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def l1 (p : ℝ × ℝ) : ℝ := |p.1| + |p.2|
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def dot (p q : ℝ × ℝ) : ℝ := p.1*q.1 + p.2*q.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def det (p q : ℝ × ℝ) : ℝ := p.1*q.2 - p.2*q.1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def frameMap (p q : ℝ × ℝ) : ℝ × ℝ := (dot p q, det p q)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem l1_nonneg (p : ℝ × ℝ) : 0 ≤ l1 p := add_nonneg (abs_nonneg _) (abs_nonneg _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem l1_eq (p : ℝ × ℝ) : gap (0,0) p = l1 p := by simp [l1, gap]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem l1_sub (p q : ℝ × ℝ) : l1 (q-p) = gap p q := rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem l1_x (p : ℝ × ℝ) : |p.1| ≤ l1 p := le_add_of_nonneg_right (abs_nonneg _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem l1_y (p : ℝ × ℝ) : |p.2| ≤ l1 p := le_add_of_nonneg_left (abs_nonneg _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem l1_scale (r : ℝ) (p : ℝ × ℝ) : l1 (r • p) = |r| * l1 p := by
  simp only [l1, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, mul_add]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem l1_add (p q : ℝ × ℝ) : l1 (p+q) ≤ l1 p + l1 q := by
  simp only [l1, Prod.fst_add, Prod.snd_add]
  linarith only [abs_add_le p.1 q.1, abs_add_le p.2 q.2]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem dot_bound (p q : ℝ × ℝ) : |dot p q| ≤ l1 p * l1 q := by
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, l1, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (l1_x _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (l1_y _) (abs_nonneg _))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem det_bound (p q : ℝ × ℝ) : |det p q| ≤ l1 p * l1 q := by
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, l1, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (l1_y _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (l1_x _) (abs_nonneg _))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem frame_sub (p x y : ℝ × ℝ) : frameMap p (x-y) = frameMap p x - frameMap p y := by
  ext <;> simp [frameMap, dot, det] <;> ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem frame_lower (p x : ℝ × ℝ) :
    l1 p * l1 x ≤ 2 * l1 (frameMap p x) := by
  let c := p.1^2+p.2^2
  let u := dot p x
  let v := det p x
  have hc : 0 ≤ c := by unfold c; positivity
  have he : (l1 p)^2 ≤ 2*c := by
    have hh := sq_nonneg (|p.1|-|p.2|)
    unfold l1 c
    nlinarith only [hh, sq_abs p.1, sq_abs p.2]
  have hx : c*|x.1| ≤ |p.1| * |u| + |p.2| * |v| := by
    rw [← abs_of_nonneg hc, ← abs_mul, ← abs_mul, ← abs_mul,
      show c*x.1 = p.1*u - p.2*v by unfold c u v dot det; ring]
    exact abs_sub _ _
  have hy : c*|x.2| ≤ |p.2| * |u| + |p.1| * |v| := by
    rw [← abs_of_nonneg hc, ← abs_mul, ← abs_mul, ← abs_mul,
      show c*x.2 = p.2*u + p.1*v by unfold c u v dot det; ring]
    exact abs_add_le _ _
  have hf : c * l1 x ≤ l1 p * l1 (frameMap p x) := by
    change c*(|x.1|+|x.2|) ≤ (|p.1|+|p.2|)*(|u|+|v|)
    linarith only [hx, hy]
  rcases (l1_nonneg p).eq_or_lt with hp | hp
  · rw [← hp, zero_mul]
    exact mul_nonneg (by norm_num) (l1_nonneg _)
  · apply le_of_mul_le_mul_left _ hp
    linarith only [hf, mul_le_mul_of_nonneg_right he (l1_nonneg x)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem frame_gap (p o x y : ℝ × ℝ) :
    l1 p * gap x y ≤ 2 * gap (frameMap p (x-o)) (frameMap p (y-o)) := by
  rw [← l1_sub, ← l1_sub, ← frame_sub, sub_sub_sub_cancel_right]
  exact frame_lower p _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def stripCode (h : ℝ) (p o x : ℝ × ℝ) : Index := cell h (frameMap p (x-o))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem code_close {h : ℝ} (hh : 0 < h) {p o x y : ℝ × ℝ}
    (he : stripCode h p o x = stripCode h p o y) :
    l1 p * gap x y < 4*h := by
  apply (frame_gap p o x y).trans_lt
  have hc := cell_gap hh (p := frameMap p (x-o)) (q := frameMap p (y-o)) he
  linarith
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def stripRange (h A u : ℝ) : Finset ℤ := Icc (- (⌈A*u/h⌉₊ : ℤ)) (⌈A*u/h⌉₊ : ℤ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem stripRange_mem {h A u x : ℝ} (hh : 0 < h) (hx : |x| ≤ A*u) :
    ⌊x/h⌋ ∈ stripRange h A u := by
  let c := ⌈A*u/h⌉₊
  have hc : |x/h| ≤ (c : ℝ) := by
    rw [abs_div, abs_of_pos hh]
    exact (div_le_div_of_nonneg_right hx hh.le).trans (Nat.le_ceil _)
  obtain ⟨hl,hu⟩ := abs_le.mp hc
  rw [stripRange, mem_Icc]
  constructor
  · apply Int.le_floor.mpr
    push_cast
    exact hl
  · have hb := (Int.floor_le (x/h)).trans hu
    exact_mod_cast hb
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem stripRange_card {h A u : ℝ} (hh : 0 < h) (hA : 0 ≤ A) (hu : 1 ≤ u) :
    ((stripRange h A u).card : ℝ) ≤ (2*A/h+3)*u := by
  have he : (stripRange h A u).card = 2*⌈A*u/h⌉₊+1 := by
    rw [stripRange, Int.card_Icc]
    omega
  rw [he]
  push_cast
  have hc := Nat.ceil_lt_add_one (show 0 ≤ A*u/h from div_nonneg
    (mul_nonneg hA (zero_le_one.trans hu)) hh.le)
  simp only [div_eq_mul_inv] at hc ⊢
  linarith only [hc, hu]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def stripCells (h K ε r : ℝ) : Finset Index :=
  stripRange h (K * (2*(2*K+4))) r ×ˢ stripRange h (8*K) (ε*r)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def stripConstant (h K : ℝ) : ℝ :=
  (2*(K * (2*(2*K+4)))/h+3) * (2*(8*K)/h+3)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem stripCells_card {h K ε r : ℝ} (hh : 0 < h) (hK : 0 ≤ K) (hr : 1 ≤ r)
    (he : 1 ≤ ε*r) :
    ((stripCells h K ε r).card : ℝ) ≤ stripConstant h K * ε * r^2 := by
  rw [stripCells, card_product, Nat.cast_mul]
  have hr' := zero_le_one.trans hr
  apply (mul_le_mul (stripRange_card hh (A := K * (2*(2*K+4))) (by positivity) hr)
    (stripRange_card hh (A := 8*K) (by positivity) he) (Nat.cast_nonneg _) (by positivity)).trans
  exact le_of_eq (by unfold stripConstant; ring)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def FollowsRay (o v x : ℝ × ℝ) (t ε : ℝ) : Prop :=
  l1 (x-o-t • v) ≤ 2*ε*t
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem followsRay_of_slope {o v x : ℝ × ℝ} {t ε : ℝ} (ht : 0 < t)
    (hx : |(x.1-o.1)/t - v.1| ≤ ε) (hy : |(x.2-o.2)/t - v.2| ≤ ε) :
    FollowsRay o v x t ε := by
  have he (a b : ℝ) (h : |a/t-b| ≤ ε) : |a - t*b| ≤ ε*t := by
    have hh := mul_le_mul_of_nonneg_right h ht.le
    have he : |a/t-b| * t = |a-t*b| := by
      rw [← show |(a/t-b)*t| = |a/t-b| * t by rw [abs_mul, abs_of_pos ht],
        sub_mul, div_mul_cancel₀ _ ht.ne', mul_comm b t]
    rw [he] at hh
    exact hh
  simp only [FollowsRay, l1, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linarith only [he _ _ hx, he _ _ hy]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem FollowsRay.travel {o v x : ℝ × ℝ} {t ε K r : ℝ} (h : FollowsRay o v x t ε)
    (hv : l1 v ≤ K) (ht : 0 ≤ t) (htr : t ≤ 2*r) (he : ε ≤ 1) :
    gap o x ≤ (2*K+4)*r := by
  have hK := (l1_nonneg v).trans hv
  have hh := l1_add (x-o-t • v) (t • v)
  rw [sub_add_cancel, l1_scale, abs_of_nonneg ht, l1_sub] at hh
  unfold FollowsRay at h
  linarith only [h, hh, htr, mul_le_mul_of_nonneg_right he ht,
    mul_le_mul_of_nonneg_left hv ht, mul_le_mul_of_nonneg_right htr hK]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem det_sub (u x y : ℝ × ℝ) : det u (x-y) = det u x - det u y := by
  simp [det]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem det_scale (u v : ℝ × ℝ) (s : ℝ) : det u (s • v) = s * det u v := by
  simp [det]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem det_self (u : ℝ × ℝ) : det u u = 0 := by unfold det; ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem paired_strip {o u v x y : ℝ × ℝ} {s t ε K r h : ℝ} (hh : 0 < h)
    (hu : l1 u ≤ K) (hv : l1 v ≤ K) (hp : det u v = 0)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hsr : s ≤ 2*r) (htr : t ≤ 2*r)
    (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hx : FollowsRay o u x s ε) (hy : FollowsRay o v y t ε) :
    stripCode h u x y ∈ stripCells h K ε r := by
  have hK := (l1_nonneg u).trans hu
  have h₁ := hx.travel hu hs hsr he'
  have h₂ := hy.travel hv ht htr he'
  rw [stripCode, stripCells, cell, frameMap, mem_product]
  constructor
  · apply stripRange_mem hh
    have hb : gap x y ≤ 2*(2*K+4)*r := by
      rw [gap_comm] at h₁
      linarith only [h₁, h₂, gap_triangle x o y]
    apply (dot_bound _ _).trans
    rw [l1_sub, mul_assoc K _ r]
    exact mul_le_mul hu (by linarith) (gap_nonneg _ _) hK
  · apply stripRange_mem hh
    have heq : det u (y-x) = det u (y-o-t • v) - det u (x-o-s • u) := by
      simp only [det_sub, det_scale, hp, det_self, mul_zero, sub_zero, sub_sub_sub_cancel_right]
    rw [heq]
    apply (abs_sub _ _).trans
    have ha := (det_bound u _).trans (mul_le_mul hu hy (l1_nonneg _) hK)
    have hb := (det_bound u _).trans (mul_le_mul hu hx (l1_nonneg _) hK)
    have hc := mul_le_mul_of_nonneg_left hsr (show 0 ≤ K*ε by positivity)
    have hd := mul_le_mul_of_nonneg_left htr (show 0 ≤ K*ε by positivity)
    linarith only [ha, hb, hc, hd]
end OrchardTriple.FiniteRank
end
end SourceFiniteStrip
section SourceFiniteParallel
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted.Routing
variable {L a δ : ℝ} {S : Patches L a δ} {B : Rooted S} {D : S.Data} (R : B.Routing)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Trial (B : Rooted S) := B.Node × ℕ × ℕ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def trialA (i : Fin 3) (t : Trial B) : B.Node := R.point (t.1,i) t.2.1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def trialB (j : Fin 3) (t : Trial B) : B.Node := R.point (t.1,j) t.2.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def width (L a : ℝ) : ℝ := sep L a ^ 2 / (8*L)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem width_pos (S : Patches L a δ) : 0 < width L a := by
  have hs := (S.patch 0).sep_pos
  have hl := (S.patch 0).L_pos
  unfold width
  positivity
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def trialCode (D : S.Data) (i j : Fin 3) (t : Trial B) : Index × Index :=
  ((R.trialA i t).val,
    stripCode (width L a) (B.velocity D (B.atRole t.1 i))
      (B.u (R.trialA i t)) (B.u (R.trialB j t)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem trialA_label (i : Fin 3) (t : Trial B) :
    B.atRole (R.trialA i t) i = B.atRole t.1 i := R.point_label (t.1,i) _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem trialB_label (j : Fin 3) (t : Trial B) :
    B.atRole (R.trialB j t) j = B.atRole t.1 j := R.point_label (t.1,j) _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include R in
theorem strip_injective (h : B.Good D) (l : B.Carrier) (o : ℝ × ℝ)
    {p q : B.Node} (he : stripCode (width L a) (B.velocity D l) o (B.u p) =
      stripCode (width L a) (B.velocity D l) o (B.u q)) : p = q := by
  by_contra hp
  have hh := code_close (width_pos S) he
  have hv : sep L a ≤ L * l1 (B.velocity D l) := R.velocity_lower h _
  have hs := (S.patch 0).sep_pos
  have hL := (S.patch 0).L_pos
  have hu := mul_le_mul hv (B.separated hp) hs.le (hs.le.trans hv)
  have he' : L * (4 * width L a) = sep L a ^ 2 / 2 := by
    unfold width
    field_simp
    ring
  have hx := mul_lt_mul_of_pos_left hh hL
  rw [he'] at hx
  linarith only [hx, hu, sq_nonneg (sep L a)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem trial_collision (h : B.Good D) {i j : Fin 3} {t u : Trial B}
    (he : R.trialCode D i j t = R.trialCode D i j u) :
    R.trialA i t = R.trialA i u ∧ R.trialB j t = R.trialB j u := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have hA : R.trialA i t = R.trialA i u := Subtype.ext h₁
  refine ⟨hA, ?_⟩
  rw [← R.trialA_label i t, hA, R.trialA_label] at h₂
  exact R.strip_injective h _ _ h₂
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem trial_src_inj (h : B.Good D) {i j : Fin 3} {t u : Trial B}
    (he : R.trialCode D i j t = R.trialCode D i j u) (hs : t.1 = u.1) : t = u := by
  obtain ⟨hA,hB⟩ := R.trial_collision h he
  unfold trialA at hA
  unfold trialB at hB
  rw [hs] at hA hB
  have ha := R.site_injective (u.1,i) hA
  have hb := R.site_injective (u.1,j) hB
  exact Prod.ext hs (Prod.ext (Int.ofNat_inj.mp ha) (Int.ofNat_inj.mp hb))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem trial_cap (h : B.Good D) {i j : Fin 3} (hij : i ≠ j) (Z : Finset (Trial B))
    (he : ∀ t ∈ Z, ∀ u ∈ Z, R.trialCode D i j t = R.trialCode D i j u) :
    Z.card ≤ 2 := by
  rcases Z.eq_empty_or_nonempty with hZ | ⟨t, ht⟩
  · simp [hZ]
  have hi : Set.InjOn Prod.fst (Z : Set (Trial B)) :=
    fun _ hu _ hv => R.trial_src_inj h (he _ hu _ hv)
  rw [← card_image_of_injOn hi]
  apply B.pair_cap (l := B.atRole t.1 i) (k := B.atRole t.1 j) ((B.role_inj _).ne hij)
  intro p hp
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
  obtain ⟨ha,hb⟩ := R.trial_collision h (he u hu t ht)
  refine ⟨⟨i, ?_⟩, ⟨j, ?_⟩⟩
  · rw [← R.trialA_label i u, ha, R.trialA_label]
  · rw [← R.trialB_label j u, hb, R.trialB_label]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def speedBound (L δ : ℝ) := 1 / Patches.threshold L δ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem speed_pos (S : Patches L a δ) : 0 < speedBound L δ :=
  div_pos zero_lt_one S.threshold_pos
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem chosen_speed (h : B.Good D) {p : B.Node} (hp : B.chosen D p) (i : Fin 3) :
    l1 (B.velocity D (B.atRole p i)) ≤ speedBound L δ := by
  have hh := h.live_bound (h.chosen_live hp i)
  unfold velocity l1 speedBound
  linarith only [hh]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem precise_step {G : Schedule D.tests} (h : B.Good D) {p : B.Node}
    {d k : ℕ} (hg : ¬B.bad G d p) (hk : G.start d ≤ k) (hk' : 0 < k) (i : Fin 3) :
    FollowsRay (B.u p) (B.velocity D (B.atRole p i)) (B.u (R.point (p,i) k)) k (dyad d) := by
  have hh := B.accurate G h R (i := (p,i)) hg hk
  apply followsRay_of_slope (by positivity)
  · simpa only [slopeAt, Int.cast_natCast, atStep, Rooted.velocity, Rooted.atRole] using hh.xp
  · simpa only [slopeAt, Int.cast_natCast, atStep, Rooted.velocity, Rooted.atRole] using hh.yp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def margin (L a δ : ℝ) (r : ℕ) :=
  ⌈((2*speedBound L δ+4)*r + 4*mesh L a)/mesh L a⌉₊
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem near_cell {p q : B.Node} {n r : ℕ} (hp : p.val ∈ box (0,0) n)
    (hq : gap (B.u p) (B.u q) ≤ (2*speedBound L δ+4)*r)
    (hn : margin L a δ r ≤ n) : q.val ∈ box (0,0) (2*n) := by
  have h₁ := B.u_cell p
  have h₂ := B.u_cell q
  rw [gap_comm] at h₂
  let h := mesh L a
  have hh : gap (lattice h p) (lattice h q) ≤ (2*speedBound L δ+4)*r + 4*h := by
    have hu := gap_triangle (lattice h p) (B.u p) (lattice h q)
    have hv := gap_triangle (B.u p) (B.u q) (lattice h q)
    change gap (lattice h p) (B.u p) ≤ 2*h at h₁
    change gap (B.u q) (lattice h q) ≤ 2*h at h₂
    linarith only [h₁,h₂,hu,hv,hq]
  have hx : q.val ∈ box p (margin L a δ r) := mem_box_of_gap (mesh_pos S) hh
  exact box_mono (by omega : margin L a δ r+n ≤ 2*n) (mem_box_add hx hp)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def trials (T : Finset B.Node) (r : ℕ) : Finset (Trial B) :=
  T ×ˢ (Ico r (2*r) ×ˢ Ico r (2*r))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem trial_card (T : Finset B.Node) (r : ℕ) :
    (trials T r).card = T.card * r^2 := by
  rw [trials, card_product, card_product, Nat.card_Ico, show 2*r-r = r by omega, sq]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def aligned (D : S.Data) (p : B.Node) (i j : Fin 3) : Prop :=
  det (B.velocity D (B.atRole p i)) (B.velocity D (B.atRole p j)) = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def codeRange (L a δ : ℝ) (d n r : ℕ) : Finset (Index × Index) :=
  box (0,0) (2*n) ×ˢ stripCells (width L a) (speedBound L δ) (dyad d) r
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem code_mem {G : Schedule D.tests} (h : B.Good D) {i j : Fin 3} {T : Finset B.Node}
    {d n r : ℕ} (ht : ∀ p ∈ T, p.val ∈ box (0,0) n ∧ B.chosen D p ∧
      ¬ B.bad G d p ∧ aligned D p i j)
    (hr : G.start d ≤ r) (hr' : 0 < r) (hn : margin L a δ r ≤ n) :
    ∀ t ∈ trials T r, R.trialCode D i j t ∈ codeRange L a δ d n r := by
  rintro ⟨p,s,t⟩ hst
  obtain ⟨hp,hs,hs',ht',ht''⟩ :
      p ∈ T ∧ r ≤ s ∧ s < 2*r ∧ r ≤ t ∧ t < 2*r := by
    simp only [trials, mem_product, mem_Ico] at hst
    exact ⟨hst.1,hst.2.1.1,hst.2.1.2,hst.2.2.1,hst.2.2.2⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ht p hp
  have hx := R.precise_step h h₃ (hr.trans hs) (hr'.trans_le hs) i
  have hy := R.precise_step h h₃ (hr.trans ht') (hr'.trans_le ht') j
  have hs'R : (s : ℝ) ≤ 2*r := by exact_mod_cast hs'.le
  have ht'R : (t : ℝ) ≤ 2*r := by exact_mod_cast ht''.le
  have hu := chosen_speed h h₂ i
  have hv := chosen_speed h h₂ j
  rw [codeRange, mem_product]
  exact ⟨near_cell h₁ (hx.travel hu (Nat.cast_nonneg _) hs'R (dyad_le_one _)) hn,
    paired_strip (width_pos S) hu hv h₄ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hs'R ht'R
      (dyad_pos _).le (dyad_le_one _) hx hy⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def countFactor (L a δ : ℝ) : ℝ := stripConstant (width L a) (speedBound L δ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem code_size (S : Patches L a δ) {d n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (he : 1 ≤ dyad d * r) :
    ((codeRange L a δ d n r).card : ℝ) ≤
      25 * countFactor L a δ * dyad d * (n : ℝ)^2 * (r : ℝ)^2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hb : ((box (0,0) (2*n)).card : ℝ) ≤ 25*(n : ℝ)^2 := by
    rw [card_box]
    push_cast
    calc
      _ ≤ (5 * (n : ℝ))^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by ring
  have hs := stripCells_card (width_pos S) (speed_pos S).le hr' he
  rw [codeRange, card_product, Nat.cast_mul]
  apply (mul_le_mul hb hs (Nat.cast_nonneg _) (by positivity)).trans
  exact le_of_eq (by unfold countFactor; ring)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem aligned_card {G : Schedule D.tests} (h : B.Good D) {i j : Fin 3} (hij : i ≠ j)
    {T : Finset B.Node} {d n r : ℕ} (ht : ∀ p ∈ T, p.val ∈ box (0,0) n ∧ B.chosen D p ∧
      ¬ B.bad G d p ∧ aligned D p i j)
    (hr : G.start d ≤ r) (hr' : 0 < r) (he : 1 ≤ dyad d * r)
    (hn : margin L a δ r ≤ n) (hn' : 0 < n) :
    (T.card : ℝ) ≤ 50 * countFactor L a δ * dyad d * (n : ℝ)^2 := by
  obtain ⟨R⟩ := h.routing
  have ht' : (trials T r).card ≤ 2 * (codeRange L a δ d n r).card := by
    apply card_le_mul_card_image_of_maps_to (R.code_mem h ht hr hr' hn)
    intro x _
    apply R.trial_cap h hij
    intro t ht u hu
    exact (mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm
  rw [trial_card] at ht'
  have hcast : (T.card : ℝ)*(r : ℝ)^2 ≤ 2*((codeRange L a δ d n r).card : ℝ) :=
    by exact_mod_cast ht'
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (r : ℝ)^2)
  linarith only [hcast, code_size S hn' hr' he]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem parallel_card {G : Schedule D.tests} (h : B.Good D) {T : Finset B.Node} {d n r : ℕ}
    (ht : ∀ p ∈ T, p.val ∈ box (0,0) n ∧ B.chosen D p ∧ ¬ B.bad G d p)
    (ha : ∀ p ∈ T, ∃ i j : Fin 3, i ≠ j ∧ aligned D p i j)
    (hr : G.start d ≤ r) (hr' : 0 < r) (he : 1 ≤ dyad d * r)
    (hn : margin L a δ r ≤ n) (hn' : 0 < n) :
    (T.card : ℝ) ≤ 450 * countFactor L a δ * dyad d * (n : ℝ)^2 := by
  let F := fun s : Fin 3 × Fin 3 => T.filter (fun p => s.1 ≠ s.2 ∧ aligned D p s.1 s.2)
  have hc : T ⊆ univ.biUnion F := by
    intro p hp
    obtain ⟨i,j,hij,hh⟩ := ha p hp
    exact mem_biUnion.mpr ⟨(i,j),mem_univ _, mem_filter.mpr ⟨hp,hij,hh⟩⟩
  have hc' : (T.card : ℝ) ≤ ∑ s, ((F s).card : ℝ) := by
    exact_mod_cast (card_le_card hc).trans card_biUnion_le
  have hf (s : Fin 3 × Fin 3) : ((F s).card : ℝ) ≤
      50 * countFactor L a δ * dyad d * (n : ℝ)^2 := by
    rcases (F s).eq_empty_or_nonempty with h' | ⟨p,hp⟩
    · have h₁ := width_pos S
      have h₂ := speed_pos S
      have h₃ := dyad_pos d
      rw [h', card_empty, Nat.cast_zero]
      unfold countFactor stripConstant
      positivity
    · have hij : s.1 ≠ s.2 := (mem_filter.mp hp).2.1
      apply aligned_card h hij _ hr hr' he hn hn'
      intro q hq
      obtain ⟨hq',_,hal⟩ := mem_filter.mp hq
      obtain ⟨h₁,h₂,h₃⟩ := ht q hq'
      exact ⟨h₁,h₂,h₃,hal⟩
  apply hc'.trans
  apply (sum_le_sum (s := univ) (fun s _ => hf s)).trans
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem transverse_exists {G : Schedule D.tests} (h : B.Rich G) :
    ∃ p : B.Node, B.chosen D p ∧ ∀ i j : Fin 3, i ≠ j → ¬ aligned D p i j := by
  obtain ⟨c,hc,hp⟩ := h.populations
  have hd := dyad_zero.const_mul (450 * countFactor L a δ)
  rw [mul_zero] at hd
  obtain ⟨d,hpop,hsmall⟩ := (hp.and ((tendsto_order.mp hd).2 _ hc)).exists
  obtain ⟨r, hr, hr', hr''⟩ := ((eventually_ge_atTop (G.start d)).and
    ((eventually_gt_atTop 0).and
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (dyad_pos d)).eventually
        (eventually_ge_atTop 1)))).exists
  obtain ⟨n, ⟨T,ht,ht'⟩, hn, hn'⟩ := (hpop.and
    ((eventually_ge_atTop (margin L a δ r)).and (eventually_gt_atTop 0))).exists
  by_contra! h'
  have hh (p) (hp : p ∈ T) := h' p (ht' p hp).2.1
  have hb := parallel_card h.good ht' hh hr hr' hr'' hn hn'
  exact hsmall.not_ge (le_of_mul_le_mul_right (ht.trans hb) (by positivity : 0 < (n : ℝ)^2))
end Rooted.Routing
end OrchardTriple.FiniteRank
end
end SourceFiniteParallel
end
section
section SourceFinitePhysical
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def indexReal (p : Index) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem indexReal_add (p q : Index) : indexReal (p+q) = indexReal p + indexReal q := by
  ext <;> simp [indexReal]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem indexReal_sub (p q : Index) : indexReal (p-q) = indexReal p - indexReal q := by
  ext <;> simp [indexReal]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem indexReal_zero : indexReal (0,0) = (0,0) := by simp [indexReal]
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} (B : Rooted S) (D : S.Data)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def cells (f : B.Node → ℝ) (p : Index) : ℝ :=
  if h : S.active (S.atIndex B.root p) then f ⟨p,h⟩ else 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
@[simp] theorem cells_node (f : B.Node → ℝ) (p : B.Node) : B.cells f p.val = f p := by
  rw [cells, dif_pos p.2]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Physical where
  good : B.Good D
  A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)
  X : B.Node → ℝ × ℝ
  offset : B.Carrier → ℝ
  blowup : Blowup S B.atRole X B.slope
  incident : ∀ p r, (X p).2 = B.slope (B.atRole p r) * (X p).1 + offset (B.atRole p r)
  origin : Index → ℝ × ℝ
  scale : Index → ℕ → ℝ
  assign : B.Carrier → B.Carrier → Index
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Decoration (d : ℕ) := B.Carrier → Fin d → ℝ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Feature (d : ℕ) := (Fin d → ℝ) × ℝ × ℝ
namespace Physical
variable {B D} (P : B.Physical D)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def tangent (l : B.Carrier) : ℝ × ℝ := P.A ((mesh L a)⁻¹ • B.velocity D l)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def speed (l : B.Carrier) : ℝ := (P.tangent l).1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def hit (i j : B.Carrier) : ℝ × ℝ :=
  let x := (P.offset j - P.offset i)/(B.slope i - B.slope j)
  (x, B.slope i * x + P.offset i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def scaledRank (q : Index) (T : ℕ) (p : Index) : ℝ × ℝ :=
  (T : ℝ)⁻¹ • P.A (indexReal (p-q))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def scaledSite (q : Index) (T : ℕ) (p : B.Node) : ℝ × ℝ :=
  (P.scale q T)⁻¹ • (P.X p - P.origin q)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def scaledHit (q : Index) (T : ℕ) (i j : B.Carrier) : ℝ × ℝ :=
  (P.scale q T)⁻¹ • (P.hit i j - P.origin q)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def scaledOffset (q : Index) (T : ℕ) (l : B.Carrier) : ℝ :=
  (P.offset l + B.slope l * (P.origin q).1 - (P.origin q).2) / P.scale q T
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Accurate (q : Index) (T K : ℕ) (ε : ℝ) : Prop where
  positive : 0 < P.scale q T
  site : ∀ p : B.Node, p.val ∈ box q (K*T) ∨ l1 (P.scaledSite q T p) ≤ K →
    l1 (P.scaledSite q T p - P.scaledRank q T p.val) ≤ ε
  pair : ∀ i j : B.Carrier, B.role i ≠ B.role j →
    P.assign i j ∈ box q (K*T) ∨ l1 (P.scaledHit q T i j) ≤ K →
    l1 (P.scaledHit q T i j - P.scaledRank q T (P.assign i j)) ≤ ε
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Geometry : Prop where
  origin_zero : P.origin (0,0) = (0,0)
  speed_pos : ∀ l, 0 < P.speed l
  motion : ∀ l, P.tangent l = (P.speed l, B.slope l * P.speed l)
  lower : ∃ c : ℝ, 0 < c ∧ ∀ l, c ≤ P.speed l
  upper : ∃ C : ℝ, 0 < C ∧ ∀ l, B.live D l → P.speed l ≤ C
  linear : ∀ t : ℕ, 0 < t →
    Tendsto (fun n => P.scale (0,0) (t*n) / P.scale (0,0) n) atTop (𝓝 (t : ℝ))
  accurate : ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, P.Accurate (0,0) T K ε
variable {d : ℕ} (v : B.Decoration d)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def feature (l : B.Carrier) : Feature d := (v l, B.slope l, P.speed l)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def liveField (r : Fin 3) (f : Feature d → ℝ) : Index → ℝ :=
  B.cells (fun p => if B.live D (B.atRole p r) then f (P.feature v (B.atRole p r)) else 0)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def markedField (f : (Fin 3 → Feature d) → ℝ) : Index → ℝ :=
  B.cells (fun p => if B.chosen D p then f (P.feature v ∘ B.atRole p) else 0)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Generic : Prop where
  bounded : ∃ C : ℝ, 0 < C ∧ ∀ l, ∀ j, |v l j| ≤ C
  flags : ∀ r : Fin 3, ∀ f : Feature d → ℝ, Continuous f →
    ∃ c : ℝ, Homogeneous (P.liveField v r f) c ∧
      ((∀ x, 0 ≤ f x) → ∀ l, B.role l = r → B.live D l → 0 < f (P.feature v l) → 0 < c)
  marks : ∀ f : (Fin 3 → Feature d) → ℝ, Continuous f →
    ∃ c : ℝ, Homogeneous (P.markedField v f) c ∧
      ((∀ x, 0 ≤ f x) → ∀ p, B.chosen D p → 0 < f (P.feature v ∘ B.atRole p) → 0 < c)
end Physical
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFinitePhysical
section SourceSweepRiemann
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Pt := ℝ × ℝ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def segment (n : ℕ) := Icc (-(n : ℤ)) n
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem segment_card (n : ℕ) : (segment n).card = 2*n+1 := by
  rw [segment,Int.card_Icc]
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem segment_sum (n : ℕ) (f : ℤ → ℝ) :
    ∑ i ∈ segment n, f i = ∑ j ∈ range (2*n+1), f (j - (n : ℤ)) := by
  symm
  refine sum_bij (fun j _ => (j:ℤ)-n) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    rw [segment,mem_Icc]
    rw [mem_range] at hj
    omega
  · intro j _ k _ he
    omega
  · intro i hi
    rw [segment,mem_Icc] at hi
    exact ⟨(i+n).toNat,mem_range.mpr (by omega),by omega⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem interval_eq {f : ℝ → ℝ} {a b K : ℝ} (hK : 0 ≤ K) (ha : a ≤ -K) (hb : K ≤ b)
    (hs : ∀ x, K ≤ |x| → f x = 0) :
    (∫ x in a..b, f x) = ∫ x, f x := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  apply hs
  by_contra! h
  obtain ⟨_,_⟩ := abs_lt.mp h
  exact hx (Set.mem_Ioc.mpr ⟨by linarith, by linarith⟩)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem integral_difference {f g : ℝ → ℝ} {K ε : ℝ} (hK : 0 ≤ K)
    (hf : Continuous f) (hg : Continuous g)
    (hs : ∀ x, K ≤ |x| → f x = 0) (ht : ∀ x, K ≤ |x| → g x = 0)
    (he : ∀ x, |f x - g x| ≤ ε) :
    |(∫ x, f x) - (∫ x, g x)| ≤ ε * (2*K) := by
  rw [← interval_eq hK le_rfl le_rfl hs,← interval_eq hK le_rfl le_rfl ht,
    ← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    ← Real.norm_eq_abs]
  simpa only [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity : 0 ≤ 2*K)] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := -K) (b := K)
      (f := fun x => f x - g x) (C := ε) (fun x _ => by rw [Real.norm_eq_abs]; exact he x))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem quadrature (K R : ℕ) (hR : 0 < R) (f : ℝ → ℝ) (hf : Continuous f)
    (hs : ∀ x, (K:ℝ) ≤ |x| → f x = 0)
    {ε : ℝ} (hε : 0 ≤ ε) (he : ∀ x y, |x-y| ≤ (R:ℝ)⁻¹ → |f x - f y| ≤ ε) :
    |(∑ j ∈ segment (K*R), f (j / (R:ℝ))) / R - ∫ x, f x| ≤ (2*K+1:ℝ) * ε := by
  let a := fun j : ℕ => ((j:ℝ) - ↑(K*R : ℕ)) / R
  let n := 2*(K*R)+1
  have ha : a 0 ≤ -(K:ℝ) := by simp [a, neg_div, hR.ne']
  have hb : (K:ℝ) ≤ a n := by
    unfold a n
    rw [le_div_iff₀ (by positivity : 0 < (R:ℝ))]
    push_cast
    linarith [show (0:ℝ) ≤ K * R by positivity]
  have hi := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
    (a := a) (n := n) (fun k _ => hf.intervalIntegrable _ _)
  rw [interval_eq (Nat.cast_nonneg K) ha hb hs] at hi
  rw [segment_sum,← hi,sum_div]
  simp only [Int.cast_sub,Int.cast_natCast]
  change |(∑ j ∈ range n, f (a j) / R) - _| ≤ _
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _j ∈ range n, ε * (R:ℝ)⁻¹)
  · refine sum_le_sum fun j _ => ?_
    have hj : a (j+1) - a j = (R:ℝ)⁻¹ := by unfold a; push_cast; ring
    have hab : a j ≤ a (j+1) := sub_nonneg.mp (hj.symm ▸ inv_nonneg.mpr (Nat.cast_nonneg _))
    have hc : f (a j) / R = ∫ _x in a j..a (j+1), f (a j) := by
      rw [intervalIntegral.integral_const, hj,smul_eq_mul,div_eq_mul_inv,mul_comm]
    rw [hc,← intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
      ← Real.norm_eq_abs]
    have hb' : |a (j+1)-a j| = (R:ℝ)⁻¹ := by rw [abs_of_nonneg (sub_nonneg.mpr hab),hj]
    conv_rhs => rw [← hb']
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    rw [Real.norm_eq_abs]
    apply he
    rw [abs_of_nonpos (sub_nonpos.mpr hx.1.le),← hj]
    linarith [hx.2]
  · rw [sum_const,card_range,nsmul_eq_mul,mul_comm ε,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hε
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity : 0 < (R:ℝ))]
    unfold n
    push_cast
    linarith [show (1:ℝ) ≤ R by exact_mod_cast hR]
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepRiemann
section SourceSweepSquare
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Off {E : Type*} [Norm E] (f : E → ℝ) (K : ℝ) : Prop := ∀ x, K ≤ ‖x‖ → f x = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Off.compact {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {f : E → ℝ} {K : ℝ} (h : Off f K) : HasCompactSupport f := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) K)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h' => hx (h x h'.le)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Off.bound {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {f : E → ℝ} {K : ℝ} (h : Off f K) (hf : Continuous f) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, |f x| ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:E) K).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun x => ?_⟩
  rcases le_total ‖x‖ K with hx|hx
  · rw [← Real.norm_eq_abs]
    exact (hB x (by rwa [Metric.mem_closedBall,dist_zero_right])).trans (le_max_right _ _)
  rw [h x hx,abs_zero]
  exact zero_le_one.trans (le_max_left _ _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem inv_nat : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Off.small {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {f : E → ℝ} {K ε : ℝ} (h : Off f K) (hf : Continuous f) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x y, dist x y ≤ (n:ℝ)⁻¹ → |f x - f y| ≤ ε := by
  obtain ⟨η,hη,hη'⟩ := Metric.uniformContinuous_iff.mp
    (h.compact.uniformContinuous_of_continuous hf) ε he
  filter_upwards [inv_nat.eventually (gt_mem_nhds hη)] with n hn
  intro x y hxy
  rw [← Real.dist_eq]
  exact (hη' (hxy.trans_lt hn)).le
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Off.slice {f : Pt → ℝ} {K : ℝ} (h : Off f K) (x y : ℝ) (hy : K ≤ |y|) :
    f (x,y) = 0 := by
  apply h
  rw [Prod.norm_def]
  exact le_max_of_le_right (Real.norm_eq_abs y ▸ hy)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sum_error {α : Type*} (S : Finset α) (f g : α → ℝ) (M : ℝ)
    (h : ∀ i ∈ S, |f i - g i| ≤ M) :
    |(∑ i ∈ S, f i) - ∑ i ∈ S, g i| ≤ (S.card:ℝ) * M := by
  rw [← sum_sub_distrib,← nsmul_eq_mul,← sum_const]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem square_bound (K R : ℕ) (hR : 0 < R) (f : Pt → ℝ) (hf : Continuous f)
    (hs : Off f K) {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ x y, dist x y ≤ (R:ℝ)⁻¹ → |f x - f y| ≤ ε) :
    |(∑ i ∈ box 0 (K*R), f ((R:ℝ)⁻¹ • indexReal i)) / (R:ℝ)^2 - ∫ x, f x| ≤
      (2*K+1:ℝ)^2 * ε + (2*K+1:ℝ) * (ε * (2*K)) := by
  let g (x : ℝ) := ∫ y, f (x,y)
  have hc (x : ℝ) : Continuous (fun y => f (x,y)) := hf.comp (continuous_const.prodMk continuous_id)
  have hm {x z b : ℝ} (hb : ∀ y, |f (x,y) - f (z,y)| ≤ b) :
      |g x - g z| ≤ b * (2*K) :=
    integral_difference (Nat.cast_nonneg K) (hc x) (hc z) (hs.slice x) (hs.slice z) hb
  have hg : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr fun η hη => ?_
    let b := η / (2*K+1)
    have hb : 0 < b := by unfold b; positivity
    obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
      (hs.compact.uniformContinuous_of_continuous hf) b hb
    refine ⟨δ,hδ,fun z hz => ?_⟩
    rw [Real.dist_eq]
    apply lt_of_le_of_lt (hm (b := b) ?_)
    · have h : b * (2*K+1) = η := div_mul_cancel₀ _ (by positivity)
      linarith
    intro y
    rw [← Real.dist_eq]
    exact (hd (by simpa only [Prod.dist_eq, dist_self, max_lt_iff] using And.intro hz hδ)).le
  have hg' (x : ℝ) (hx : (K:ℝ) ≤ |x|) : g x = 0 := by
    have hh (y : ℝ) : f (x,y) = 0 := hs _ (by
      rw [Prod.norm_def]; exact le_max_of_le_left (Real.norm_eq_abs x ▸ hx))
    simp [g, hh]
  have hg'' (x z : ℝ) (hx : |x-z| ≤ (R:ℝ)⁻¹) : |g x - g z| ≤ ε * (2*K) := by
    apply hm
    intro y
    exact he _ _ (by rw [Prod.dist_eq, max_le_iff,dist_self,Real.dist_eq]; exact ⟨hx,by positivity⟩)
  have ht := quadrature K R hR g hg hg' (by positivity) hg''
  have hu : (∫ x, f x) = ∫ x, g x :=
    integral_prod f (hf.integrable_of_hasCompactSupport hs.compact)
  rw [hu]
  apply le_trans (abs_sub_le _ _ _)
  refine add_le_add ?_ ht
  let S := segment (K*R)
  have hbox : box 0 (K*R) = S ×ˢ S := by simp [S,box,segment]
  rw [hbox,sum_product, sq (R:ℝ), ← div_div,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (R:ℝ))]
  rw [sum_div]
  refine (div_le_div_of_nonneg_right (sum_error S _ _ ((2*K+1:ℝ)*ε) ?_) (Nat.cast_nonneg _)).trans ?_
  · intro j _
    have hj := quadrature K R hR _ (hc (j / (R:ℝ))) (hs.slice _) hε
      (fun x y h => he _ _ (by rw [Prod.dist_eq,max_le_iff,dist_self,Real.dist_eq]; exact ⟨by positivity,h⟩))
    simpa only [g,indexReal,Prod.smul_mk,smul_eq_mul,div_eq_inv_mul,S] using hj
  · rw [div_le_iff₀ (by positivity : 0 < (R:ℝ))]
    have h : (S.card:ℝ) ≤ (2*K+1:ℝ)*R := by
      unfold S
      rw [segment_card]
      push_cast
      linarith [show (1:ℝ) ≤ R by exact_mod_cast hR]
    exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2*K+1:ℝ)*ε)).trans_eq (by ring)
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ} {a : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem close_limit (hg : Tendsto g F (𝓝 a)) (C : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in F, |f i - g i| ≤ C * ε) :
    Tendsto f F (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let t := (ε/2)/(|C|+1)
  have ht : 0 < t := by unfold t; positivity
  filter_upwards [h t ht, Metric.tendsto_nhds.mp hg _ (half_pos hε)] with i hi hi'
  rw [Real.dist_eq]
  rw [Real.dist_eq] at hi'
  have he : (|C|+1)*t = ε/2 := mul_div_cancel₀ _ (by positivity)
  have hm := mul_le_mul_of_nonneg_right (le_abs_self C) ht.le
  linarith only [abs_sub_le (f i) (g i) a,hi,hi',he,hm,ht]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem to_limit (C : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in F, |f i - a| ≤ C * ε) :
    Tendsto f F (𝓝 a) := close_limit tendsto_const_nhds C h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem to_zero (C : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in F, |f i| ≤ C * ε) :
    Tendsto f F (𝓝 0) := by
  apply to_limit C
  simpa only [sub_zero] using h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem quadrature_limit (K : ℕ) {φ : ℝ → ℝ} (hf : Continuous φ) (hs : Off φ K) :
    Tendsto (fun R : ℕ => (∑ j ∈ segment (K*R), φ (j / (R:ℝ))) / R) atTop (𝓝 (∫ x, φ x)) := by
  refine to_limit (2*K+1:ℝ) fun ε hε => ?_
  filter_upwards [eventually_gt_atTop 0,hs.small hf hε] with n hn he
  exact quadrature K n hn φ hf (fun x hx => hs x hx) hε.le
    (fun x y h => he x y (by rwa [Real.dist_eq]))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem square_limit (K : ℕ) {φ : Pt → ℝ} (hf : Continuous φ) (hs : Off φ K) :
    Tendsto (fun R : ℕ => (∑ i ∈ box 0 (K*R), φ ((R:ℝ)⁻¹ • indexReal i)) / (R:ℝ)^2)
      atTop (𝓝 (∫ x, φ x)) := by
  refine to_limit ((2*K+1:ℝ)^2+(2*K+1:ℝ)*(2*K)) fun ε hε => ?_
  filter_upwards [eventually_gt_atTop 0,hs.small hf hε] with n hn he
  exact (square_bound K n hn φ hf hs hε.le he).trans_eq (by ring)
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepSquare
section SourceSweepCount
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def cap (K : ℕ) := (2*K+1:ℝ)^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cap_pos (K : ℕ) : 0 < cap K := by unfold cap; positivity
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem box_card_le (K : ℕ) {R : ℕ} (hR : 0 < R) (q : Index) :
    ((box q (K*R)).card:ℝ) ≤ cap K * (R:ℝ)^2 := by
  rw [card_box,cap,← mul_pow]
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  linarith [show (1:ℝ) ≤ R by exact_mod_cast hR]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem signed_sum (n : ℕ) (u v : Bool) (f : Index → ℝ) :
    ∑ p ∈ corner n n, f (signed u p.1.toNat,signed v p.2.toNat) =
    rectangle f u v n n * n * n := by
  rw [corner_sum]
  by_cases hn : n = 0
  · simp [hn]
  simp only [rectangle,Int.toNat_natCast,expect_eq_sum_div_card,card_range,←sum_div]
  field_simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def quad (n : ℕ) (z : Bool × Bool) :=
  (corner n n).image (fun p => (signed z.1 p.1.toNat,signed z.2 p.2.toNat))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem signed_cover (n : ℕ) : box 0 n ⊆ univ.biUnion (quad (n+1)) := by
  intro p hp
  have aux (i : ℤ) (hi : 0 - (n:ℤ) ≤ i ∧ i ≤ 0 + (n:ℤ)) :
      ∃ s : Bool, 0 ≤ (i.natAbs:ℤ) ∧ (i.natAbs:ℤ) < ↑(n+1:ℕ) ∧ signed s i.natAbs = i := by
    by_cases h : 0 ≤ i
    · exact ⟨true,by omega,by omega,by simp only [signed,if_true]; omega⟩
    exact ⟨false,by omega,by omega,by simp only [signed,Bool.false_eq_true,if_false]; omega⟩
  rw [mem_box] at hp
  obtain ⟨u,hx,hx',hi⟩ := aux p.1 hp.1
  obtain ⟨v,hy,hy',hj⟩ := aux p.2 hp.2
  exact mem_biUnion.mpr ⟨(u,v),mem_univ _,mem_image.mpr
    ⟨((p.1.natAbs:ℤ),(p.2.natAbs:ℤ)),mem_corner.mpr ⟨⟨hx,hx'⟩,hy,hy'⟩,by simp only [Int.toNat_natCast];exact Prod.ext hi hj⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem quad_sum (n : ℕ) (z : Bool × Bool) (f : Index → ℝ) :
    ∑ p ∈ quad n z, f p = rectangle f z.1 z.2 n n * n * n := by
  rw [quad,sum_image]
  · exact signed_sum _ _ _ _
  intro p hp q hq he
  simp only [mem_coe,mem_corner] at hp hq
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  apply Prod.ext
  · cases h : z.1 <;> simp [h,signed] at h₁ <;> omega
  · cases h : z.2 <;> simp [h,signed] at h₂ <;> omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sum_cover {α β : Type*} [DecidableEq α] (S : Finset α) (T : Finset β) (g : β → Finset α)
    (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) (hs : S ⊆ T.biUnion g) :
    ∑ i ∈ S, f i ≤ ∑ j ∈ T, ∑ i ∈ g j, f i := by
  apply le_trans (b := ∑ i ∈ S, ∑ j ∈ T, if i ∈ g j then f i else 0)
  · apply sum_le_sum
    intro i hi
    obtain ⟨j,hj,hij⟩ := mem_biUnion.mp (hs hi)
    refine le_trans (b := if i ∈ g j then f i else 0) (by rw [if_pos hij]) ?_
    exact single_le_sum (f := fun j => if i ∈ g j then f i else 0)
      (fun j _ => by split <;> simp [hf i]) hj
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun _ hi => (mem_filter.mp hi).2) (fun i _ _ => hf i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rect_upper {f : Index → ℝ} (hf : ∀ p, 0 ≤ f p)
    {c ε : ℝ} (hm : RectMean f c) (hc : |c| ≤ ε) (he : 0 < ε) (K : ℕ) :
    ∀ᶠ R : ℕ in atTop, ∑ p ∈ box 0 (K*R), f p ≤
      (8*(K+1:ℝ)^2) * ε * (R:ℝ)^2 := by
  have h (z : Bool × Bool) :
      ∀ᶠ R : ℕ in atTop, ∑ p ∈ quad ((K+1)*R) z, f p ≤
        2*ε*((K+1:ℝ)*R)^2 := by
    obtain ⟨m,hm'⟩ := hm z.1 z.2 ε he
    filter_upwards [eventually_ge_atTop m] with R hr
    have hr' : m ≤ (K+1)*R := by rw [add_mul,one_mul]; omega
    have ht := (abs_lt.mp (hm' _ hr' _ hr')).2
    rw [quad_sum,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hc).2]) (sq_nonneg _)
  filter_upwards [eventually_all.mpr h, eventually_gt_atTop 0] with R hR hr
  have hb : (K*R+1) ≤ (K+1)*R := by rw [add_mul,one_mul]; omega
  have hs : box 0 (K*R) ⊆ univ.biUnion (quad ((K+1)*R)) := by
    intro p hp
    obtain ⟨z,hz,hp⟩ := mem_biUnion.mp (signed_cover _ hp)
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    rw [mem_corner] at hq
    exact mem_biUnion.mpr ⟨z,hz,mem_image.mpr ⟨q,mem_corner.mpr (by omega),rfl⟩⟩
  apply (sum_cover _ _ _ _ hf hs).trans
  apply (sum_le_sum (fun z _ => hR z)).trans
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepCount
section SourceSweepTypicalBound
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sum_windows (J R K T : ℕ) (hT : 0 < T) (hR : K*T ≤ R)
    (f : Index → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ q ∈ box 0 (J*R), (∑ p ∈ box q (K*T), f p) / (T:ℝ)^2 ≤
      cap K * ∑ p ∈ box 0 ((J+1)*R), f p := by
  let S := box 0 (J*R)
  let W := box 0 ((J+1)*R)
  have he (q : Index) (hq : q ∈ S) :
      ∑ p ∈ box q (K*T), f p = ∑ p ∈ W, if p ∈ box q (K*T) then f p else 0 := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext p
    rw [mem_filter]
    refine ⟨fun hp => ⟨?_,hp⟩,fun h => h.2⟩
    exact box_mono (by rw [add_mul,one_mul];omega : K*T+J*R ≤ (J+1)*R) (mem_box_add hp hq)
  rw [← sum_div,div_le_iff₀ (by positivity : 0 < (T:ℝ)^2),sum_congr rfl he,sum_comm]
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro p _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_right_comm (cap K)]
  apply mul_le_mul_of_nonneg_right _ (hf p)
  apply le_trans _ (box_card_le K hT p)
  exact Nat.cast_le.mpr (card_le_card fun _ h => mem_box_comm.mp (mem_filter.mp h).2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def SmallSum (J : ℕ) (f : ℕ → ℕ → Index → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop, ∀ᶠ R in U,
    ∑ q ∈ box 0 (J*R), |f T R q| ≤ ε * (R:ℝ)^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem SmallSum.tendsto {J : ℕ} {f : ℕ → ℕ → Index → ℝ} (h : SmallSum J f) :
    Tendsto (fun x : Τ => f x.1 x.2.1 x.2.2) (typical J) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  refine eventually_typical.mpr fun ε hε => ?_
  filter_upwards [h (η*ε/2) (by positivity)] with T ht
  filter_upwards [ht, (eventually_gt_atTop 0).filter_mono U_le] with R hr hR
  apply lt_of_mul_lt_mul_left _ hη.le
  let S := box 0 (J*R)
  let A (q : Index) := ¬ dist (f T R q) 0 < η
  rw [← nsmul_eq_mul',← sum_const]
  refine lt_of_le_of_lt (b := ∑ q ∈ S, |f T R q|) ?_ (hr.trans_lt ?_)
  · refine le_trans (sum_le_sum (g := fun q => |f T R q|) ?_) ?_
    · intro q hq
      simp only [mem_filter,Real.dist_eq,sub_zero,not_lt] at hq
      exact hq.2
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
  · rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right (half_lt_self (by positivity)) (by positivity)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem localize_small {J K : ℕ} {f : ℕ → ℕ → Index → ℝ}
    (h : SmallSum (J+1) f) :
    SmallSum J (fun T R q => (∑ p ∈ box q (K*T), |f T R p|) / (T:ℝ)^2) := by
  intro ε hε
  have hc := cap_pos K
  filter_upwards [h _ (div_pos hε hc),eventually_gt_atTop 0] with T ht hT
  filter_upwards [ht,(eventually_ge_atTop (K*T)).filter_mono U_le] with R hr hR
  apply le_trans _ ((mul_le_mul_of_nonneg_left hr hc.le).trans_eq (by
    rw [← mul_assoc,mul_div_cancel₀ _ hc.ne']))
  have he (q : Index) : 0 ≤ (∑ p ∈ box q (K*T), |f T R p|) / (T:ℝ)^2 := by positivity
  simp only [abs_of_nonneg (he _)]
  exact sum_windows J R K T hT hR _ (fun _ => abs_nonneg _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem small_fixed (J : ℕ) {f : ℕ → Index → ℝ}
    (h : Tendsto (fun R : ℕ => (∑ q ∈ box 0 (J*R), |f R q|) / (R:ℝ)^2) U (𝓝 0)) :
    SmallSum J (fun _ R q => f R q) := by
  intro ε hε
  refine .of_forall fun T => ?_
  filter_upwards [h.eventually (gt_mem_nhds hε),
    (eventually_gt_atTop 0).filter_mono U_le] with R hR hr
  exact (div_le_iff₀ (by positivity : 0 < (R:ℝ)^2)).mp (le_of_lt hR)
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepTypicalBound
section SourceSweepScales
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Thin (g : ℕ → Index → ℝ) : Prop :=
  (∀ᶠ j in atTop, ∀ p, 0 ≤ g j p) ∧
  ∀ᶠ j in atTop, ∃ d : ℝ, |d| ≤ dyad j ∧ RectMean (g j) d
variable {ι : Type*} {F : Filter ι} {q : ι → Index} {R : ι → ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def amount (q : Index) (R K : ℕ) (u : Index → ℝ) : ℝ :=
  (∑ p ∈ box q (K*R), u p) / (R:ℝ)^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Scales (F : Filter ι) (q : ι → Index) (R : ι → ℕ) : Prop where
  large : Tendsto R F atTop
  thin : ∀ g, Thin g → ∀ b : ℕ → ℕ, ∃ j : ℕ → ℕ,
    Tendsto j atTop atTop ∧ Tendsto (fun n => (b (j n):ℝ) / n) atTop (𝓝 0) ∧
    ∀ K, Tendsto (fun i => amount (q i) (R i) K (g (j (R i)))) F (𝓝 0)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem later {P : ℕ → ℕ → Prop} (hp : ∀ᶠ j in atTop, ∀ᶠ n in atTop, P j n) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ ∀ᶠ n in atTop, P (j n) n := by
  let j := fun n => Nat.findGreatest (fun k => P k n) n
  obtain ⟨m,hm⟩ := eventually_atTop.1 hp
  refine ⟨j,tendsto_atTop.mpr ?_,?_⟩
  · intro l
    filter_upwards [hm (max l m) (le_max_right _ _),eventually_ge_atTop (max l m)] with n hn h
    exact (le_max_left _ _).trans (Nat.le_findGreatest h hn)
  filter_upwards [hm m le_rfl,eventually_ge_atTop m] with n hn h
  exact Nat.findGreatest_spec (P := fun k => P k n) h hn
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem slow_param (b : ℕ → ℕ) (j : ℕ → ℕ) (hj : Tendsto j atTop atTop)
    (h : ∀ᶠ n : ℕ in atTop, (b (j n):ℝ) / n ≤ dyad (j n)) :
    Tendsto (fun n => (b (j n):ℝ)/n) atTop (𝓝 0) :=
  squeeze_zero' (.of_forall fun _ => by positivity) h (dyad_zero.comp hj)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem fixed_param (b : ℕ → ℕ) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, (b j:ℝ)/n ≤ dyad j := by
  have hh := inv_nat.const_mul (b j : ℝ)
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds (dyad_pos j))] with n hn
  rw [div_eq_mul_inv]
  exact le_of_lt hn
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem global : Scales atTop (fun _ : ℕ => 0) id := by
  refine ⟨tendsto_id, ?_⟩
  intro g h b
  let good (j n : ℕ) := (b j:ℝ)/n ≤ dyad j ∧ ∀ K ≤ j,
    |amount 0 n K (g j)| ≤ (8*(K+1:ℝ)^2) * dyad j
  have hh : ∀ᶠ j in atTop, ∀ᶠ n in atTop, good j n := by
    filter_upwards [h.1,h.2] with j hj hh
    obtain ⟨d,hd,hm⟩ := hh
    refine (fixed_param b j).and ((eventually_all_finite (Set.finite_Iic j)).mpr ?_)
    intro K _
    filter_upwards [eventually_gt_atTop 0,rect_upper hj hm hd (dyad_pos j) K] with n hn hN
    have ha : 0 ≤ amount 0 n K (g j) :=
      div_nonneg (sum_nonneg fun p _ => hj p) (sq_nonneg _)
    rw [abs_of_nonneg ha]
    exact (div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)).mpr hN
  obtain ⟨ν,hν,hg⟩ := later hh
  refine ⟨ν,hν,slow_param b ν hν (hg.mono fun _ h => h.1),fun K => ?_⟩
  refine to_zero (8*(K+1:ℝ)^2) fun ε hε => ?_
  filter_upwards [hg,hν.eventually (eventually_ge_atTop K),
    hν.eventually (dyad_zero.eventually (gt_mem_nhds hε))] with n hn hk he
  exact (hn.2 _ hk).trans (mul_le_mul_of_nonneg_left (le_of_lt he) (by positivity))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem local_field (J : ℕ) {g : ℕ → Index → ℝ} (h : Thin g) (j : ℕ → ℕ)
    (hj : Tendsto j atTop atTop) : SmallSum J (fun T _ p => g (j T) p) := by
  intro ε hε
  have ht := (dyad_zero.comp hj).const_mul (8*(J+1:ℝ)^2)
  rw [mul_zero] at ht
  filter_upwards [hj.eventually h.1,hj.eventually h.2,ht.eventually (gt_mem_nhds hε)]
    with T hn hT he
  obtain ⟨d,hd,hm⟩ := hT
  filter_upwards [(rect_upper hn hm hd (dyad_pos (j T)) J).filter_mono U_le] with R hr
  simp only [abs_of_nonneg (hn _)]
  exact hr.trans (mul_le_mul_of_nonneg_right (le_of_lt he) (sq_nonneg _))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem local_scales (J : ℕ) : Scales (typical J) (fun x => x.2.2) (fun x => x.1) := by
  refine ⟨typical_local _,?_⟩
  intro g h b
  obtain ⟨ν,hν,hb⟩ := later (.of_forall (fixed_param b))
  refine ⟨ν,hν,slow_param b ν hν hb,fun K => ?_⟩
  apply (localize_small (K := K) (local_field (J+1) h ν hν)).tendsto.congr'
  filter_upwards [(typical_local J).eventually (hν.eventually h.1)] with x hx
  simp only [amount,abs_of_nonneg (hx _)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Scales.mono {G : Filter ι} (h : Scales F q R) (hG : G ≤ F) : Scales G q R := by
  refine ⟨h.large.mono_left hG,fun f hf b => ?_⟩
  obtain ⟨ν,hν,hb,hh⟩ := h.thin f hf b
  exact ⟨ν,hν,hb,fun K => (hh K).mono_left hG⟩
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepScales
section SourceSweepShift
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def pixel (q : Index) (R : ℕ) (p : Index) : Pt := (R:ℝ)⁻¹ • indexReal (p-q)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem index_le {p q : Index} {k : ℕ} : ‖indexReal (p-q)‖ ≤ k ↔ p ∈ box q k := by
  simp only [mem_box,indexReal,Prod.fst_sub,Prod.snd_sub,Prod.norm_def,max_le_iff,
    Real.norm_eq_abs,abs_le,Int.cast_sub]
  constructor
  · intro h
    suffices ((q.1 : ℝ)-k ≤ p.1 ∧ (p.1:ℝ) ≤ q.1 + (k:ℝ)) ∧
        ((q.2:ℝ)-k ≤ p.2 ∧ (p.2:ℝ) ≤ q.2 + (k:ℝ)) by exact_mod_cast this
    constructor <;> constructor <;> linarith
  · intro h
    have hh : ((q.1 : ℝ)-k ≤ p.1 ∧ (p.1:ℝ) ≤ q.1 + (k:ℝ)) ∧
        ((q.2:ℝ)-k ≤ p.2 ∧ (p.2:ℝ) ≤ q.2 + (k:ℝ)) := by exact_mod_cast h
    constructor <;> constructor <;> linarith
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pixel_le {p q : Index} {K R : ℕ} (hR : 0 < R) :
    ‖pixel q R p‖ ≤ K ↔ p ∈ box q (K*R) := by
  rw [pixel,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (R:ℝ)⁻¹),
    ← div_eq_inv_mul,div_le_iff₀ (by positivity : 0 < (R:ℝ)),←Nat.cast_mul,index_le]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pixel_close {t : Index} {k : ℕ} (ht : t ∈ box 0 k) (p q : Index) (R : ℕ) :
    dist (pixel (t+q) R p) (pixel q R p) ≤ (k:ℝ)/R := by
  rw [dist_eq_norm,pixel,pixel,← smul_sub,← indexReal_sub,
    show (p-(t+q))-(p-q) = -(t-0) by abel,
    show indexReal (-(t-0)) = -indexReal (t-0) by ext <;> simp [indexReal],
    norm_smul,norm_neg,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (R:ℝ)⁻¹),
    ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (index_le.mpr ht) (Nat.cast_nonneg _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shifted_sum (t q : Index) (n : ℕ) (f : Index → ℝ) :
    ∑ p ∈ box q n, f (t+p) = ∑ p ∈ box (t+q) n, f p := by
  refine sum_bij' (fun p _ => t+p) (fun p _ => p-t) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    simp only [mem_box,Prod.fst_add,Prod.snd_add] at hp ⊢
    omega
  · intro p hp
    simp only [mem_box,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at hp ⊢
    omega
  · intro p _
    abel
  · intro p _
    abel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def raster (q : Index) (R K : ℕ) (u : Index → ℝ) (ψ : Pt → ℝ) :=
  amount q R K fun p => u p * ψ (pixel q R p)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem raster_shift (q t : Index) (R K : ℕ) (u : Index → ℝ) (ψ : Pt → ℝ) :
    raster q R K (fun p => u (t+p)) ψ = raster (t+q) R K u ψ := by
  unfold raster amount
  rw [← shifted_sum]
  simp only [pixel,add_sub_add_left_eq_sub]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem raster_expand {q : Index} {R K : ℕ} (hR : 0 < R) (u : Index → ℝ)
    {ψ : Pt → ℝ} (hψ : Off ψ K) (S : Finset Index) (hs : box q (K*R) ⊆ S) :
    raster q R K u ψ = (∑ p ∈ S, u p * ψ (pixel q R p)) / (R:ℝ)^2 := by
  unfold raster amount
  rw [sum_subset hs]
  intro p _ hp
  rw [hψ _ (le_of_not_ge (mt (pixel_le hR).mp hp)),mul_zero]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem raster_close {q t : Index} {R k K : ℕ} (hR : 0 < R) (hk : k ≤ R)
    (ht : t ∈ box 0 k) {u : Index → ℝ} {M : ℝ} (hu : ∀ p, |u p| ≤ M)
    {ψ : Pt → ℝ} (hψ : Off ψ K) {ε : ℝ} (he : 0 ≤ ε)
    (hs : ∀ x y, dist x y ≤ (k:ℝ) / R → |ψ x - ψ y| ≤ ε) :
    |raster q R K (fun p => u (t+p)) ψ - raster q R K u ψ| ≤ cap (K+1) * M * ε := by
  let S := box q ((K+1)*R)
  have htq : t+q ∈ box q k := index_le.mp (by simpa using index_le.mpr ht)
  have h₁ : box (t+q) (K*R) ⊆ S := fun _ h =>
    box_mono (by rw [add_mul,one_mul];omega : K*R+k ≤ (K+1)*R) (mem_box_add h htq)
  have h₂ : box q (K*R) ⊆ S := box_mono (Nat.mul_le_mul_right _ (Nat.le_succ K))
  rw [raster_shift,raster_expand hR _ hψ S h₁,raster_expand hR _ hψ S h₂,← sub_div,abs_div,
    abs_of_nonneg (sq_nonneg (R:ℝ)),div_le_iff₀ (by positivity : 0 < (R:ℝ)^2)]
  apply (sum_error S _ _ (M*ε) ?_).trans
  · have hm := (abs_nonneg _).trans (hu 0)
    exact (mul_le_mul_of_nonneg_right (box_card_le (K+1) hR q)
      (mul_nonneg hm he)).trans_eq (by ring)
  intro p _
  rw [← mul_sub,abs_mul]
  exact mul_le_mul (hu p) (hs _ _ (pixel_close ht p q R)) (abs_nonneg _) ((abs_nonneg _).trans (hu p))
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepShift
section SourceSweepRaster
open Filter Topology MeasureTheory Finset
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays Average
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem average_bound {α : Type*} {S : Finset α} (hs : S.Nonempty)
    {f : α → ℝ} {a C : ℝ} (h : ∀ i ∈ S, |a - f i| ≤ C) :
    |a - 𝔼 i ∈ S, f i| ≤ C := by
  have hh : (𝔼 _i ∈ S, (a-C)) ≤ 𝔼 i ∈ S, f i :=
    expect_le_expect (f := fun _ => a-C) (g := f) fun i hi => by linarith [(abs_le.mp (h i hi)).2]
  rw [expect_const hs] at hh
  have ht : (𝔼 i ∈ S, f i) ≤ a+C :=
    expect_le hs fun i hi => by linarith [(abs_le.mp (h i hi)).1]
  exact abs_le.mpr ⟨by linarith,by linarith⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem raster_average (q : Index) (R K k : ℕ) (u : Index → ℝ) (ψ : Pt → ℝ) :
    raster q R K (rectShift u k) ψ = 𝔼 b ∈ range k, 𝔼 a ∈ range k,
      raster q R K (fun p => u (((a:ℤ),(b:ℤ))+p)) ψ := by
  simp only [raster,amount,rectShift,rectangle,signed,if_true,expect_mul,← expect_sum_comm,expect_div]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem raster_smooth {q : Index} {R k K : ℕ} (hR : 0 < R) (hk : k ≤ R) (hk' : 0 < k)
    {u : Index → ℝ} {M : ℝ} (hu : ∀ p, |u p| ≤ M)
    {ψ : Pt → ℝ} (hψ : Off ψ K) {ε : ℝ} (he : 0 ≤ ε)
    (hs : ∀ x y, dist x y ≤ (k:ℝ) / R → |ψ x - ψ y| ≤ ε) :
    |raster q R K u ψ - raster q R K (rectShift u k) ψ| ≤ cap (K+1) * M * ε := by
  rw [raster_average]
  have hne : (range k).Nonempty := ⟨0,mem_range.mpr hk'⟩
  refine average_bound hne fun b hb => average_bound hne fun a ha => ?_
  rw [abs_sub_comm]
  apply raster_close hR hk _ hu hψ he hs
  rw [mem_range] at ha hb
  simp only [mem_box,Prod.fst_zero,Prod.snd_zero]
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem raster_error (q : Index) (R K : ℕ) (u : Index → ℝ) (c : ℝ)
    {ψ : Pt → ℝ} {B : ℝ} (h : ∀ x, |ψ x| ≤ B) :
    |raster q R K u ψ - raster q R K (fun _ => c) ψ| ≤
      B * amount q R K (fun p => |u p - c|) := by
  unfold raster amount
  rw [← sub_div,abs_div,abs_of_nonneg (sq_nonneg (R:ℝ)),← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun p _ => ?_
  rw [← sub_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (h _) (abs_nonneg _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem raster_constant (q : Index) (R K : ℕ) (c : ℝ) (ψ : Pt → ℝ) :
    raster q R K (fun _ => c) ψ =
      c * ((∑ p ∈ box 0 (K*R), ψ ((R:ℝ)⁻¹ • indexReal p)) / (R:ℝ)^2) := by
  unfold raster amount
  rw [← mul_sum, mul_div_assoc]
  have he := shifted_sum q 0 (K*R) (fun p => ψ (pixel q R p))
  rw [add_zero] at he
  rw [← he]
  simp only [pixel,add_sub_cancel_left]
variable {ι : Type*} {F : Filter ι} {q : ι → Index} {R : ι → ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Scales.raster_limit (s : Scales F q R)
    {u : Index → ℝ} {c M : ℝ} (hu : ∀ p, |u p| ≤ M) (hc : Homogeneous u c)
    {K : ℕ} {ψ : Pt → ℝ} (hf : Continuous ψ) (hs : Off ψ K) :
    Tendsto (fun i => raster (q i) (R i) K u ψ) F (𝓝 (c * (∫ x, ψ x))) := by
  obtain ⟨B,hB,hψ⟩ := hs.bound hf
  choose b hb d hd hmean using fun j => hc.2 _ (dyad_pos j)
  let g := fun j p => |rectShift u (b j) p - c|
  have hg : Thin g := ⟨.of_forall fun _ _ => abs_nonneg _,.of_forall fun j => ⟨_,(hd j).le,hmean j⟩⟩
  obtain ⟨ν,hν,hb',hsmall⟩ := s.thin g hg b
  let k := fun i => b (ν (R i))
  have hk : Tendsto (fun i => (k i:ℝ)/R i) F (𝓝 0) := hb'.comp s.large
  have hR := s.large.eventually (eventually_gt_atTop 0)
  have hc' : Tendsto (fun i => raster (q i) (R i) K (fun _ => c) ψ)
      F (𝓝 (c * (∫ x, ψ x))) := by
    simp only [raster_constant]
    exact ((square_limit K hf hs).comp s.large).const_mul c
  have hlim : Tendsto (fun i => raster (q i) (R i) K (rectShift u (k i)) ψ)
      F (𝓝 (c * (∫ x, ψ x))) := by
    refine close_limit hc' B fun ε he => ?_
    filter_upwards [(hsmall K).eventually (gt_mem_nhds he)] with i hi
    exact (raster_error _ _ _ _ _ hψ).trans (mul_le_mul_of_nonneg_left (le_of_lt hi) hB.le)
  refine close_limit hlim (cap (K+1) * M) fun ε he => ?_
  obtain ⟨δ,hδ,hd'⟩ := Metric.uniformContinuous_iff.mp
    (hs.compact.uniformContinuous_of_continuous hf) ε he
  filter_upwards [hR,hk.eventually (gt_mem_nhds (lt_min zero_lt_one hδ))] with i hr hi
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (show (k i:ℝ)/R i < min 1 δ from hi)
  have h₃ : k i ≤ R i := by
    exact_mod_cast ((div_lt_one (by positivity : 0 < (R i:ℝ))).mp h₁).le
  apply raster_smooth hr h₃ (hb _) hu hs he.le
  intro x y hxy
  rw [← Real.dist_eq]
  exact (hd' (hxy.trans_lt h₂)).le
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepRaster
section SourceSweepDensity
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Frame := Pt ≃L[ℝ] Pt
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def jac (A : Frame) : ℝ := |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹|
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem det_ne (A : Frame) : LinearMap.det A.toLinearEquiv.toLinearMap ≠ 0 := by
  rw [← LinearEquiv.coe_det]
  exact Units.ne_zero _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem jac_pos (A : Frame) : 0 < jac A :=
  abs_pos.mpr (inv_ne_zero (det_ne A))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem integral_frame (A : Frame) {φ : Pt → ℝ} (h : Continuous φ) :
    (∫ x, φ (A x)) = jac A * ∫ x, φ x := by
  have he := integral_map (μ := volume) (φ := A.toLinearEquiv.toLinearMap)
    A.continuous.aemeasurable (f := φ) h.aestronglyMeasurable
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (det_ne A), integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul] at he
  exact he.symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def aperture (A : Frame) (M : ℝ) : ℕ := ⌈‖A.symm.toContinuousLinearMap‖ * M⌉₊ + 1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem aperture_bound (A : Frame) {M : ℝ} {x : Pt} (h : ‖A x‖ ≤ M) :
    ‖x‖ < (aperture A M : ℝ) := by
  let L := A.symm.toContinuousLinearMap
  have hL : ‖x‖ ≤ ‖L‖ * ‖A x‖ := by simpa [L] using L.le_opNorm (A x)
  apply (hL.trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))).trans_lt
  unfold aperture
  rw [Nat.cast_add,Nat.cast_one]
  exact lt_add_of_le_of_pos (Nat.le_ceil _) zero_lt_one
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Off.frame {φ : Pt → ℝ} {M : ℝ} (h : Off φ M) (A : Frame)
    {K : ℕ} (hK : aperture A M ≤ K) : Off (φ ∘ A) K := by
  intro x hx
  apply h
  by_contra! h'
  exact ((aperture_bound A h'.le).trans_le (Nat.cast_le.mpr hK)).not_ge hx
variable {ι : Type*} {F : Filter ι} {q : ι → Index} {R : ι → ℕ}
    {L a δ : ℝ} {S : Patches L a δ} {D : S.Data} {B : Rooted S}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Scales.physical_limit (s : Scales F q R)
    (P : B.Physical D) {u : Index → ℝ} {c M : ℝ} (hu : ∀ p, |u p| ≤ M)
    (hc : Homogeneous u c) {r : ℝ} {φ : Pt → ℝ} (hf : Continuous φ)
    (hs : Off φ r) {K : ℕ} (hK : aperture P.A r ≤ K) :
    Tendsto (fun i => amount (q i) (R i) K fun p =>
        u p * φ (P.scaledRank (q i) (R i) p)) F (𝓝 ((jac P.A * c) * ∫ x, φ x)) := by
  have hh := s.raster_limit hu hc (hf.comp P.A.continuous) (hs.frame P.A hK)
  simp only [raster,Function.comp_apply,pixel,map_smul] at hh
  rw [integral_frame _ hf,← mul_assoc,mul_comm c] at hh
  exact hh
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem scaledRank_le {P : B.Physical D} {p q : Index} {R : ℕ} (hR : 0 < R)
    {M : ℝ} (h : ‖P.scaledRank q R p‖ ≤ M) : p ∈ box q (aperture P.A M * R) := by
  rw [← pixel_le hR]
  exact (aperture_bound P.A (x := pixel q R p) (by rwa [pixel,map_smul])).le
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rank_bound {P : B.Physical D} {p q : Index} {R K : ℕ} (hR : 0 < R)
    (h : p ∈ box q (K*R)) : ‖P.scaledRank q R p‖ ≤ ‖P.A.toContinuousLinearMap‖ * K := by
  have he : P.scaledRank q R p = P.A (pixel q R p) := by
    rw [pixel,map_smul]; rfl
  rw [he]
  exact (P.A.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((pixel_le hR).mpr h) (norm_nonneg _))
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepDensity
section SourceFiniteLive
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted.Routing
variable {L a δ : ℝ} {S : Patches L a δ} {B : Rooted S} {D : S.Data} (R : B.Routing)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cofinal_events {A : ℕ → Prop} {p : ℝ} (hp : 0 < p)
    (ht : Tendsto (fun k : ℕ => 𝔼 j ∈ range k, gate (A j)) atTop (𝓝 p)) :
    ∀ N : ℕ, ∃ k ≥ N, A k := by
  intro N
  by_contra! h
  have he (k : ℕ) : (𝔼 j ∈ range k, gate (A j)) ≤ (N : ℝ)/k := by
    rw [expect_eq_sum_div_card, card_range]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [gate_sum]
    apply Nat.cast_le.mpr
    rw [← card_range N]
    apply card_le_card
    intro j hj
    exact mem_range.mpr (lt_of_not_ge (fun hh => h j hh (mem_filter.mp hj).2))
  have hz : Tendsto (fun k : ℕ => (N : ℝ)/k) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  exact hp.not_ge (le_of_tendsto_of_tendsto' ht hz he)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rate_positive (h : B.Good D) {l : B.Carrier} (hl : B.live D l) :
    0 < B.rate D l :=
  lt_of_lt_of_le (mul_pos S.threshold_pos (by positivity)) (h.live_rate hl)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem chosen_forward (h : B.Good D) {i : B.Incident} (hl : B.live D (B.carrier i)) :
    ∀ N : ℕ, ∃ k ≥ N, B.chosen D (R.point i k) :=
  cofinal_events (A := fun k => B.chosen D (R.point i k)) (rate_positive h hl) (R.selectedPlus h i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem chosen_backward (h : B.Good D) {i : B.Incident} (hl : B.live D (B.carrier i)) :
    ∀ N : ℕ, ∃ k ≥ N, B.chosen D (R.point i (-(k : ℤ)-1)) :=
  cofinal_events (A := fun k => B.chosen D (R.point i (-(k : ℤ)-1)))
    (rate_positive h hl) (R.selectedMinus h i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include R in
theorem exists_chosen (h : B.Good D) {l : B.Carrier} (hl : B.live D l) :
    ∃ p : B.Node, B.chosen D p ∧ B.atRole p (B.role l) = l := by
  have hl' : B.live D (B.carrier (B.rep l)) := by rwa [B.carrier_rep]
  obtain ⟨k, _, hk⟩ := R.chosen_forward h hl' 0
  exact ⟨_, hk, (R.point_label (B.rep l) k).trans (B.carrier_rep l)⟩
end Rooted.Routing
end OrchardTriple.FiniteRank
end
end SourceFiniteLive
section SourceFiniteNoHoles
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Wide (A : Index → Prop) (q : Index) (T C : ℕ) : Prop :=
  ∀ k : ℕ, T ≤ k → ∀ z ∈ box q (C*k), ∃ p ∈ box z (2*k), A p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def prefixSum (f : Index → ℝ) (u v : Bool) (i j : ℕ) : ℝ :=
  ∑ b ∈ range j, ∑ a ∈ range i, f (signed u a, signed v b)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem prefix_rect (f : Index → ℝ) (u v : Bool) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    prefixSum f u v i j = rectangle f u v i j * i * j := by
  simp only [prefixSum, rectangle, expect_eq_sum_div_card, card_range, ← sum_div]
  field_simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem prefix_empty {f : Index → ℝ} {u v : Bool} {i j k : ℕ}
    (h : ∀ a ∈ range k, ∀ b ∈ range k, f (signed u (i+a), signed v (j+b)) = 0) :
    prefixSum f u v (i+k) (j+k) + prefixSum f u v i j =
      prefixSum f u v (i+k) j + prefixSum f u v i (j+k) := by
  unfold prefixSum
  rw [sum_range_add _ j k, sum_range_add _ j k]
  have he :
      (∑ b ∈ range k, ∑ a ∈ range (i+k), f (signed u a, signed v (j+b))) =
      ∑ b ∈ range k, ∑ a ∈ range i, f (signed u a, signed v (j+b)) := by
    apply sum_congr rfl
    intro b hb
    rw [sum_range_add, sum_eq_zero (fun a ha => h a ha b hb), add_zero]
  rw [he]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem RectMean.prefix_estimate {f : Index → ℝ} {c : ℝ} (h : RectMean f c) (hc : 0 < c)
    (C : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ u v : Bool, ∀ i ≥ k, i ≤ (C+2)*k →
      ∀ j ≥ k, j ≤ (C+2)*k →
      |prefixSum f u v i j - c*i*j| ≤ c/8*(k : ℝ)^2 := by
  let d := c / (8 * ((C : ℝ)+2)^2)
  have hd : 0 < d := by unfold d; positivity
  apply eventually_all.mpr
  intro u
  apply eventually_all.mpr
  intro v
  obtain ⟨m, hm⟩ := h u v d hd
  filter_upwards [eventually_ge_atTop m, eventually_gt_atTop 0] with k hk hk'
  intro i hi hi' j hj hj'
  have hei : (i : ℝ) ≤ ((C : ℝ)+2)*k := by exact_mod_cast hi'
  have hej : (j : ℝ) ≤ ((C : ℝ)+2)*k := by exact_mod_cast hj'
  have he := hm i (hk.trans hi) j (hk.trans hj)
  rw [prefix_rect _ _ _ (hk'.trans_le hi) (hk'.trans_le hj), ← sub_mul, ← sub_mul,
    abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
  apply le_trans _ (show d * (((C : ℝ)+2)*k) * (((C : ℝ)+2)*k) = c/8 * (k : ℝ)^2
    from by unfold d; field_simp).le
  exact mul_le_mul (mul_le_mul he.le hei (Nat.cast_nonneg _) hd.le) hej
    (Nat.cast_nonneg _) (by positivity)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem signed_shift (x : ℤ) {k a : ℕ} (ha : a ∈ range k) :
    x - ↑(2*k) ≤ signed (decide (0 ≤ x)) (x.natAbs+k+a) ∧
    signed (decide (0 ≤ x)) (x.natAbs+k+a) ≤ x + ↑(2*k) := by
  rw [mem_range] at ha
  by_cases h : 0 ≤ x <;> simp only [signed, decide_eq_true_eq, h, if_true, if_false] <;> omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem RectMean.wide {A : Index → Prop} {c : ℝ}
    (h : RectMean (fun p => gate (A p)) c) (hc : 0 < c) (C : ℕ) :
    ∀ᶠ T in atTop, Wide A (0,0) T C := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (RectMean.prefix_estimate h hc C)
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with T ht ht'
  intro k hk z hz
  let u := decide (0 ≤ z.1)
  let v := decide (0 ≤ z.2)
  let i := z.1.natAbs + k
  let j := z.2.natAbs + k
  by_contra! h'
  have he : ∀ a ∈ range k, ∀ b ∈ range k,
      gate (A (signed u (i+a), signed v (j+b))) = 0 := by
    intro a ha b hb
    apply gate_of_not
    apply h'
    exact mem_box.mpr ⟨signed_shift _ ha, signed_shift _ hb⟩
  have hh := prefix_empty (f := fun p => gate (A p)) he
  rw [mem_box] at hz
  have hi : k ≤ i := Nat.le_add_left _ _
  have hj : k ≤ j := Nat.le_add_left _ _
  have hi' : i+k ≤ (C+2)*k := by unfold i; rw [add_mul]; omega
  have hj' : j+k ≤ (C+2)*k := by unfold j; rw [add_mul]; omega
  have hb := hN k (ht.trans hk) u v
  have h₁ := (abs_le.mp (hb i hi (by omega) j hj (by omega))).1
  have h₂ := (abs_le.mp (hb (i+k) (by omega) hi' (j+k) (by omega) hj')).1
  have h₃ := (abs_le.mp (hb i hi (by omega) (j+k) (by omega) hj')).2
  have h₄ := (abs_le.mp (hb (i+k) (by omega) hi' j hj (by omega))).2
  have hp : 0 < c * (k : ℝ)^2 := by have := ht'.trans_le hk; positivity
  simp only [Nat.cast_add] at h₂ h₃ h₄
  linarith only [h₁,h₂,h₃,h₄,hh,hp]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem dilate_count (E T : Finset Index) (C : ℕ)
    (h : ∀ p ∈ T, ∃ z : Index, ∃ k : ℕ, p ∈ box z (C*k) ∧ box z k ⊆ E) :
    T.card ≤ (C+2)^2 * E.card := by
  induction E using Finset.strongInductionOn generalizing T with
  | _ E ih =>
    rcases T.eq_empty_or_nonempty with ht | ht
    · simp [ht]
    choose! z k hmem hsub using h
    obtain ⟨p,hp,hmax⟩ := T.exists_max_image k ht
    let V := box (z p) (k p)
    let W := box (z p) ((C+2)*k p)
    have hV : V ⊆ E := hsub p hp
    have hlt : E \ V ⊂ E := by
      refine ⟨sdiff_subset, ?_⟩
      intro hh
      have hv : z p ∈ V := center_mem_box _ _
      exact (mem_sdiff.mp (hh (hV hv))).2 hv
    have hs (q) (hq : q ∈ T \ W) :
        ∃ w : Index, ∃ l : ℕ, q ∈ box w (C*l) ∧ box w l ⊆ E \ V := by
      obtain ⟨hq,hq'⟩ := mem_sdiff.mp hq
      refine ⟨z q, k q, hmem q hq, ?_⟩
      intro x hx
      refine mem_sdiff.mpr ⟨hsub q hq hx, ?_⟩
      intro hv
      have hn := mem_box_add (hmem q hq) (mem_box_add (mem_box_comm.mp hx) hv)
      apply hq'
      apply box_mono _ hn
      rw [add_mul]
      have h₁ := hmax q hq
      have h₂ := Nat.mul_le_mul_left C h₁
      omega
    have hw : W.card ≤ (C+2)^2 * V.card := by
      rw [show W = box (z p) ((C+2)*k p) from rfl, show V = box (z p) (k p) from rfl,
        card_box, card_box, ← mul_pow]
      gcongr
      nlinarith
    apply (card_le_card_sdiff_add_card (t := W)).trans
    apply (add_le_add (ih _ hlt _ hs) hw).trans
    rw [← mul_add, card_sdiff_add_card_eq_card hV]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem quadrant_sum (f : Index → ℝ) (u v : Bool) (k : ℕ) :
    ∑ p ∈ ((range k ×ˢ range k).image (fun t => (signed u t.1, signed v t.2))), f p =
      prefixSum f u v k k := by
  rw [sum_image, sum_product_right]
  · rfl
  · intro p _ q _ he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    cases u <;> cases v <;> simp only [signed, Bool.false_eq_true, if_false, if_true,
      neg_inj, Nat.cast_inj] at h₁ h₂ <;> exact Prod.ext h₁ h₂
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem quadrant_cover (k : ℕ) :
    box (0,0) k ⊆ univ.biUnion (fun b : Bool × Bool =>
      (range (k+1) ×ˢ range (k+1)).image (fun t => (signed b.1 t.1, signed b.2 t.2))) := by
  intro p hp
  rw [mem_box] at hp
  apply mem_biUnion.mpr
  refine ⟨(decide (0 ≤ p.1), decide (0 ≤ p.2)), mem_univ _, mem_image.mpr
    ⟨(p.1.natAbs,p.2.natAbs), ?_, ?_⟩⟩
  · rw [mem_product, mem_range, mem_range]
    omega
  · apply Prod.ext <;> simp only [signed, decide_eq_true_eq] <;> split <;> omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sum_union_bound {ι α : Type*} [DecidableEq α] (S : Finset ι) (V : ι → Finset α)
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ p ∈ S.biUnion V, f p ≤ ∑ i ∈ S, ∑ p ∈ V i, f p := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [biUnion_insert, sum_insert hi]
    apply le_trans _ (add_le_add le_rfl ih)
    have h := sum_union_inter (s₁ := V i) (s₂ := S.biUnion V) (f := f)
    have hh : 0 ≤ ∑ p ∈ V i ∩ S.biUnion V, f p := sum_nonneg fun x _ => hf x
    linarith
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem RectMean.box_upper {f : Index → ℝ} {d ε : ℝ} (h : RectMean f d)
    (hf : ∀ p, 0 ≤ f p) (hd : d < ε) :
    ∀ᶠ n : ℕ in atTop, ∑ p ∈ box (0,0) n, f p ≤ 4 * ε * ((n : ℝ)+1)^2 := by
  have ht : ∀ᶠ n : ℕ in atTop, ∀ b : Bool × Bool,
      prefixSum f b.1 b.2 (n+1) (n+1) ≤ ε * ((n : ℝ)+1)^2 := by
    apply eventually_all.mpr
    intro b
    obtain ⟨m, hm⟩ := h b.1 b.2 _ (sub_pos.mpr hd)
    filter_upwards [eventually_ge_atTop m] with n hn
    have hh := (abs_lt.mp (hm (n+1) (by omega) (n+1) (by omega))).2
    have he : rectangle f b.1 b.2 (n+1) (n+1) ≤ ε := by linarith
    rw [prefix_rect _ _ _ (by omega) (by omega), Nat.cast_succ, mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right he (sq_nonneg _)
  filter_upwards [ht] with n hn
  apply (sum_le_sum_of_subset_of_nonneg (quadrant_cover n) (fun x _ _ => hf x)).trans
  apply (sum_union_bound _ _ hf).trans
  apply le_trans (b := ∑ _b : Bool × Bool, ε*((n : ℝ)+1)^2)
  · apply sum_le_sum
    intro b _
    rw [quadrant_sum]
    exact hn b
  · rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shift_zero_of_empty {A : Index → Prop} {p z : Index} {s k : ℕ}
    (hs : s ≤ k) (hp : p ∈ box z k) (he : ∀ q ∈ box z (2*k), ¬A q) :
    rectShift (fun q => gate (A q)) s p = 0 := by
  unfold rectShift rectangle
  simp only [signed, if_true, expect_eq_sum_div_card, card_range]
  have hh (i : ℕ) (hi : i ∈ range s) (j : ℕ) (hj : j ∈ range s) :
      gate (A (((i:ℤ),(j:ℤ))+p)) = 0 := by
    apply gate_of_not
    apply he
    rw [mem_box] at hp ⊢
    rw [mem_range] at hi hj
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  rw [sum_eq_zero, zero_div]
  intro j hj
  rw [sum_eq_zero (fun i hi => hh i hi j hj), zero_div]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def farFrom (f : Index → ℝ) (c : ℝ) (n : ℕ) : Finset Index :=
  (box (0,0) n).filter (fun p => c ≤ f p)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem far_count (f : Index → ℝ) (hf : ∀ p, 0 ≤ f p) (c : ℝ) (n : ℕ) :
    ((farFrom f c n).card : ℝ) * c ≤ ∑ p ∈ box (0,0) n, f p := by
  rw [← nsmul_eq_mul, ← sum_const]
  apply le_trans (b := ∑ p ∈ farFrom f c n, f p)
  · exact sum_le_sum fun p hp => (mem_filter.mp hp).2
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => hf p)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem in_hole {A : Index → Prop} {C K T R s : ℕ} {q : Index} {c : ℝ}
    (hc : 0 < c) (hs : s ≤ T) (hq : q ∈ box (0,0) (K*R)) (h : ¬ Wide A q T C)
    (hg : Wide A (0,0) R (C+K)) :
    ∃ z : Index, ∃ k : ℕ, q ∈ box z (C*k) ∧ box z k ⊆
      farFrom (fun p => |rectShift (fun q => gate (A q)) s p - c|) c ((C+K+1)*R) := by
  unfold Wide at h
  push Not at h
  obtain ⟨k,hk,z,hz,hz'⟩ := h
  have he := mem_box_add hz hq
  have hk' : k < R := by
    by_contra! h'
    have hz'' : z ∈ box (0,0) ((C+K)*k) := by
      rw [add_mul]
      exact box_mono (Nat.add_le_add_left (Nat.mul_le_mul_left K h') _) he
    obtain ⟨p,hp,hA⟩ := hg k h' z hz''
    exact hz' p hp hA
  refine ⟨z,k,mem_box_comm.mp hz,?_⟩
  intro p hp
  apply mem_filter.mpr
  constructor
  · apply box_mono _ (mem_box_add hp he)
    rw [add_mul, add_mul, one_mul]
    have := Nat.mul_le_mul_left C hk'.le
    omega
  · dsimp only
    rw [shift_zero_of_empty (hs.trans hk) hp hz', zero_sub, abs_neg, abs_of_pos hc]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Homogeneous.wide {A : Index → Prop} {c : ℝ}
    (h : Homogeneous (fun p => gate (A p)) c) (hc : 0 < c) (C K : ℕ) :
    ∀ᶠ t in typical K, Wide A t.2.2 t.1 C := by
  apply eventually_typical.mpr
  intro ε hε
  let L := C+K+1
  let b := ε*c / (8 * ((C : ℝ)+2)^2 * ((L : ℝ)+1)^2)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨s, _, d, hd, hm⟩ := h.2 _ hb
  let f := fun p => |rectShift (fun q => gate (A q)) s p - c|
  have hf (p) : 0 ≤ f p := abs_nonneg _
  have hbox := RectMean.box_upper hm hf ((le_abs_self d).trans_lt hd)
  have hg := RectMean.wide h.1 hc (C+K)
  have hl : Tendsto (fun n : ℕ => L*n) U atTop :=
    tendsto_atTop_mono' U (f₁ := id)
      (.of_forall fun n => Nat.le_mul_of_pos_left n (Nat.succ_pos _))
      (tendsto_id.mono_left U_le)
  filter_upwards [eventually_ge_atTop s] with T ht
  filter_upwards [hg.filter_mono U_le, hl.eventually hbox,
    (eventually_gt_atTop 0).filter_mono U_le] with R hr hr' hR
  let E := farFrom f c (L*R)
  let V := (box 0 (K*R)).filter (fun q => ¬ Wide A q T C)
  have hdil : V.card ≤ (C+2)^2 * E.card := by
    apply dilate_count
    intro q hq
    obtain ⟨hq,hq'⟩ := mem_filter.mp hq
    exact in_hole hc ht hq hq' hr
  have hdil' : (V.card : ℝ) ≤ ((C : ℝ)+2)^2 * E.card := by exact_mod_cast hdil
  have he : (E.card : ℝ)*c ≤ 4*b*((L : ℝ)*R+1)^2 := by
    have hh := (far_count f hf c (L*R)).trans hr'
    rw [Nat.cast_mul] at hh
    exact hh
  have hM : (L : ℝ)*R + 1 ≤ ((L : ℝ)+1)*R := by
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  apply lt_of_le_of_lt hdil'
  apply lt_of_mul_lt_mul_right _ hc.le
  rw [mul_assoc]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (by positivity))
  apply lt_of_le_of_lt (b := ((C : ℝ)+2)^2 * (4*b*(((L : ℝ)+1)*R)^2))
  · gcongr
  · have heq : ((C : ℝ)+2)^2 * (4*b*(((L : ℝ)+1)*R)^2) =
        ε * (R:ℝ)^2 * c / 2 := by unfold b; field_simp; norm_num
    rw [heq]
    exact half_lt_self (by positivity)
end OrchardTriple.FiniteRank
end
end SourceFiniteNoHoles
section SourceFiniteCoordinates
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Vec := ℝ × ℝ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem norm_le_l1 (x : Vec) : ‖x‖ ≤ l1 x := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (l1_x _) (l1_y _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem l1_le_norm (x : Vec) : l1 x ≤ 2*‖x‖ := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, two_mul]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem l1_zero : l1 0 = 0 := by simp [l1]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem l1_neg (x : Vec) : l1 (-x) = l1 x := by simp [l1]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem l1_pos {x : Vec} (h : x ≠ 0) : 0 < l1 x :=
  (norm_pos_iff.mpr h).trans_le (norm_le_l1 _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem l1_eq_zero {x : Vec} : l1 x = 0 ↔ x = 0 := by
  constructor
  · intro h
    exact norm_eq_zero.mp (le_antisymm ((norm_le_l1 _).trans_eq h) (norm_nonneg _))
  · rintro rfl
    exact l1_zero
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem l1_triangle (x y z : Vec) : l1 (x-z) ≤ l1 (x-y) + l1 (y-z) := by
  simpa only [sub_add_sub_cancel] using l1_add (x-y) (y-z)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem continuous_l1 : Continuous l1 :=
  continuous_fst.abs.add continuous_snd.abs
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem continuous_dot (p : Vec) : Continuous (dot p) := by
  unfold dot
  fun_prop
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem tendsto_dot {ι : Type*} {F : Filter ι} {x y : ι → Vec} {a b : Vec}
    (hx : Tendsto x F (𝓝 a)) (hy : Tendsto y F (𝓝 b)) :
    Tendsto (fun n => dot (x n) (y n)) F (𝓝 (dot a b)) :=
  (hx.fst_nhds.mul hy.fst_nhds).add (hx.snd_nhds.mul hy.snd_nhds)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem tendsto_l1 {ι : Type*} {F : Filter ι} {x : ι → Vec} {a : Vec}
    (hx : Tendsto x F (𝓝 a)) : Tendsto (fun n => l1 (x n)) F (𝓝 (l1 a)) :=
  hx.fst_nhds.abs.add hx.snd_nhds.abs
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem tendsto_of_l1 {ι : Type*} {F : Filter ι} {x : ι → Vec} {a : Vec}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in F, l1 (x n - a) ≤ ε) : Tendsto x F (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h _ (half_pos hε)] with n hn
  rw [dist_eq_norm]
  exact ((norm_le_l1 _).trans hn).trans_lt (half_lt_self hε)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem vec_limit {x : ℕ → Vec} {K : ℝ} (h : ∀ᶠ n in U, l1 (x n) ≤ K) :
    Tendsto x U (𝓝 (limit x)) := by
  apply limit_compact (isCompact_Icc (a := (-K,-K)) (b := (K,K)))
  filter_upwards [h] with n hn
  have hx := abs_le.mp ((l1_x _).trans hn)
  have hy := abs_le.mp ((l1_y _).trans hn)
  exact ⟨⟨hx.1,hy.1⟩,⟨hx.2,hy.2⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem index_bound {p q : Index} {k : ℕ} (h : p ∈ box q k) :
    l1 (indexReal p - indexReal q) ≤ 2*k := by
  rw [mem_box] at h
  simp only [l1, indexReal, Prod.fst_sub, Prod.snd_sub, two_mul]
  apply add_le_add
  · rw [abs_le]
    constructor <;> exact_mod_cast (by omega : _)
  · rw [abs_le]
    constructor <;> exact_mod_cast (by omega : _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem box_of_index {p q : Index} {k : ℕ} (h : l1 (indexReal (p-q)) ≤ k) :
    p ∈ box q k := by
  have h₁ := abs_le.mp ((l1_x _).trans h)
  have h₂ := abs_le.mp ((l1_y _).trans h)
  change -(k : ℝ) ≤ ((p.1-q.1 : ℤ) : ℝ) ∧ ((p.1-q.1 : ℤ) : ℝ) ≤ k at h₁
  change -(k : ℝ) ≤ ((p.2-q.2 : ℤ) : ℝ) ∧ ((p.2-q.2 : ℤ) : ℝ) ≤ k at h₂
  have hh : -(k : ℤ) ≤ p.1-q.1 ∧ p.1-q.1 ≤ k := by exact_mod_cast h₁
  have hv : -(k : ℤ) ≤ p.2-q.2 ∧ p.2-q.2 ≤ k := by exact_mod_cast h₂
  rw [mem_box]
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def lowerCell (p : Vec) : Index := (⌊p.1⌋, ⌊p.2⌋)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem lowerCell_gap (p : Vec) : l1 (indexReal (lowerCell p) - p) ≤ 2 := by
  have h (x : ℝ) : |(⌊x⌋ : ℝ)-x| ≤ 1 := abs_le.mpr
    ⟨by linarith only [Int.lt_floor_add_one x], by linarith only [Int.floor_le x]⟩
  exact (add_le_add (h _) (h _)).trans (by norm_num)
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} (B : Rooted S)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def cellPoint (p : B.Node) : Vec := (mesh L a)⁻¹ • B.u p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def scaled (q : Index) (t : ℝ) (p : B.Node) : Vec :=
  t⁻¹ • (B.cellPoint p - indexReal q)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cell_error (p : B.Node) : l1 (B.cellPoint p - indexReal p) ≤ 2 := by
  have hh := mesh_pos S
  have he : B.cellPoint p - indexReal p =
      (mesh L a)⁻¹ • (B.u p - lattice (mesh L a) p) := by
    have hu : lattice (mesh L a) p = mesh L a • indexReal p := rfl
    rw [hu, smul_sub, inv_smul_smul₀ hh.ne']
    rfl
  rw [he, l1_scale, abs_of_pos (inv_pos.mpr hh), l1_sub, inv_mul_le_iff₀ hh, mul_comm]
  exact B.u_cell p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem scaled_error (q : Index) {t : ℝ} (ht : 0 < t) (p : B.Node) :
    l1 (B.scaled q t p - t⁻¹ • indexReal (p.val-q)) ≤ 2/t := by
  rw [scaled, indexReal_sub, ← smul_sub, sub_sub_sub_cancel_right,
    l1_scale, abs_of_pos (inv_pos.mpr ht), inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (B.cell_error p) ht.le
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteCoordinates
section SourceSweepView
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure View where
  q : Index
  R : ℕ
  j : ℕ
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def View.nodes (w : View) (B : Rooted S) (K : ℕ) : Finset B.Node :=
  Finset.subtype (fun p => S.active (S.atIndex B.root p)) (box w.q (K*w.R))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def View.pos (w : View) (P : B.Physical D) (p : B.Node) : Pt :=
  P.scaledRank w.q w.R p.val
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def View.site (w : View) (P : B.Physical D) (p : B.Node) : Pt :=
  P.scaledSite w.q w.R p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def View.off (w : View) (P : B.Physical D) (l : B.Carrier) : ℝ :=
  P.scaledOffset w.q w.R l
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def View.active (w : View) (G : Schedule D.tests) (B : Rooted S) (K : ℕ) :
    Finset B.Carrier :=
  (((w.nodes B K).filter (fun p => ¬ B.bad G w.j p.val)).biUnion fun p =>
    univ.image (B.atRole p)).filter (B.live D)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def View.through (w : View) {B : Rooted S} (J : ℕ) (l : B.Carrier) :=
  (w.nodes B J).filter (B.incident l)
variable {w : View} {J K : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_nodes {p : B.Node} : p ∈ w.nodes B J ↔ p.val ∈ box w.q (J*w.R) := mem_subtype
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem nodes_card_le (w : View) (B : Rooted S) (J : ℕ) (hr : 0 < w.R) :
    ((w.nodes B J).card:ℝ) ≤ cap J * (w.R:ℝ)^2 := by
  apply le_trans _ (box_card_le J hr w.q)
  exact Nat.cast_le.mpr (card_le_card_of_injOn Subtype.val
    (fun _ hp => mem_nodes.mp hp) Subtype.val_injective.injOn)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem nodes_sum (w : View) (B : Rooted S) (K : ℕ) (f : B.Node → ℝ) :
    ∑ p ∈ w.nodes B K, f p = ∑ p ∈ box w.q (K*w.R), B.cells f p := by
  rw [← sum_congr (s₁ := w.nodes B K) (s₂ := w.nodes B K) (f := fun p => B.cells f p.val)
    (g := f) rfl (fun p _ => B.cells_node _ _)]
  rw [View.nodes,sum_subtype_eq_sum_filter]
  exact sum_subset (filter_subset _ _) fun p hp hn =>
    dif_neg (fun h => hn (mem_filter.mpr ⟨hp,h⟩))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_active {l : B.Carrier} :
    l ∈ w.active G B K ↔ B.live D l ∧
      ∃ i : B.Incident, B.carrier i = l ∧ i.1 ∈ w.nodes B K ∧ ¬ B.bad G w.j i.1.val := by
  unfold View.active
  simp only [mem_filter,mem_biUnion,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨⟨p,⟨hp,hb⟩,r,hr⟩,hl⟩
    exact ⟨hl, (p,r),hr,hp,hb⟩
  rintro ⟨hl,⟨p,r⟩,hr,hp,hb⟩
  exact ⟨⟨p,⟨hp,hb⟩,r,hr⟩,hl⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_through {l : B.Carrier} {p : B.Node} :
    p ∈ w.through J l ↔ p ∈ w.nodes B J ∧ B.incident l p := mem_filter
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem View.site_incident (w : View) (P : B.Physical D) {l : B.Carrier} {p : B.Node}
    (h : B.incident l p) : (w.site P p).2 = B.slope l * (w.site P p).1 + w.off P l := by
  obtain ⟨r,rfl⟩ := h
  simp only [View.site,View.off,Physical.scaledSite,Physical.scaledOffset,
    Prod.smul_snd,Prod.smul_fst,smul_eq_mul,Prod.snd_sub,Prod.fst_sub,P.incident p r]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Survey (P : B.Physical D) (G : Schedule D.tests) (F : Filter ι) (Y : ι → View) : Prop where
  geo : P.Geometry
  scales : Scales F (fun i => (Y i).q) (fun i => (Y i).R)
  late : Tendsto (fun i => (Y i).j) F atTop
  early : Tendsto (fun i => (G.start (Y i).j : ℝ) / (Y i).R) F (𝓝 0)
  small : ∀ K, Tendsto (fun i => amount (Y i).q (Y i).R K fun p =>
    gate (B.bad G (Y i).j p)) F (𝓝 0)
  accurate : ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in F, P.Accurate (Y i).q (Y i).R K ε
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def LocalAccuracy (P : B.Physical D) : Prop :=
  ∀ K J : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ x in typical J, P.Accurate x.2.2 x.1 K ε
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem select_views (h : B.Rich G) (hg : P.Geometry) {q : ι → Index} {R : ι → ℕ}
    (hs : Scales F q R)
    (ha : ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in F, P.Accurate (q i) (R i) K ε) :
    ∃ ν : ℕ → ℕ, Survey P G F (fun i => ⟨q i,R i,ν (R i)⟩) := by
  have ht : Thin (fun j p => gate (B.bad G j p)) :=
    ⟨.of_forall fun _ _ => gate_nonneg _,h.sparse.mono fun _ ⟨c,hc,hc'⟩ => ⟨c,hc,hc'.1⟩⟩
  obtain ⟨ν,hν,hb,hm⟩ := hs.thin _ ht G.start
  exact ⟨ν,hg,hs,hν.comp hs.large,hb.comp hs.large,hm,ha⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem global_views (h : B.Rich G) (hg : P.Geometry) :
    ∃ ν : ℕ → ℕ, Survey P G atTop (fun i => ⟨(0,0),i,ν i⟩) :=
  select_views h hg global hg.accurate
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem moving_views (h : B.Rich G) (hg : P.Geometry) (ha : LocalAccuracy P) (J : ℕ) :
    ∃ ν : ℕ → ℕ, Survey P G (typical J) (fun x => ⟨x.2.2,x.1,ν x.1⟩) :=
  select_views h hg (local_scales J) (fun K => ha K J)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Survey.mono {F' : Filter ι} (h : Survey P G F Y) (h' : F' ≤ F) : Survey P G F' Y :=
  ⟨h.geo,h.scales.mono h',h.late.mono_left h',h.early.mono_left h',
    fun K => (h.small K).mono_left h',fun K ε hε => (h.accurate K ε hε).filter_mono h'⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Survey.large (h : Survey P G F Y) : Tendsto (fun i => (Y i).R) F atTop :=
  h.scales.large
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepView
section SourceSweepOrbit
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
theorem inside {n : ℕ} {k : ℤ} : k ∈ segment n ↔ |(k:ℝ)| ≤ n := by
  rw [segment,mem_Icc,abs_le]
  exact_mod_cast Iff.rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem travel_index (Z : B.Routing) (i : B.Incident) (k : ℤ) :
    |(k:ℝ)| ≤ L * (‖indexReal ((Z.point i k).val - i.1.val)‖ + 2) := by
  let p := Z.point i k
  have hm := mesh_pos S
  have hL := (S.patch 0).L_pos
  have h := Z.travel i 0 k
  rw [sub_zero,zpow_zero,Equiv.Perm.one_apply] at h
  change _ ≤ L * l1 (B.u p - B.u i.1) at h
  have hb : l1 (B.cellPoint p - B.cellPoint i.1) ≤
      2 * ‖indexReal (p.val - i.1.val)‖ + 4 := by
    have hh := l1_triangle (B.cellPoint p) (indexReal p) (B.cellPoint i.1)
    have ht := l1_triangle (indexReal p) (indexReal i.1) (B.cellPoint i.1)
    rw [← indexReal_sub,← neg_sub (B.cellPoint i.1) (indexReal i.1),l1_neg] at ht
    linarith only [ht,hh,B.cell_error p,B.cell_error i.1,l1_le_norm (indexReal (p.val-i.1.val))]
  have he : l1 (B.u p - B.u i.1) = mesh L a * l1 (B.cellPoint p - B.cellPoint i.1) := by
    rw [cellPoint,cellPoint,← smul_sub,l1_scale,abs_of_pos (inv_pos.mpr hm),
      mul_inv_cancel_left₀ hm.ne']
  rw [he] at h
  apply le_of_mul_le_mul_right _ (S.patch 0).sep_pos
  exact h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hm.le)
    hL.le).trans_eq (by unfold mesh p; ring))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def stepBound (L : ℝ) (K J : ℕ) := ⌈L*(K+(J:ℝ)+2)⌉₊
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem travel_box (Z : B.Routing) {i : B.Incident} {k : ℤ}
    (hR : 0 < w.R) (hi : i.1 ∈ w.nodes B K) (hp : Z.point i k ∈ w.nodes B J) :
    k ∈ segment (stepBound L K J * w.R) := by
  have h := travel_index Z i k
  have hh := mem_box_add (mem_nodes.mp hp) (mem_box_comm.mp (mem_nodes.mp hi))
  have hl := index_le.mpr hh
  rw [inside,Nat.cast_mul]
  apply h.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg w.R))
  have ht : (1:ℝ) ≤ w.R := by exact_mod_cast hR
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (S.patch 0).L_pos.le
  push_cast at hl
  linarith only [hl,ht]

end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepOrbit
end
end
