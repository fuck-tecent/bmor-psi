import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.ProductTests
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SliceRational
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.IntegerEstimate

open Finset Filter Topology MeasureTheory

namespace BilateralAnchor.Cost

def sliceStart (M : ℕ) := M / 4 + 1

def sliceLast (M : ℕ) := (3*M - 1) / 4

private theorem slice_riemann_cells (f : ℝ → ℂ) (hf : Continuous f) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ i j : ℕ, i ≤ j → j ≤ M →
      ‖(∑ k ∈ Ico i j, f ((k:ℝ)/M))/(M:ℂ) -
        (∫ t : ℝ in (i:ℝ)/M..(j:ℝ)/M, f t)‖ ≤ ε := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (hf.continuousOn (s := Set.Icc (0:ℝ) 1))
  obtain ⟨δ,hδ,hs⟩ := Metric.uniformContinuousOn_iff.mp huc ε he
  filter_upwards [eventually_gt_atTop (0:ℕ), tendsto_natCast_atTop_atTop.eventually_gt_atTop (1/δ)]
    with M hM hlarge i j hij hj
  have hp : 0 < (M:ℝ) := by positivity
  have hmesh : 1/(M:ℝ) < δ := by
    rw [div_lt_iff₀ hp, mul_comm]
    exact (div_lt_iff₀ hδ).mp hlarge
  let a (k : ℕ) := (k:ℝ)/M
  have hk (k : ℕ) (hm : k ∈ Ico i j) :
      ‖f (a k) / (M:ℂ) - (∫ t in a k..a (k+1), f t)‖ ≤ ε * (1/(M:ℝ)) := by
    have ha : 0 ≤ a k := by unfold a; positivity
    have hb : a (k+1) ≤ 1 := by
      unfold a
      rw [div_le_iff₀ hp, one_mul]
      exact Nat.cast_le.mpr (le_trans (mem_Ico.mp hm).2 hj)
    have hgap : a (k+1) - a k = 1/(M:ℝ) := by unfold a; push_cast; ring
    have hc : a k ≤ a (k+1) := sub_nonneg.mp (hgap.symm ▸ (by positivity : 0 ≤ 1/(M:ℝ)))
    have hi : f (a k) / (M:ℂ) = (∫ _ in a k..a (k+1), f (a k)) := by
      rw [intervalIntegral.integral_const, hgap, Complex.real_smul, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_natCast]
      ring
    rw [hi, ← intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=ε) ?_).trans_eq ?_
    · intro t ht
      rw [Set.uIoc_of_le hc] at ht
      have hdist : dist (a k) t < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.1.le)]
        linarith [ht.2]
      rw [← dist_eq_norm]
      exact (hs _ ⟨ha,hc.trans hb⟩ _ ⟨ha.trans ht.1.le, ht.2.trans hb⟩ hdist).le
    · rw [abs_of_nonneg (sub_nonneg.mpr hc),hgap]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals_Ico (a:=a) hij
    (fun _ _ => hf.intervalIntegrable _ _ (μ:=volume))
  change ‖(∑ k ∈ Ico i j, f (a k))/(M:ℂ) - (∫ t in a i..a j, f t)‖ ≤ ε
  rw [← hsum, Finset.sum_div, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum hk).trans ?_)
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
  refine (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((Nat.sub_le j i).trans hj)) (by positivity)).trans_eq ?_
  field_simp

theorem slice_riemann (f : ℝ → ℂ) (hf : Continuous f) (hb : ∀ t, ‖f t‖ ≤ 1) :
    Tendsto (fun M : ℕ =>
      (∑ k ∈ Icc (sliceStart M) (sliceLast M), f ((k:ℝ)/M))/(M:ℂ))
      atTop (𝓝 (∫ t : ℝ in (1/4:ℝ)..3/4, f t)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [eventually_ge_atTop (8:ℕ), slice_riemann_cells f hf (ε/2) (half_pos he),
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (4/ε)] with M hm hc he'
  let i := sliceStart M
  let j := sliceLast M + 1
  have hi : M ≤ 4*i ∧ 4*i ≤ M+4 := by unfold i sliceStart; omega
  have hj : 3*M ≤ 4*j ∧ 4*j ≤ 3*M+4 := by unfold j sliceLast; omega
  have hM : 0 < (M:ℝ) := by positivity
  have hu := hc i j (by omega) (by omega)
  have ha : (1:ℝ)/M < ε/4 := by
    rw [div_lt_div_iff₀ hM (by norm_num)]
    linarith [(div_lt_iff₀ he).mp he']
  have h₁ : |(i:ℝ)/M - 1/4| < ε/4 := by
    refine lt_of_le_of_lt ?_ ha
    rw [abs_le, ← neg_div, le_sub_iff_add_le, sub_le_iff_le_add]
    have h : (M:ℝ) ≤ 4*i ∧ 4*(i:ℝ) ≤ M+4 := by exact_mod_cast hi
    constructor <;> field_simp <;> linarith [h.1,h.2]
  have h₂ : |(j:ℝ)/M - 3/4| < ε/4 := by
    refine lt_of_le_of_lt ?_ ha
    rw [abs_le, ← neg_div, le_sub_iff_add_le, sub_le_iff_le_add]
    have h : 3*(M:ℝ) ≤ 4*j ∧ 4*(j:ℝ) ≤ 3*M+4 := by exact_mod_cast hj
    constructor <;> field_simp <;> linarith [h.1,h.2]
  have heq : Icc (sliceStart M) (sliceLast M) = Ico i j := by
    ext; simp [i,j]
  have hb' (a b : ℝ) : ‖∫ t in a..b, f t‖ ≤ |b-a| := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b)
      (f:=f) (C:=1) (fun t _ => hb t)
  rw [dist_eq_norm,heq]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (lt_of_le_of_lt (add_le_add hu
    (le_refl _)) ?_)
  have hsum (a b c : ℝ) := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable a b (μ:=volume)) (hf.intervalIntegrable b c (μ:=volume))
  rw [← hsum ((i:ℝ)/M) (1/4) ((j:ℝ)/M), ← hsum (1/4) (3/4) ((j:ℝ)/M),
    show ∀ A B C : ℂ, A + (B + C) - B = A + C by intros; ring]
  have hh := (norm_add_le _ _).trans (add_le_add (hb' ((i:ℝ)/M) (1/4)) (hb' (3/4) ((j:ℝ)/M)))
  rw [abs_sub_comm (1/4:ℝ)] at hh
  linarith

end BilateralAnchor.Cost

open Finset Filter Topology
namespace BilateralAnchor.Cost

noncomputable def sliceWaveCost (m : ℤ) : ℝ := 1 + 10 * ((m.natAbs+1:ℕ):ℝ)

theorem slice_wave_gap (M : ℕ) [NeZero M] (m : ℤ) :
    (M:ℝ) * ‖1 - ZMod.stdAddChar (m:ZMod M)‖ ≤ 10 * ((m.natAbs+1:ℕ):ℝ) := by
  apply spec_near_raw
  let r := (m:ZMod M)
  have he : ((r.val:ℤ):ZMod M) = (m:ZMod M) := by rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  obtain ⟨a,ha⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  have hv : (1:ℤ) * r.val - (-a)*M = m := by linarith
  intro h
  have hh := h (-a)
  rw [hv, Nat.cast_add, Nat.cast_one, Int.natCast_natAbs] at hh
  omega

theorem slice_wave_eq (d : specFrame) (m : ℤ) {n : ℕ} (hn : n < d.M) :
    ZMod.stdAddChar ((n:ZMod d.M) * (m:ZMod d.M)) = specWave ((n:ℝ)/d.M * m) := by
  have h := spec_base_phase d m 0 1 (one_dvd _) (n:ZMod d.M)
  simpa only [specFrame.eval_base, ZMod.val_natCast_of_lt hn, zero_mul,Nat.cast_zero,
    Nat.cast_one, add_zero, mul_zero, div_one, show specWave 0 = 1 by simp [specWave], mul_one]
    using h

theorem slice_wave_abel (d : specFrame) (m : ℤ) {l u : ℕ} (hl : l ≤ u) (hu : u < d.M)
    (f : ℕ → ℝ) {E : ℝ} (he : 0 ≤ E) (hap : ∀ v ∈ Icc l u, |∑ n ∈ Icc l v, f n| ≤ E) :
    ‖∑ n ∈ Icc l u, (f n:ℂ) * specWave ((n:ℝ)/d.M * m)‖ ≤ sliceWaveCost m * E := by
  have h := near_interval l u 1 d.M (by decide) hl (m:ZMod d.M) f E he (by
    intro v hv y hy
    have hy' : y = 0 := by simpa using hy
    simpa [hy',Nat.mod_one] using hap v hv)
  have hn : ((u+1-l:ℕ):ℝ) ≤ d.M := Nat.cast_le.mpr (by omega)
  simp only [Nat.cast_one,one_mul] at h
  have ht := (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans (slice_wave_gap d.M m)
  refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl ht) he))
  exact congrArg norm (sum_congr rfl fun n hn =>
    congrArg ((f n:ℂ) * ·) (slice_wave_eq d m ((mem_Icc.mp hn).2.trans_lt hu)).symm)

theorem slice_filter_inner (M : ℕ) [NeZero M] :
    ((range M).filter (fun n => M < 4*n ∧ 4*n < 3*M)) =
      Icc (sliceStart M) (sliceLast M) := by
  ext n
  simp only [mem_filter, mem_range, mem_Icc, sliceStart, sliceLast]
  omega

theorem slice_inner_sum {q : ℕ} (d : specFrame) (j : Bool) (m : ℤ) (b : ZMod q)
    (f : ℕ → ℝ) :
    d.progression (specCut (fun y => f (specIndex d j y))) m b =
      (∑ n ∈ Icc (sliceStart d.M) (sliceLast d.M),
        ((if (n:ZMod q) = b then f (if j then d.N-(d.t+n) else d.t+n) else 0 : ℝ):ℂ) *
          specWave ((n:ℝ)/d.M*m))/(d.M:ℂ) := by
  let g (n : ℕ) : ℂ := ((if (n:ZMod q) = b then
    f (if j then d.N-(d.t+n) else d.t+n) else 0 : ℝ):ℂ) * specWave ((n:ℝ)/d.M*m)
  rw [specFrame.progression, ← slice_filter_inner, sum_filter]
  refine congrArg (· / (d.M:ℂ)) ?_
  rw [← spec_sum_val d.M (fun n => if d.M < 4*n ∧ 4*n < 3*d.M then g n else 0)]
  refine sum_congr rfl fun y _ => ?_
  unfold specCut specInner specIndex g
  split_ifs <;> simp

end BilateralAnchor.Cost

open Finset

namespace BilateralAnchor.Cost

variable {x X i k q : ℕ} {d : specFrame} {j : Bool} {s E : ℝ} {f : ℕ → ℝ}

def slicePosition (d : specFrame) (j : Bool) (n : ℕ) : ℕ :=
  if j then d.N - (d.t+n) else d.t+n

def sliceResidue (d : specFrame) (j : Bool) {q : ℕ} (b : ZMod q) : ZMod q :=
  if j then (d.N:ZMod q) - d.t - b else (d.t:ZMod q) + b

theorem slicePosition_spec (d : specFrame) (j : Bool) (y : ZMod d.M) :
    specIndex d j y = slicePosition d j y.val := rfl

private theorem slicePosition_residue [NeZero q] (b : ZMod q) {n : ℕ} (hn : n < d.M) :
    slicePosition d j n % q = (sliceResidue d j b).val ↔ (n:ZMod q) = b := by
  have ht : d.t + n ≤ d.N := by have := d.ready.2.2.2.1; omega
  rw [← ZMod.val_natCast, (ZMod.val_injective q).eq_iff]
  cases j
  · simp [slicePosition, sliceResidue]
  · simp only [slicePosition, sliceResidue, ite_true, Nat.cast_sub ht, Nat.cast_add,
      ← sub_sub, sub_right_inj]

theorem slice_position_sum [NeZero q] (b : ZMod q) (f : ℕ → ℝ)
    (hik : i ≤ k) (hk : k < d.M) (j : Bool) :
    (∑ n ∈ Icc i k with ((n:ℕ):ZMod q) = b, f (slicePosition d j n)) =
      ∑ n ∈ Icc (slicePosition d j (if j then k else i))
        (slicePosition d j (if j then i else k)) with n % q = (sliceResidue d j b).val, f n := by
  have ht := d.ready.2.2.2.1
  refine sum_bij (fun n _ => slicePosition d j n) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn
    obtain ⟨hm,hb⟩ := mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hm
    refine mem_filter.mpr ⟨mem_Icc.mpr ?_,(slicePosition_residue b (h₂.trans_lt hk)).mpr hb⟩
    cases j <;> simp [slicePosition] <;> omega
  · intro n hn m hm he
    have hn' := mem_Icc.mp (mem_filter.mp hn).1
    have hm' := mem_Icc.mp (mem_filter.mp hm).1
    cases j <;> simp [slicePosition] at he <;> omega
  · intro n hn
    obtain ⟨hm,hb⟩ := mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hm
    let r := if j then d.N - d.t - n else n-d.t
    have hr : i ≤ r ∧ r ≤ k ∧ slicePosition d j r = n := by
      cases j <;> simp [r,slicePosition] at h₁ h₂ ⊢ <;> omega
    refine ⟨r,mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.1,hr.2.1⟩,?_⟩,hr.2.2⟩
    exact (slicePosition_residue (j:=j) b (hr.2.1.trans_lt hk)).mp (by rw [hr.2.2,hb])

noncomputable def sliceFactor (d : specFrame) (j : Bool) {q : ℕ} [NeZero q] (b : ZMod q) : ℝ :=
  if (sliceResidue d j b).val.Coprime q then 1 / (q.totient:ℝ) else 0

theorem sliceFactor_bounds (d : specFrame) (j : Bool) [NeZero q] (b : ZMod q) :
    0 ≤ sliceFactor d j b ∧ sliceFactor d j b ≤ 1 := by
  rw [sliceFactor]
  split
  · exact ⟨by positivity, div_le_self zero_le_one (by
      exact_mod_cast (show 1 ≤ q.totient from Nat.totient_pos.mpr (NeZero.pos q)))⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem slice_position_ap [NeZero q] (b : ZMod q)
    (hwin : ∀ y, specIndex d j y ∈ Ioc x X)
    (h : SliceCharacters x X q E f s) (hs : SliceUnits x X q f)
    (hik : i ≤ k) (hk : k < d.M) :
    |(∑ n ∈ Icc i k, ((if (n:ZMod q) = b then f (slicePosition d j n) else 0)
      - s * sliceFactor d j b))| ≤ E := by
  have ht := d.ready.2.2.2.1
  let l := slicePosition d j (if j then k else i)
  let u := slicePosition d j (if j then i else k)
  have hw (n : ℕ) (hn : n < d.M) : slicePosition d j n ∈ Ioc x X := by
    simpa only [slicePosition_spec, ZMod.val_natCast_of_lt hn] using hwin (n:ZMod d.M)
  have hl : x < l := (mem_Ioc.mp (hw _ (by split <;> omega))).1
  have hu : u ≤ X := (mem_Ioc.mp (hw _ (by split <;> omega))).2
  have hb : l ≤ u ∧ u+1-l = k+1-i := by
    cases j <;> simp [l,u,slicePosition] <;> omega
  have hm := h.ap hs (l:=l-1) (u:=u) (by omega) (by omega) hu (NeZero.pos q) le_rfl
    (sliceResidue d j b).val (ZMod.val_lt _)
  have hi : Ioc (l-1) u = Icc l u := by ext; simp only [mem_Ioc,mem_Icc]; omega
  rw [hi, show u-(l-1) = k+1-i by omega] at hm
  rw [sum_sub_distrib, ← sum_filter, slice_position_sum b f hik hk j, sum_const,
    nsmul_eq_mul,Nat.card_Icc,sliceFactor]
  by_cases he : (sliceResidue d j b).val.Coprime q
  · rw [ite_eq_left he] at hm ⊢
    simpa only [div_eq_mul_inv, one_mul, mul_assoc, l, u] using hm
  · rw [ite_eq_right he] at hm ⊢
    simpa only [mul_zero,l,u] using hm

end BilateralAnchor.Cost

open Finset Filter Topology

namespace BilateralAnchor.Cost

variable {x X q : ℕ} {d : specFrame} {j : Bool} {s ε : ℝ} {f : ℕ → ℝ}

noncomputable def sliceTrace (m : ℤ) (M : ℕ) : ℂ :=
  (∑ n ∈ Icc (sliceStart M) (sliceLast M), specWave ((n:ℝ)/M*m))/(M:ℂ)

theorem sliceTrace_tendsto (m : ℤ) : Tendsto (sliceTrace m) atTop
    (𝓝 (∫ t : ℝ in (1/4:ℝ)..3/4, specWave (t*m))) :=
  slice_riemann (fun t => specWave (t*m)) (specWave_continuous.comp
    (continuous_id.mul continuous_const)) (fun t => (norm_specWave (t*m)).le)

theorem slice_trace_control (m : ℤ) [NeZero q] (b : ZMod q) (hM : 8 ≤ d.M)
    (he : 0 < ε) (hwin : ∀ y, specIndex d j y ∈ Ioc x X)
    (h : SliceCharacters x X q (ε * H d.N) f s) (hs : SliceUnits x X q f) :
    ‖d.progression (specCut (fun y => f (specIndex d j y))) m b -
      (s:ℂ) * sliceTrace m d.M * (sliceFactor d j b:ℂ)‖ ≤ sliceWaveCost m * ε := by
  let F (n : ℕ) : ℝ := if (n:ZMod q) = b then f (slicePosition d j n) else 0
  let A := sliceStart d.M
  let B := sliceLast d.M
  have hab : A ≤ B := by unfold A B sliceStart sliceLast; omega
  have hb : B < d.M := by unfold B sliceLast; omega
  have ha := slice_wave_abel d m hab hb (fun n => F n - s * sliceFactor d j b)
    (show 0 ≤ ε * H d.N by positivity) (fun v hv =>
      slice_position_ap b hwin h hs (mem_Icc.mp hv).1 ((mem_Icc.mp hv).2.trans_lt hb))
  have heq : d.progression (specCut (fun y => f (specIndex d j y))) m b -
      (s:ℂ) * sliceTrace m d.M * (sliceFactor d j b:ℂ) =
      (∑ n ∈ Icc A B, ((F n - s * sliceFactor d j b : ℝ):ℂ) *
        specWave ((n:ℝ)/d.M*m))/(d.M:ℂ) := by
    rw [slice_inner_sum, sliceTrace, ← mul_div_assoc, div_mul_eq_mul_div,
      ← sub_div, mul_sum, sum_mul, ← sum_sub_distrib]
    refine congrArg (· / (d.M:ℂ)) (sum_congr rfl fun n _ => ?_)
    rw [Complex.ofReal_sub, Complex.ofReal_mul, sub_mul, mul_right_comm (s:ℂ)]
    rfl
  have hd : (H d.N:ℝ) ≤ d.M := Nat.cast_le.mpr (by have := d.ready.2.1; omega)
  rw [heq, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  have hc : 0 ≤ sliceWaveCost m := by unfold sliceWaveCost; positivity
  exact ha.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hd (by positivity))

end BilateralAnchor.Cost

open Finset Filter Topology

namespace BilateralAnchor.Cost

theorem slice_size_tendsto : Tendsto (fun d : specFrame => d.M) specAlmost atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [specAlmost.large (height_tendsto.eventually_ge_atTop b)] with d hd
  have h := d.ready.2.1
  change b ≤ H d.N at hd
  omega

theorem slice_prediction (d : specFrame) (j : Bool) (s : ℝ) (m : ℤ)
    {q : ℕ} [NeZero q] (b : ZMod q) :
    specPrediction (d.offset j) s m b =
      (s:ℂ) * (∫ y : ℝ in (1/4:ℝ)..3/4, specWave (y*m)) * (sliceFactor d j b:ℂ) := by
  have he : specLocalProd (specSingle (specBad (d.offset j))) q b / (q:ℝ) =
      sliceFactor d j b := slice_local_prod d j b
  rw [specPrediction, ← he, Complex.ofReal_div, Complex.ofReal_natCast, mul_div_assoc]

/-- Progression estimates on all prefixes imply the fixed archimedean and
residue tests on the inner half of the frame, including reflected frames. -/
theorem slice_singleTest {f : (N : ℕ) → ℕ → ℝ} {s : ℝ} (j : Bool)
    (h : ∀ ε : ℝ, 0 < ε → ∀ q : ℕ, 0 < q → ∀ᶠ d in specAlmost,
      ∃ x ∈ Icc (d.N/5) (4*d.N/5),
      (∀ y, specIndex d j y ∈ Ioc x (x+1100*H d.N)) ∧
      SliceCharacters x (x+1100*H d.N) q (ε*H d.N) (f d.N) s ∧
      SliceUnits x (x+1100*H d.N) q (f d.N)) :
    specSingleTest j (fun d => specCut (fun y => f d.N (specIndex d j y))) s := by
  intro m q _ b ε he
  let η := ε/2 / sliceWaveCost m
  have hp : 0 < sliceWaveCost m := by unfold sliceWaveCost; positivity
  have hη : 0 < η := div_pos (half_pos he) hp
  have ht := ((sliceTrace_tendsto m).comp slice_size_tendsto).const_mul (s:ℂ)
  filter_upwards [h η hη q (NeZero.pos q), slice_size_tendsto.eventually_ge_atTop 8,
    Metric.tendsto_nhds.mp ht _ (half_pos he)] with d hd hm hr _
  obtain ⟨x,_,hwin,hchar,hs⟩ := hd
  change 8 ≤ d.M at hm
  have he₁ := slice_trace_control m b hm hη hwin hchar hs
  have he₂ : sliceWaveCost m * η = ε/2 := by unfold η; field_simp
  rw [he₂] at he₁
  rw [slice_prediction]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add he₁ ?_).trans_eq (add_halves ε))
  rw [← sub_mul, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans ?_
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sliceFactor_bounds d j b).1]
    exact (sliceFactor_bounds d j b).2
  · rw [dist_eq_norm] at hr
    exact hr.le

end BilateralAnchor.Cost

namespace BilateralAnchor.Cost

theorem atoms_done : atomTests := by
  intro a b c hj j
  exact slice_singleTest (f:=atomFn a b c) j (atom_frames hj j)

end BilateralAnchor.Cost
