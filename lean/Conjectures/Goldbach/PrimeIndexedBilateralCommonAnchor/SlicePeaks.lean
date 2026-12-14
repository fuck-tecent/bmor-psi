import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SliceTest
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.TwistExtraction
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SliceRational

open Finset Filter
namespace BilateralAnchor.Cost

def sliceTurn {M : ℕ} (j : Bool) (r : ZMod M) := if j then -r else r

def sliceShift (d : specFrame) (j : Bool) (r : ZMod d.M) :=
  if j then ((d.N:ZMod d.M)-d.t)*r else -(d.t:ZMod d.M)*r

theorem slice_turn_min {M : ℕ} (j : Bool) (r : ZMod M) (q : ℕ) :
    min (q • sliceTurn j r).val (-(q • sliceTurn j r)).val =
      min (q • r).val (-(q • r)).val := by
  cases j
  · rfl
  · simp only [sliceTurn,ite_true,smul_neg,neg_neg,min_comm]

private theorem slice_shift_eq (d : specFrame) (j : Bool) (r : ZMod d.M) (n : ℕ) (hn : n < d.M) :
    ((slicePosition d j n:ℕ):ZMod d.M) * sliceTurn j r + sliceShift d j r = (n:ZMod d.M)*r := by
  have ht : d.t+n ≤ d.N := by have := d.ready.2.2.2.1; omega
  cases j <;> simp only [slicePosition,sliceTurn,sliceShift,Bool.false_eq_true,
    ite_true,ite_false,Nat.cast_sub ht,Nat.cast_add] <;> ring

private theorem slice_peak_reindex (d : specFrame) (j : Bool) (r : ZMod d.M) (f : ℕ → ℝ)
    {i k : ℕ} (hik : i ≤ k) (hk : k < d.M) :
    (∑ n ∈ Icc i k, (f (slicePosition d j n) : ℂ) * ZMod.stdAddChar ((n:ZMod d.M)*r)) =
      arcSum (sliceTurn j r) f (slicePosition d j (if j then k else i))
        (slicePosition d j (if j then i else k)) * ZMod.stdAddChar (sliceShift d j r) := by
  have ht := d.ready.2.2.2.1
  rw [arcSum, sum_mul]
  refine sum_bij (fun n _ => slicePosition d j n) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
    cases j <;> simp [slicePosition] <;> omega
  · intro n hn m hm he
    have hn' := mem_Icc.mp hn
    have hm' := mem_Icc.mp hm
    cases j <;> simp [slicePosition] at he <;> omega
  · intro n hn
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
    let s := if j then d.N - d.t - n else n - d.t
    refine ⟨s,?_⟩
    cases j <;> simp [s,slicePosition] at h₁ h₂ ⊢ <;> omega
  · intro n hn
    rw [mul_assoc, ← AddChar.map_add_eq_mul, slice_shift_eq d j r n ((mem_Icc.mp hn).2.trans_lt hk)]

theorem slice_peak_norm (d : specFrame) (j : Bool) (r : ZMod d.M) (f : ℕ → ℝ)
    (hM : 8 ≤ d.M) :
    ‖specHat (specCut (fun y => f (specIndex d j y))) r‖ =
      ‖arcSum (sliceTurn j r) f
        (slicePosition d j (if j then sliceLast d.M else sliceStart d.M))
        (slicePosition d j (if j then sliceStart d.M else sliceLast d.M))‖ / (d.M:ℝ) := by
  have hik : sliceStart d.M ≤ sliceLast d.M := by unfold sliceStart sliceLast; omega
  have hk : sliceLast d.M < d.M := by unfold sliceLast; omega
  let g (n : ℕ) := (f (slicePosition d j n):ℂ) * ZMod.stdAddChar ((n:ZMod d.M)*r)
  have he : (∑ y : ZMod d.M, (specCut (fun z => f (specIndex d j z)) y : ℂ) *
      ZMod.stdAddChar (y*r)) = ∑ n ∈ Icc (sliceStart d.M) (sliceLast d.M), g n := by
    rw [← slice_filter_inner,sum_filter,← spec_sum_val d.M (fun n =>
      if d.M < 4*n ∧ 4*n < 3*d.M then g n else 0)]
    refine sum_congr rfl fun y _ => ?_
    simp only [specCut,g,slicePosition_spec,ZMod.natCast_zmod_val]
    by_cases hy : d.M < 4*y.val ∧ 4*y.val < 3*d.M
    · rw [ite_eq_left (show specInner y from hy), ite_eq_left hy]
    · rw [ite_eq_right (show ¬specInner y from hy), ite_eq_right hy, Complex.ofReal_zero, zero_mul]
  rw [specHat, he, norm_div, Complex.norm_natCast]
  unfold g
  rw [slice_peak_reindex d j r f hik hk, norm_mul,
    show ‖ZMod.stdAddChar (sliceShift d j r)‖ = 1 from Circle.norm_coe _, mul_one]

end BilateralAnchor.Cost

open Finset Filter

namespace BilateralAnchor.Cost

theorem signed_peaks_of_intervals (h : ∀ ε : ℝ, 0 < ε → ∃ B : ℕ,
    ∀ᶠ d in specAlmost, ∀ j : Bool, ∃ x : ℕ,
      (∀ y, specIndex d j y ∈ Ioc x (x+1050*H d.N)) ∧
      ∀ l u : ℕ, x ≤ l → l ≤ u → u ≤ x + 1050*H d.N → ∀ r : ZMod d.M,
        ε * H d.N ≤ ‖arcSum r (specSigned d.N) (l+1) u‖ →
          ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ min (q • r).val (-(q • r)).val ≤ B) : signedPeaks := by
  intro ε he
  obtain ⟨B,hB⟩ := h ε he
  refine ⟨B,?_⟩
  filter_upwards [hB,slice_size_tendsto.eventually_ge_atTop 8] with d hd hM j r hr
  change 8 ≤ d.M at hM
  obtain ⟨x,hwin,hx⟩ := hd j
  let i := sliceStart d.M
  let k := sliceLast d.M
  have hik : i ≤ k := by unfold i k sliceStart sliceLast; omega
  have hk : k < d.M := by unfold k sliceLast; omega
  have ht := d.ready.2.2.2.1
  let a := slicePosition d j (if j then k else i)
  let b := slicePosition d j (if j then i else k)
  have hw (n : ℕ) (hn : n < d.M) :
      slicePosition d j n ∈ Ioc x (x+1050*H d.N) := by
    simpa only [slicePosition_spec, ZMod.val_natCast_of_lt hn] using hwin (n:ZMod d.M)
  have ha : x < a := (mem_Ioc.mp (hw _ (by split <;> omega))).1
  have hb : b ≤ x+1050*H d.N := (mem_Ioc.mp (hw _ (by split <;> omega))).2
  have hab : a ≤ b := by cases j <;> simp [a,b,slicePosition] <;> omega
  have hr' := hx (a-1) b (by omega) (by omega) hb (sliceTurn j r)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at hr'
  have hm : (H d.N:ℝ) ≤ d.M := Nat.cast_le.mpr (by have := d.ready.2.1; omega)
  rw [specFrame.signed, slice_peak_norm d j r _ hM,
    le_div_iff₀ (by positivity : (0:ℝ) < d.M)] at hr
  obtain ⟨q,hq,hq',hqr⟩ := hr' ((mul_le_mul_of_nonneg_left hm he.le).trans hr)
  exact ⟨q,hq,hq',by rwa [slice_turn_min] at hqr⟩

end BilateralAnchor.Cost

open Finset

namespace BilateralAnchor.Cost

variable {M N x l u B : ℕ} [NeZero M]

theorem slice_farey_phase (r : ZMod M) (n : ℕ) :
    Farey.phase n (((r.val:ℝ)/M:ℝ) : Farey.Arc) =
      ZMod.stdAddChar ((n:ZMod M)*r) := by
  rw [Farey.phase, ← ZMod.toAddCircle_natCast, ZMod.natCast_zmod_val,
    ← map_nsmul, nsmul_eq_mul]
  rfl

theorem slice_farey_gap (x : Farey.Arc) :
    ‖(AddCircle.toCircle x:ℂ) - 1‖ ≤ 10 * ‖x‖ := by
  obtain ⟨a,ha,he⟩ := Farey.representative x
  have hh : (AddCircle.toCircle x:ℂ) = Linear.wave a := by
    simpa only [Farey.phase,one_smul,Nat.cast_one,one_mul,ha] using Linear.farey_wave 1 a
  have hw : Linear.wave a = Complex.exp (Complex.I * ((2 * Real.pi * a:ℝ):ℂ)) := by
    rw [Linear.wave]
    push_cast
    ring_nf
  rw [hh,hw]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi),he]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (norm_nonneg _)

theorem slice_interval_wave (r : ZMod M) (f : ℕ → ℝ) :
    Linear.intervalSum (Ioc l u) ((r.val:ℝ)/M) f = arcSum r f (l+1) u := by
  rw [Linear.intervalSum,arcSum,show Ioc l u = Icc (l+1) u by ext; simp]
  exact sum_congr rfl fun n _ => by rw [← Linear.farey_wave,slice_farey_phase]

theorem slice_minor_near (h : ∀ α : ℝ, Farey.far N (H N) B (α : Farey.Arc) →
      ‖Linear.intervalSum (Ioc l u) α (specSigned N)‖ ≤ (H N:ℝ)/Real.log N)
    (hh : 0 < (H N:ℝ)) (r : ZMod M)
    (hp : (H N:ℝ)/Real.log N < ‖arcSum r (specSigned N) (l+1) u‖)
    (Q : ℝ) (hQ : 10 ≤ Q) (hB : Real.log N^B ≤ Q) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ Q ∧
      (H N:ℝ) * ‖1 - ZMod.stdAddChar ((q:ZMod M)*r)‖ ≤ Q^3 := by
  let z : Farey.Arc := (((r.val:ℝ)/M:ℝ):Farey.Arc)
  have hn : ¬ Farey.far N (H N) B z := by
    intro he
    apply hp.not_ge
    rw [← slice_interval_wave]
    exact h _ he
  unfold Farey.far at hn
  push Not at hn
  obtain ⟨q,hq,hq'⟩ := hn
  obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp hq
  have hd : (q:ℝ) ≤ Real.log N^B := (Nat.cast_le.mpr hq₂).trans
    (Nat.floor_le (pow_nonneg (Real.log_natCast_nonneg _) _))
  refine ⟨q,hq₁,hd.trans hB,?_⟩
  rw [← slice_farey_phase,norm_sub_rev]
  have hv : ‖q • z‖ * (H N:ℝ) ≤ Q := ((le_div_iff₀ hh).mp hq').trans hB
  refine (mul_le_mul_of_nonneg_left (slice_farey_gap (q • z)) hh.le).trans ?_
  have hu : Q^2 ≤ Q^3 := pow_le_pow_right₀ (by linarith) (by decide)
  exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right hQ (show 0 ≤ Q by linarith)] :
    (H N:ℝ) * (10 * ‖q • z‖) ≤ Q^2) hu

end BilateralAnchor.Cost

open Finset Filter
namespace BilateralAnchor.Cost
open Mellin

theorem slice_short_frame {P : ℕ → ℕ → Prop}
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ, (S.card:ℝ) ≤ δ*N ∧
      ∀ x ∈ Icc (N/4) (3*N/4), x ∉ S → P N x) (j : Bool) :
    ∀ᶠ d in specAlmost, ∃ x : ℕ, (∀ y, specIndex d j y ∈ Ioc x (x+1050*H d.N)) ∧
      P d.N x := by
  intro δ hδ
  filter_upwards [h δ hδ,mesh_size 1,eventually_ge_atTop 60] with N ht hs hn _
  obtain ⟨S,hS,hgood⟩ := ht
  let f (x : ℕ) := if j then N - x - 1050*H N else x+1
  refine ⟨S.image f,(Nat.cast_le.mpr card_image_le).trans hS,?_⟩
  intro d hd hb he
  subst N
  have hh : 26400 * H d.N ≤ d.N := by exact_mod_cast hs.2.2.1
  have hm := d.ready.2.2.1
  have hm' : 0 < d.M := NeZero.pos _
  obtain ⟨ht₁,ht₂⟩ := mem_Icc.mp hb
  let x := if j then d.N - d.t - 1050*H d.N else d.t-1
  have hx : x ∈ Icc (d.N/4) (3*d.N/4) := by
    rw [mem_Icc]
    unfold x
    split <;> omega
  have hf : f x = d.t := by unfold f x; split <;> omega
  refine ⟨x,?_,hgood x hx fun h => he (mem_image.mpr ⟨x,h,hf⟩)⟩
  intro y
  have hy := y.val_lt
  rw [specIndex,mem_Ioc]
  unfold x
  split <;> omega

def sliceFarBound (B N x : ℕ) : Prop :=
  ∀ l u : ℕ, x ≤ l → l ≤ u → u ≤ x+1050*H N →
    ∀ α : ℝ, Farey.far N (H N) B (α : Farey.Arc) →
      ‖Linear.intervalSum (Ioc l u) α (specSigned N)‖ ≤ (H N:ℝ)/Real.log N

def sliceShort (B N x : ℕ) : Prop :=
  sliceFarBound B N x ∧
    SliceCharacters x (x+1100*H N) (Real.log N ^ (B+1)) ((H N:ℝ) / Real.log N ^ ((B+1)*4))
      (specSigned N) (signedDensity N x) ∧
    SliceUnits x (x+1100*H N) (Real.log N ^ (B+1)) (specSigned N)

theorem signedMinor.short (h : signedMinor) :
    ∃ B : ℕ, ∀ᶠ d in specAlmost, ∀ j : Bool, ∃ x : ℕ,
      (∀ y, specIndex d j y ∈ Ioc x (x+1050*H d.N)) ∧ sliceShort B d.N x := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,eventually_all.mpr fun j => slice_short_frame ?_ j⟩
  intro δ hδ
  filter_upwards [hB,signed_characters ((B+1)*4) (B+1),slice_log_grows.eventually_ge_atTop 1,
    slice_log_grows.eventually_ge_atTop (2/δ)] with N hm hc h₁ h₂
  obtain ⟨S,hS,hgood⟩ := hm
  obtain ⟨T,hT,hchar⟩ := hc
  have hlog : 0 < Real.log N := zero_lt_one.trans_le h₁
  refine ⟨S ∪ T,?_,?_⟩
  · have hn : Real.log N ≤ Real.log N ^ ((B+1)*4) := by
      simpa using (pow_le_pow_right₀ h₁ (show 1 ≤ (B+1)*4 by omega))
    refine (Nat.cast_le.mpr (card_union_le S T)).trans ?_
    rw [Nat.cast_add]
    refine (add_le_add hS (hT.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlog hn))).trans ?_
    rw [← two_mul, ← mul_div_assoc, div_le_iff₀ hlog, mul_right_comm δ]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀' hδ).mp h₂) (Nat.cast_nonneg _)
  · intro x hx hv
    obtain ⟨h₃,h₄⟩ := mem_Icc.mp hx
    exact ⟨hgood x hx (fun h => hv (mem_union_left _ h)),
      hchar x (mem_Icc.mpr (by omega)) (fun h => hv (mem_union_right _ h))⟩

end BilateralAnchor.Cost

open Finset Filter
namespace BilateralAnchor.Cost
open Mellin

noncomputable def sliceSignedCap : ℝ := 1210*(sliceCap*100)

theorem signed_peaks_of_minor (h : signedMinor) : signedPeaks := by
  obtain ⟨B,hB⟩ := h.short
  apply signed_peaks_of_intervals
  intro ε he
  have hc : 0 ≤ sliceSignedCap := by unfold sliceSignedCap sliceCap; positivity
  refine ⟨1100*sliceLimit sliceSignedCap ε,?_⟩
  filter_upwards [hB,specAlmost.large (mesh_size ((B+1)*5)),
    specAlmost.large (slice_log_grows.eventually_ge_atTop (2400*(1+sliceSignedCap)/ε)),
    specAlmost.large (slice_log_grows.eventually_gt_atTop (1/ε)),
    specAlmost.large (height_tendsto.eventually_gt_atTop 0)] with d hg hm hb hp hh j
  obtain ⟨x,hwin,hfar,hchar,hunits⟩ := hg j
  refine ⟨x,hwin,?_⟩
  intro l u hl hlu hu r hr
  let Q := Real.log d.N ^ (B+1)
  have h₁ : 330 ≤ Real.log d.N := hm.2.1
  have hlog : 0 < Real.log d.N := by linarith
  have hheight : 0 < (H d.N:ℝ) := Nat.cast_pos.mpr hh
  have hq : Real.log d.N ≤ Q := by
    simpa using pow_le_pow_right₀ (show 1 ≤ Real.log d.N by linarith) (show 1 ≤ B+1 by omega)
  have hq' : Real.log d.N ^ B ≤ Q := pow_le_pow_right₀ (by linarith) (Nat.le_succ B)
  have hQ : 10 ≤ Q := by linarith
  have hs : Q^5 ≤ (H d.N:ℝ) := by
    unfold Q
    rw [← pow_mul]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hm.2.2.2.1)
  have ht : 2400 * (1+sliceSignedCap) ≤ ε*Q :=
    (div_le_iff₀' he).mp (hb.trans hq)
  have hsmall : (H d.N:ℝ)/Real.log d.N < ε * H d.N := by
    rw [div_lt_iff₀ hlog, mul_right_comm]
    exact lt_mul_of_one_lt_left hheight ((div_lt_iff₀' he).mp hp)
  have hnear := slice_minor_near (hfar l u hl hlu hu) hheight r (hsmall.trans_le hr) Q hQ hq'
  have hn : ((u-l:ℕ):ℝ) ≤ 1100*(H d.N:ℝ) := by exact_mod_cast (show u-l ≤ 1100*H d.N by omega)
  have hM : (d.M:ℝ) ≤ 1100*(H d.N:ℝ) := by
    exact_mod_cast (show d.M ≤ 1100*H d.N by have := d.ready.2.2.1; omega)
  exact hchar.compress_val hunits hl hlu (by omega) (by linarith) hs (by rw [pow_mul])
    (signedDensity_bound d.N x) he ht hn hM r hnear hr

end BilateralAnchor.Cost
