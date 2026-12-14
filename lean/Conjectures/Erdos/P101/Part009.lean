import Mathlib
import Conjectures.Erdos.P101.Part008

/-
Part of the port of ThVerg/open-math-agents pull request 275917 (commit 0d405e1df0902c7aacd088d16ad724480742e6c1,
Apache License, Version 2.0), modified: comments removed and split into parts. See Conjectures.Erdos.P101.
-/


section SourceFiniteTraceRank

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace Rooted

variable {L a δ : ℝ} {S : Patches L a δ} (B : Rooted S)

def rawAt (q : Index) (n : ℕ) : Vec := lattice (mesh L a) (B.base n + q)

theorem rank_scaled (q : Index) {T : ℕ} (_ht : 0 < (T : ℝ)) (z : B.Node) :
    Tendsto (fun n => (mesh L a * (T : ℝ))⁻¹ • (B.rank z n - B.rawAt q n)) U
      (𝓝 (B.scaled q T z)) := by
  have he : B.scaled q T z =
      (mesh L a * (T : ℝ))⁻¹ • (B.u z - lattice (mesh L a) q) := by
    have hh : lattice (mesh L a) q = mesh L a • indexReal q := rfl
    rw [scaled,cellPoint,hh,mul_inv, mul_comm,← smul_smul, smul_sub (mesh L a)⁻¹,
      inv_smul_smul₀ (mesh_pos S).ne']
  rw [he]
  have hx := ((B.rank_limit z).sub_const (lattice (mesh L a) q)).const_smul
    (mesh L a * (T : ℝ))⁻¹
  simpa only [localRank,rawAt,lattice_add,sub_sub] using hx

namespace Drawing

variable {B} {D : S.Data} {G : Schedule D.tests} {A : Anchor B G}
    {Y : B.Drawing} {T : ℕ} {p : B.Node}

theorem Fence.visible (hf : Y.Fence A p T) (ht : 0 < (T : ℝ)) (hs : 0 < Y.scale A p T)
    {l : B.Carrier} (h : (Y.X p).2 = B.slope l * (Y.X p).1 + Y.offset l) :
    ∀ᶠ n in U, (S.patch n).near (mesh L a) (mesh L a*T) (B.labelSeq l n) (B.base n + p) := by
  obtain ⟨s,hpos,hlim,hX⟩ := Y.source
  let t := mesh L a * (T:ℝ)
  let d := fun n => B.evalRank l p n - B.rawAt p n
  let c := fun n => (l1 (d n))⁻¹
  let b := fun n => c n * t
  let u := fun n => c n • d n
  have hp : 0 < t := mul_pos (mesh_pos S) ht
  by_contra he
  have hd : ∀ᶠ n in U, t < l1 (d n) := by
    filter_upwards [Ultrafilter.eventually_not.mpr he] with n hn
    exact lt_of_not_ge fun hk => hn ⟨_,(S.patch n).horiz _ (B.z_mem p n),hk⟩
  have hc : ∀ᶠ n in U, 0 < c n := hd.mono fun _ hn => inv_pos.mpr (hp.trans hn)
  have heq : ∀ᶠ n in U, l1 (u n) = 1 := by
    filter_upwards [hc,hd] with n hn hk
    unfold u
    rw [l1_scale,abs_of_pos hn]
    exact inv_mul_cancel₀ (hp.trans hk).ne'
  have hb : ∀ᶠ n in U, |b n| ≤ 1 := by
    filter_upwards [hd,hc] with n hn hk
    unfold b
    rw [abs_of_pos (mul_pos hk hp)]
    unfold c
    rw [inv_mul_eq_div,div_le_one (hp.trans hn)]
    exact hn.le
  have hu := vec_limit (heq.mono fun _ hn => hn.le)
  have hv := limit_bounded hb
  apply hf p rfl (limit u) (limit b)
    (tendsto_nhds_unique_of_eventuallyEq (tendsto_l1 hu) tendsto_const_nhds heq)
    (le_of_tendsto hv.abs hb)
  intro z
  have hw := (hX z).sub (Y.eval_limit hpos hlim hX h)
  have hx := hw.const_smul (Y.scale A p T)⁻¹
  have hr := (hv.smul (B.rank_scaled p ht z)).sub hu
  have hl := tendsto_dot hx hr
  have hy : Y.actual A p T z - Y.actual A p T p =
      (Y.scale A p T)⁻¹ • (Y.X z - Y.X p) := by
    rw [actual,actual,view,view,← smul_sub,sub_sub_sub_cancel_right]
  rw [hy]
  apply ge_of_tendsto hl
  filter_upwards [hc] with n hn
  change 0 ≤ dot ((Y.scale A p T)⁻¹ • (B.rawView s z n - B.evalView s l p n))
    ((c n * t) • t⁻¹ • (B.rank z n - B.rawAt p n) -
      c n • (B.evalRank l p n - B.rawAt p n))
  rw [smul_smul,mul_assoc,mul_inv_cancel₀ hp.ne',mul_one,← smul_sub,
    sub_sub_sub_cancel_right,dot_left_scale,dot_right_scale]
  exact mul_nonneg (inv_pos.mpr hs).le (mul_nonneg hn.le (B.eval_mono hpos l p z n))

theorem Fence.count (hf : Y.Fence A p T) (ht : 0 < (T : ℝ)) (hs : 0 < Y.scale A p T)
    (I : Finset B.Carrier)
    (h : ∀ l ∈ I, (Y.X p).2 = B.slope l * (Y.X p).1 + Y.offset l) :
    ∀ᶠ n in U, I.card ≤ (S.patch n).visible (mesh L a) (mesh L a*T)
      ((S.patch n).siteIndex (B.z p n)) := by
  have hv := (eventually_all_finite I.finite_toSet).mpr fun l hl => hf.visible ht hs (h l hl)
  have hi : ∀ᶠ n in U, Set.InjOn (fun l => B.labelSeq l n) (↑I : Set B.Carrier) := by
    have he (l k : B.Carrier) : ∀ᶠ n in U, B.labelSeq l n = B.labelSeq k n → l = k := by
      by_cases hh : l = k
      · exact .of_forall fun _ _ => hh
      · exact (B.label_distinct hh).mono fun _ hn he => (hn he).elim
    filter_upwards [(eventually_all_finite I.finite_toSet).mpr fun l _ =>
      (eventually_all_finite I.finite_toSet).mpr fun k _ => he l k] with n hn
    exact fun l hl k hk => hn l hl k hk
  filter_upwards [hi,hv,B.record p] with n hn hk hp
  rw [← hp]
  exact card_le_card_of_injOn _ (fun l hl => mem_filter.mpr ⟨B.label_mem l n, hk l hl⟩) hn

end Drawing

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteTraceRank

section SourceFiniteTraceTail

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace Patches

open Rooted
variable {L a δ : ℝ} (S : Patches L a δ)

def visibleAt (T n : ℕ) (p : S.Sites n) : ℕ :=
  (S.patch n).visible (mesh L a) (mesh L a*T) ((S.patch n).siteIndex p)

def traceCost (L a δ : ℝ) (T : ℕ) :=
  (GraphPatch.countBound L (mesh L a) (mesh L a*T) : ℝ) / δ

include S in
theorem traceCost_nonneg (T : ℕ) : 0 ≤ traceCost L a δ T :=
  div_nonneg (Nat.cast_nonneg _) S.positive.le

theorem visible_bound (T n : ℕ) :
    (𝔼 p : S.Sites n, (S.visibleAt T n p : ℝ)) ≤ traceCost L a δ T := by
  let f := fun p : S.Sites n => (S.patch n).siteIndex p
  have hf : Function.Injective f := fun p q he =>
    Subtype.ext ((S.patch n).siteIndex_inj p.2 q.2 he)
  have he := (S.patch n).sum_visible (mesh_pos S) (mesh L a*T) (univ.image f)
  rw [sum_image hf.injOn] at he
  change ∑ p, S.visibleAt T n p ≤ _ at he
  have hn := S.positive
  have hh : (0 : ℝ) < Fintype.card (S.Sites n) := by positivity
  rw [Fintype.expect_eq_sum_div_card,traceCost,div_le_div_iff₀ hh hn,← Nat.cast_sum]
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr he) hn.le)
  rw [Nat.cast_mul,Nat.cast_pow,mul_assoc,mul_comm _ δ]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simpa only [Sites,Fintype.card_coe,GraphPatch.n] using S.dense n

def traceSites (T j : ℕ) : Mask S.Sites :=
  fun n p => ((dyad j)^2)⁻¹ < (S.visibleAt T n p : ℝ)

def traceCells (T j : ℕ) : Mask S.Cells := S.liftMask (S.traceSites T j)

theorem trace_bound (T j : ℕ) : ∀ᶠ n in U,
    freq (S.traceCells T j n) ≤ traceCost L a δ T * (dyad j)^2 := by
  filter_upwards with n
  rw [traceCells, S.freq_liftMask]
  apply (mul_le_of_le_one_left (freq_nonneg _) (S.fraction_le n)).trans
  have hp := dyad_pos j
  apply (freq_markov (show 0 < ((dyad j)^2)⁻¹ by positivity)
    (fun p => Nat.cast_nonneg (α := ℝ) (S.visibleAt T n p)) (fun _ hx => hx.le)).trans
  rw [div_inv_eq_mul]
  exact mul_le_mul_of_nonneg_right (S.visible_bound _ _) (sq_nonneg _)

def traceTail (r : Root S.Cells) : Prop :=
  ∀ T : ℕ, ∀ᶠ j in atTop, ∃ c : ℝ, |c| ≤ dyad j ∧
    Homogeneous (fun p => gate (observed S.plane r (S.traceCells T j) p)) c

theorem typical_trace : Typical S.traceTail :=
  Typical.nat fun T => sparse_means S.plane (S.traceCells T)
    (S.traceCost_nonneg T) (S.trace_bound T)

theorem trace_small {r : Root S.Cells} (hr : S.traceTail r) (K T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j : ℕ, ∀ᶠ R in U,
      (((box 0 (K*R)).filter (observed S.plane r (S.traceCells T j))).card : ℝ)
        ≤ ε * (R:ℝ)^2 := by
  have hh := dyad_zero.const_mul (8*((K:ℝ)+1)^2)
  rw [mul_zero] at hh
  obtain ⟨j,⟨c,hc,hm⟩,hj⟩ := ((hr T).and ((tendsto_order.mp hh).2 _ hε)).exists
  refine ⟨j,?_⟩
  filter_upwards [(Sweep.rect_upper (fun _ => gate_nonneg _) hm.1 hc (dyad_pos j) K).filter_mono U_le]
    with R hn
  rw [gate_sum] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right hj.le (sq_nonneg _))

end Patches

end FourLines.FiniteRank

end
end SourceFiniteTraceTail

section SourceFiniteCoincidences

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace Rooted

variable {L a δ : ℝ} {S : Patches L a δ} {B : Rooted S}

namespace Drawing

variable {D : S.Data} {G : Schedule D.tests} {A : Anchor B G}
    {q : ℕ → Index} {T : ℕ → ℕ} (Y : B.Drawing) (C : Chart A)

theorem sparse (hr : S.traceTail B.root) : (Y.physical C).SparseCoincidences := by
  intro K ε hε
  obtain ⟨T,ht⟩ := (eventually_typical.mp (Y.typical_fence A K) _ (half_pos hε)).exists
  obtain ⟨j,hj⟩ := S.trace_small hr K T (half_pos hε)
  let M := ⌈((dyad j)^2)⁻¹⌉₊
  let Good := fun q => (0:ℝ) < T ∧ 0 < Y.scale A q T ∧ Y.Fence A q T
  let Many := observed S.plane B.root (S.traceCells T j)
  refine ⟨M,?_⟩
  filter_upwards [ht,hj] with R hn hk
  let W := (box 0 (K*R)).filter (fun q => ¬ Good q) ∪ (box 0 (K*R)).filter Many
  let E : Finset B.Node := W.subtype _
  refine ⟨E,?_,?_⟩
  · have he : E.card ≤ W.card := card_le_card_of_injOn Subtype.val
      (fun p hp => mem_subtype.mp hp) Subtype.val_injective.injOn
    apply le_trans (Nat.cast_le.mpr (he.trans (card_union_le _ _)))
    rw [Nat.cast_add]
    have h₁ : (((box 0 (K*R)).filter (fun q => ¬ Good q)).card : ℝ) < ε/2 * (R:ℝ)^2 := by
      convert! hn using 5
    exact (add_le_add h₁.le hk).trans_eq (by ring)
  · intro p hp hE r I
    have hu : p.val ∉ W := fun hw => hE (mem_subtype.mpr hw)
    have hg : Good p := by_contra fun he => hu (mem_union_left _ (mem_filter.mpr ⟨hp,he⟩))
    have hm : ¬ Many p := fun hm => hu (mem_union_right _ (mem_filter.mpr ⟨hp,hm⟩))
    have hh := Ultrafilter.eventually_not.mpr
      (mt (B.observed_at (S.traceSites T j) p).mpr hm)
    let V := I.filter fun l => B.slope l = B.slope (B.atRole p r) ∧
        Y.offset l = Y.offset (B.atRole p r)
    have hc := hg.2.2.count (p := p) hg.1 hg.2.1 V (by
      intro l hl
      obtain ⟨_,hs,ho⟩ := mem_filter.mp hl
      rw [hs,ho]
      exact Y.incident p r)
    obtain ⟨n,hv,he⟩ := (hc.and hh).exists
    have hle : (S.visibleAt T n (B.site p n) : ℝ) ≤ ((dyad j)^2)⁻¹ := not_lt.mp he
    exact hv.trans (Nat.cast_le (α := ℝ) |>.mp (hle.trans (Nat.le_ceil _)))

end Drawing

theorem Rich.physical {D : S.Data} {G : Schedule D.tests}
    (h : B.Rich G) (ht : S.traceTail B.root) :
    ∃ P : B.Physical D, P.Geometry ∧ P.SparseCoincidences ∧
      ∀ J K : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in typical J, P.Accurate t.2.2 t.1 K ε := by
  obtain ⟨A⟩ := h.anchor
  obtain ⟨Y⟩ := B.drawing A
  obtain ⟨C⟩ := Y.chart A
  exact ⟨Y.physical C,Y.geometry C,Y.sparse C ht,
    fun J K _ hε => Y.typical_accurate C J K hε⟩

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteCoincidences

section SourceCleanFlags

open Finset Filter Topology EuclideanGeometry
open scoped Classical BigOperators
noncomputable section
namespace FourLines.FiniteRank

open Arrays Average Patches.Data

variable {L a δ : ℝ} {S : Patches L a δ} {D : S.Data} (G : Schedule D.tests)

def flaws (j : ℕ) : Values S.Flags := fun n x => gate (badSites G j n x.1)

theorem flaws_bound (j : ℕ) : ∀ᶠ n in U, (𝔼 x, flaws G j n x) ≤ 4 * (dyad j)^2 := by
  filter_upwards [G.rare j] with n hn
  apply le_trans _ (mul_le_mul_of_nonneg_left hn (show (0 : ℝ) ≤ 4 by norm_num))
  let f := fun x => gate (badFlags G j n x)
  change _ ≤ 4 * 𝔼 x, f x
  rw [← role_sum f]
  apply expect_le_expect
  intro x _
  have hf (i : Fin 4) (_ : i ∈ univ) : 0 ≤ f (x.1, i) := gate_nonneg _
  change gate (badSites G j n x.1) ≤ _
  by_cases h : badSites G j n x.1
  · rw [gate_of h]
    obtain ⟨i, hi⟩ := h
    exact (gate_of hi).ge.trans (single_le_sum hf (mem_univ i))
  · rw [gate_of_not h]
    exact sum_nonneg hf

def CleanFlag (π : Perms S.Flags) (r : Root S.Flags) : Prop :=
  ∀ᶠ j in atTop, ∀ k, ∀ᶠ n in U, shift (π n) k (flaws G j n) (r n) ≤ dyad j

theorem clean_typical (π : Perms S.Flags) : Typical (CleanFlag G π) := by
  let A (j : ℕ) : Mask S.Flags := fun n x => dyad j < maximal (π n) n (flaws G j n) x
  have hh (j) : ∀ᶠ n in U, freq (A j n) ≤ 4 * dyad j := by
    filter_upwards [flaws_bound G j] with n hn
    apply (freq_maximal (π n) n (dyad_pos j) (fun _ => gate_nonneg _)).trans
    rw [div_le_iff₀ (dyad_pos j),mul_assoc,← sq]
    exact hn
  apply (Typical.tail (A := A) (C := 4) (by norm_num) hh).mono
  intro r hr
  filter_upwards [hr] with j hj
  intro k
  filter_upwards [hj,(eventually_ge_atTop k).filter_mono U_le] with n hn hk
  exact (le_maximal _ hk _ _).trans (le_of_not_gt hn)

def Clean (r : Root S.Cells) : Prop :=
  ∀ p : Index, S.active (S.atIndex r p) → ∀ i, let x := S.localFlag i (S.atIndex r p)
    CleanFlag G S.shift x ∧ CleanFlag G (inv S.shift) x

theorem chain_typical : Typical (Clean G) :=
  S.typical_each_flag ((clean_typical G S.shift).and (clean_typical G (inv S.shift)))

end FourLines.FiniteRank
end
end SourceCleanFlags

section SourceFiniteGuard

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace Arrays

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
    (T : Plane Ω) {P : Root Ω → Prop}

structure Shield (T : Plane Ω) (P : Root Ω → Prop) (r : Root Ω) : Prop where
  masks : ∃ A : ℕ → Mask Ω,
    (∀ j s, ¬ observed T s (A j) (0,0) → P s) ∧
    ∀ᶠ j in atTop, ∃ c : ℝ, |c| ≤ dyad j ∧
      Homogeneous (fun p => gate (observed T r (A j) p)) c

omit [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)] in
theorem observed_zero (s : Root Ω) (A : Mask Ω) :
    observed T s A (0,0) ↔ ∀ᶠ n in U, A n (s n) := by
  simp only [observed,move,T.translate_zero,Equiv.Perm.one_apply]

theorem Typical.shield (h : Typical P) : Typical (Shield T P) := by
  choose A ha hs using fun j => h _ (sq_pos_of_pos (dyad_pos j))
  have he := sparse_means T A zero_le_one fun j => by simpa only [one_mul] using ha j
  apply he.mono
  intro r hr
  refine ⟨A,?_,hr⟩
  intro j s hn
  rw [observed_zero] at hn
  exact hs j s (Ultrafilter.eventually_not.mpr hn)

def layers (T : Plane Ω) (P : Root Ω → Prop) : ℕ → Root Ω → Prop
  | 0 => P
  | n+1 => Shield T (layers T P n)

def Preserved (T : Plane Ω) (P : Root Ω → Prop) (r : Root Ω) : Prop :=
  ∀ n : ℕ, layers T P n r

theorem Typical.preserved (h : Typical P) : Typical (Preserved T P) := by
  apply Typical.nat
  intro n
  induction n with
  | zero => exact h
  | succ n ih => exact ih.shield T

omit [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)] in
theorem Preserved.base {T : Plane Ω} {r : Root Ω} (h : Preserved T P r) : P r := h 0

def SparseList (T : Plane Ω) (r : Root Ω) (A : ℕ → ℕ → Mask Ω) : Prop :=
  ∀ k, ∀ᶠ j in atTop, ∃ c : ℝ, |c| ≤ dyad j ∧
    Homogeneous (fun p => gate (observed T r (A k j) p)) c

omit [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)] in
theorem Preserved.list {T : Plane Ω} {r : Root Ω} (h : Preserved T P r) :
    ∃ A : ℕ → ℕ → Mask Ω, SparseList T r A ∧
      ∀ s, (∀ k, ∃ j, ¬ observed T s (A k j) (0,0)) → Preserved T P s := by
  choose A ha hs using fun k =>
    (show Shield T (layers T P k) r from h (k+1)).masks
  refine ⟨A,hs,?_⟩
  intro s hu k
  obtain ⟨j,hj⟩ := hu k
  exact ha k j s hj

end Arrays

namespace Rooted

open Patches.Data
variable {L a δ : ℝ} {S : Patches L a δ} {D : S.Data} (G : Schedule D.tests)

def Initial (r : Root S.Cells) : Prop :=
  (S.traceTail r ∧ Clean G r) ∧ ∀ h : S.active r, let B : Rooted S := ⟨r,h⟩
    B.chosen D B.center → B.Rich G

theorem typical_initial : Typical (Initial G) := by
  have hm := typical_mask S.plane D.markedCells
  have ht := S.typical_everywhere (typical_tail G)
  have hs := sparse_means S.plane (badCells G) (by norm_num : (0 : ℝ) ≤ 4) (Patches.Data.bad_bound G)
  have hr := Typical.all (fun q : QAttributes => Typical.nat (fun k => Typical.nat
    (fun j => typical_mask S.plane (pattern G q k j))))
  have hg := S.typical_each_flag D.typical_good
  apply ((S.typical_trace.and (chain_typical G)).and (hg.and (hm.and (hr.and (ht.and hs))))).mono
  rintro r ⟨hv,hg',hm',hr',ht',hs'⟩
  refine ⟨hv,?_⟩
  intro h B hc
  refine ⟨⟨fun i => hg' i.1.val i.1.2 i.2, hc⟩,hm',hr',?_,hs'⟩
  intro p
  filter_upwards [ht' p] with j hj
  exact Ultrafilter.eventually_not.mp hj

structure Admissible (B : Rooted S) : Prop where
  chosen : B.chosen D B.center
  preserved : Preserved S.plane (Initial G) B.root

theorem admissible_exists : ∃ B : Rooted S, Admissible G B := by
  obtain ⟨B,h,p⟩ := generic_exists D ((typical_initial G).preserved S.plane)
  exact ⟨B,h.origin,p⟩

namespace Admissible

variable {G} {B : Rooted S} (h : Admissible G B)

include h in
theorem rich : B.Rich G := h.preserved.base.2 B.occupied h.chosen

include h in
theorem trace : S.traceTail B.root := h.preserved.base.1.1

include h in
theorem clean : Clean G B.root := h.preserved.base.1.2

end Admissible

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteGuard

section SourceFiniteWindow

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

def reach (p : Index) : ℕ := p.1.natAbs + p.2.natAbs

theorem reach_mem (p q : Index) : p + q ∈ box p (reach q) := by
  rw [mem_box,reach]
  simp only [Prod.fst_add,Prod.snd_add,Nat.cast_add]
  omega

theorem box_shift (p : Index) {q : Index} {k : ℕ} (h : q ∈ box (0,0) k) :
    p + q ∈ box p k := by
  rw [mem_box] at h ⊢
  simp only [Prod.fst_add,Prod.snd_add]
  omega

namespace Window

variable (J : ℕ)

def width (n : ℕ) := (J+1)*n
abbrev Cells (n : ℕ) := Torus (width J n)
def plane : Plane (Cells J) := torusPlane (width J)

def embed (n : ℕ) := tile (width J n)

def decode (n : ℕ) (x : Cells J n) : Index :=
  Classical.epsilon (fun q => q ∈ box (0,0) (width J n) ∧ embed J n q = x)

theorem inner (n : ℕ) : box (0,0) (J*n) ⊆ box (0,0) (width J n) :=
  box_mono (Nat.mul_le_mul_right _ (Nat.le_succ J))

theorem decode_embed {n : ℕ} {p : Index} (h : p ∈ box (0,0) (width J n)) :
    decode J n (embed J n p) = p := by
  have hh : decode J n (embed J n p) ∈ box (0,0) (width J n) ∧
      embed J n (decode J n (embed J n p)) = embed J n p :=
    Classical.epsilon_spec (p := fun q =>
      q ∈ box (0,0) (width J n) ∧ embed J n q = embed J n p) ⟨p,h,rfl⟩
  exact tile_inj _ hh.1 h hh.2

def centers (r : Root (Cells J)) (n : ℕ) := decode J n (r n)

def Interior (r : Root (Cells J)) : Prop :=
  ∀ᶠ n in U, centers J r n ∈ box (0,0) (J*n) ∧ embed J n (centers J r n) = r n

theorem shift {r : Root (Cells J)} (h : Interior J r) (x : Index) :
    ∀ᶠ n in U, decode J n ((plane J).translate x n (r n)) = centers J r n + x := by
  filter_upwards [h, (eventually_ge_atTop (reach x)).filter_mono U_le] with n hn hk
  have he : (plane J).translate x n (r n) = embed J n (centers J r n + x) := by
    rw [plane,torus_translate,← hn.2,embed,tile_add]
  rw [he]
  apply decode_embed
  apply box_mono _ (mem_box_add (reach_mem _ x) hn.1)
  unfold width
  rw [add_mul,one_mul]
  omega

def event (E : ℕ → Finset Index) : Mask (Cells J) :=
  fun n x => x ∈ (E n).image (embed J n)

theorem event_freq (E : ℕ → Finset Index) (n : ℕ) :
    freq (event J E n) = (((E n).image (embed J n)).card : ℝ) / (2*(width J n : ℝ)+1)^2 := by
  rw [freq,Fintype.expect_eq_sum_div_card,gate_sum]
  have he : univ.filter (event J E n) = (E n).image (embed J n) := by
    ext x
    simp [event]
  rw [he,card_torus]
  push_cast
  rfl

structure Populous (E : ℕ → Finset Index) : Prop where
  inside : ∀ᶠ n in U, E n ⊆ box (0,0) (J*n)
  dense : ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in U, η*(n:ℝ)^2 ≤ (E n).card

theorem negligible {E : ℕ → Finset Index} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ n in U, ((E n).card:ℝ) ≤ ε*(n:ℝ)^2) :
    ∀ᶠ n in U, freq (event J E n) ≤ ε := by
  filter_upwards [h] with n hn
  rw [event_freq,div_le_iff₀ (by positivity)]
  apply le_trans (Nat.cast_le.mpr card_image_le) (hn.trans _)
  apply mul_le_mul_of_nonneg_left _ hε.le
  apply pow_le_pow_left₀ (by positivity)
  have he : (n:ℝ) ≤ width J n := by exact_mod_cast Nat.le_mul_of_pos_left n (Nat.succ_pos J)
  linarith

variable {J} {E : ℕ → Finset Index}

theorem Populous.mass (h : Populous J E) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in U, η ≤ freq (event J E n) := by
  obtain ⟨η,hη,hh⟩ := h.dense
  refine ⟨η/(2*((J:ℝ)+1)+1)^2,by positivity,?_⟩
  filter_upwards [hh,h.inside,(eventually_ge_atTop 1).filter_mono U_le] with n hn hi ht
  have hinj : Set.InjOn (embed J n) ↑(E n) :=
    (tile_inj _).mono (show ↑(E n) ⊆ ↑(box (0,0) (width J n)) from hi.trans (inner J n))
  rw [event_freq,card_image_of_injOn hinj,div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_right hn (sq_nonneg _))
  rw [mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hη.le
  apply pow_le_pow_left₀ (by positivity)
  have he : (1:ℝ) ≤ n := by exact_mod_cast ht
  unfold width
  push_cast
  linarith

theorem Populous.select (h : Populous J E) {P : Root (Cells J) → Prop} (hp : Typical P) :
    ∃ r : Root (Cells J), P r ∧ Interior J r ∧ ∀ᶠ n in U, centers J r n ∈ E n := by
  obtain ⟨η,hη,hf⟩ := h.mass
  obtain ⟨r,hr,he⟩ := hp.exists _ hη hf
  have hh : ∀ᶠ n in U, centers J r n ∈ E n ∧ embed J n (centers J r n) = r n := by
    filter_upwards [he,h.inside] with n hn hi
    obtain ⟨p,hp,hq⟩ := mem_image.mp hn
    unfold centers
    rw [← hq,decode_embed _ (inner _ _ (hi hp))]
    exact ⟨hp,rfl⟩
  exact ⟨r,hr,(hh.and h.inside).mono fun _ hn => ⟨hn.2 hn.1.1,hn.1.2⟩,
    hh.mono fun _ hn => hn.1⟩

end Window

end FourLines.FiniteRank

end
end SourceFiniteWindow

section SourceFiniteSeen

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace Window

variable (J : ℕ)

theorem exclude {P : ℕ → Index → Prop} (ε : ℝ) (hε : 0 < ε)
    (h : ∀ᶠ n in U, (((box 0 (J*n)).filter (P n)).card : ℝ) ≤ ε*(n:ℝ)^2) :
    ∃ B : Mask (Cells J), (∀ᶠ n in U, freq (B n) ≤ ε) ∧
      ∀ r : Root (Cells J), Interior J r → (∀ᶠ n in U, ¬ B n (r n)) →
        ∀ᶠ n in U, ¬ P n (centers J r n) := by
  let E := fun n => (box 0 (J*n)).filter (P n)
  refine ⟨event J E,negligible J hε h,?_⟩
  intro r hi hr
  filter_upwards [hr,hi] with n hn ht
  exact fun hp => hn (mem_image.mpr ⟨_,mem_filter.mpr ⟨ht.1,hp⟩,ht.2⟩)

theorem sparse {Ω : ℕ → Type*} {T : Plane Ω} {r : Root Ω} {A : ℕ → ℕ → Mask Ω}
    (h : SparseList T r A) :
    Typical (fun s : Root (Cells J) => Interior J s →
      ∀ k, ∃ j, ∀ᶠ n in U, ¬ observed T r (A k j) (centers J s n)) := by
  suffices Typical (fun s : Root (Cells J) =>
      ∀ k, Interior J s → ∃ j, ∀ᶠ n in U, ¬ observed T r (A k j) (centers J s n)) by
    exact this.mono fun _ hs hi k => hs k hi
  apply Typical.nat
  intro k ε hε
  have hh := dyad_zero.const_mul (8*((J:ℝ)+1)^2)
  rw [mul_zero] at hh
  obtain ⟨j,⟨c,hc,hm⟩,hj⟩ := ((h k).and ((tendsto_order.mp hh).2 _ hε)).exists
  have he : ∀ᶠ n in U, (((box 0 (J*n)).filter (observed T r (A k j))).card : ℝ) ≤
      ε*(n:ℝ)^2 := by
    filter_upwards [(Sweep.rect_upper (fun _ => gate_nonneg _) hm.1 hc (dyad_pos j) J).filter_mono U_le]
      with n hn
    rw [gate_sum] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right hj.le (sq_nonneg _))
  obtain ⟨B,hB,hb⟩ := exclude J (P := fun _ => observed T r (A k j)) ε hε he
  exact ⟨B,hB,fun s hs hi => ⟨j,hb s hi hs⟩⟩

def Miss (f : Index → ℝ) (k : ℕ) (p : Index) := ∀ x ∈ box 0 k, ¬ 0 < f (p+x)

theorem Miss.shift {f : Index → ℝ} {k : ℕ} {p : Index} (h : Miss f k p) :
    rectShift f k p ≤ 0 := by
  unfold rectShift rectangle
  rw [expect_eq_sum_div_card]
  apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonpos
  intro b hb
  rw [expect_eq_sum_div_card]
  apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonpos
  intro a ha
  change f (((a:ℤ),(b:ℤ)) + p) ≤ 0
  rw [add_comm]
  exact not_lt.mp (h _ (corner_subset k (mem_corner.mpr (by
    simp only [mem_range] at ha hb
    omega))))

theorem few_miss {f : Index → ℝ} {c : ℝ} (h : Homogeneous f c) (hc : 0 < c)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ᶠ n in U, (((box 0 (J*n)).filter (Miss f k)).card : ℝ) ≤ ε*(n:ℝ)^2 := by
  let t := ε*c / (8*((J:ℝ)+1)^2)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨k,_,d,hd,hm⟩ := h.2 _ ht
  refine ⟨k,?_⟩
  filter_upwards [(Sweep.rect_upper (fun _ => abs_nonneg _) hm hd.le ht J).filter_mono U_le]
    with n hn
  have he : 8*((J:ℝ)+1)^2*t = ε*c := mul_div_cancel₀ _ (by positivity)
  rw [he,mul_right_comm] at hn
  rw [← gate_sum,← mul_le_mul_iff_left₀ hc, sum_mul]
  apply le_trans _ hn
  apply sum_le_sum
  intro p _
  by_cases hp : Miss f k p
  · rw [gate_of hp,one_mul]
    exact (by linarith only [hp.shift] : c ≤ -(rectShift f k p - c)).trans (neg_le_abs _)
  · rw [gate_of_not hp,zero_mul]
    exact abs_nonneg _

theorem seen {f : Index → ℝ} {c : ℝ} (h : Homogeneous f c) (hc : 0 < c) :
    Typical (fun s : Root (Cells J) => Interior J s →
      ∃ x : Index, ∀ᶠ n in U, 0 < f (centers J s n + x)) := by
  intro ε hε
  obtain ⟨k,hk⟩ := few_miss J h hc hε
  obtain ⟨B,hB,hb⟩ := exclude J (P := fun _ => Miss f k) ε hε hk
  refine ⟨B,hB,?_⟩
  intro s hs hi
  let E := fun n x => x ∈ box 0 k ∧ 0 < f (centers J s n+x)
  let p := fun n => Classical.epsilon (E n)
  have he : ∀ᶠ n in U, E n (p n) := by
    filter_upwards [hb s hi hs] with n hn
    unfold Miss at hn
    push Not at hn
    exact Classical.epsilon_spec (p := E n) hn
  obtain ⟨x,hx⟩ := stabilize p (he.mono fun _ hn => hn.1)
  exact ⟨x,(he.and hx).mono fun _ hn => hn.2 ▸ hn.1.2⟩

end Window

end FourLines.FiniteRank

end
end SourceFiniteSeen

section SourceFiniteObserve

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace Arrays

variable {Ω : ℕ → Type*} [∀ n, Nonempty (Ω n)]

theorem realize {ι : Type*} [Countable ι] [Nonempty ι]
    (P : ι → ∀ n, Ω n → Prop)
    (h : ∀ F : Finset ι, ∀ᶠ n in U, ∃ x : Ω n, ∀ i ∈ F, P i n x) :
    ∃ r : Root Ω, ∀ i, ∀ᶠ n in U, P i n (r n) := by
  obtain ⟨f,hf⟩ := exists_surjective_nat ι
  let V := fun j => (range (j+1)).image f
  obtain ⟨k,hk,hv⟩ := slow _ (fun j => h (V j))
  let r := fun n => Classical.epsilon (fun x => ∀ i ∈ V (k n), P i n x)
  refine ⟨r,?_⟩
  intro i
  obtain ⟨j,rfl⟩ := hf i
  filter_upwards [hv,hk.eventually (eventually_ge_atTop j)] with n hn ht
  exact Classical.epsilon_spec (hn (k n) le_rfl) _ (mem_image.mpr
    ⟨j,mem_range.mpr (Nat.lt_succ_of_le ht),rfl⟩)

theorem eventual_truth (P : ℕ → Prop) :
    ∀ᶠ n in U, P n ↔ ∀ᶠ m in U, P m := by
  by_cases h : ∀ᶠ n in U, P n
  · exact h.mono fun _ hn => iff_of_true hn h
  · exact (Ultrafilter.eventually_not.mpr h).mono fun _ hn => iff_of_false hn h

theorem transfer_tests {ι : Type*} [Countable ι] [Nonempty ι]
    (T : Plane Ω) (r : Root Ω) (A : ι → Mask Ω) (q : ℕ → Index) :
    ∃ s : Root Ω, ∀ i x, observed T s (A i) x ↔ ∀ᶠ n in U, observed T r (A i) (q n + x) := by
  let L := fun i x => ∀ᶠ n in U, observed T r (A i) (q n + x)
  let P := fun (i : ι × Index) n (s : Ω n) => A i.1 n (T.translate i.2 n s) ↔ L i.1 i.2
  have hh (F : Finset (ι × Index)) : ∀ᶠ n in U, ∃ s, ∀ i ∈ F, P i n s := by
    obtain ⟨m,hm⟩ := ((eventually_all_finite F.finite_toSet).mpr
      fun i _ => eventual_truth (fun m => observed T r (A i.1) (q m + i.2))).exists
    have hu (i : ι × Index) (hi : i ∈ F) :
        ∀ᶠ n in U, P i n (T.translate (q m) n (r n)) := by
      filter_upwards [eventual_truth
        (fun n => A i.1 n (move (T.translate (q m + i.2)) r n))] with n hn
      unfold P
      apply Iff.trans _ (hm i hi)
      rw [move,add_comm (q m),T.translate_add,Equiv.Perm.mul_apply] at hn
      rw [add_comm (q m)]
      exact hn
    exact ((eventually_all_finite F.finite_toSet).mpr hu).mono fun _ hn => ⟨_,hn⟩
  obtain ⟨s,hs⟩ := realize P hh
  refine ⟨s,?_⟩
  intro i x
  constructor
  · intro hn
    obtain ⟨n,h₁,h₂⟩ := ((hs (i,x)).and hn).exists
    exact h₁.mp h₂
  · intro hn
    exact (hs (i,x)).mono fun _ h' => h'.mpr hn

end Arrays

namespace Patches.Data

variable {L a δ : ℝ} {S : Patches L a δ} (D : S.Data)

def alive (i : Fin 4) : Mask S.Cells :=
  fun n x => D.keep.mask n (S.read n x,i)

def sameShift (S : Patches L a δ) (d : Index) (i : Fin 4) : Mask S.Cells :=
  fun n x => label (F := S.fam n) (S.read n x,i) =
    label (F := S.fam n) (S.read n (S.plane.translate d n x),i)

def less (i : Fin 4) (c : Fin 3) (a : ℚ) : Mask S.Cells :=
  fun n x => D.attrs n (S.read n x) i c < (a:ℝ)

abbrev Code := Bool ⊕ Fin 4 ⊕ (Index × Fin 4) ⊕ (Fin 4 × Fin 3 × ℚ) ⊕ (ℕ × ℕ)

def probe (A : ℕ → ℕ → Mask S.Cells) : Code → Mask S.Cells
  | .inl false => S.occupied
  | .inl true => D.markedCells
  | .inr (.inl r) => D.alive r
  | .inr (.inr (.inl (d,r))) => sameShift S d r
  | .inr (.inr (.inr (.inl (r,c,t)))) => D.less r c t
  | .inr (.inr (.inr (.inr (k,j)))) => A k j

end Patches.Data

end FourLines.FiniteRank

end
end SourceFiniteObserve

section SourceFiniteTransport

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace Rooted

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {q : ℕ → Index}

open Patches.Data

def linked (B : Rooted S) (B' : Rooted S) (q : ℕ → Index) (M : Mask S.Cells) : Prop :=
  ∀ x : Index, observed S.plane B'.root M x ↔ ∀ᶠ n in U, observed S.plane B.root M (q n + x)

structure Transport (B B' : Rooted S) (G : Schedule D.tests) (q : ℕ → Index) : Prop where
  source : Admissible G B
  target : Admissible G B'
  active : linked B B' q S.occupied
  marked : linked B B' q D.markedCells
  live : ∀ i, linked B B' q (D.alive i)
  same : ∀ d i, linked B B' q (sameShift S d i)
  less : ∀ i c t, linked B B' q (D.less i c t)

theorem Admissible.transport (h : Admissible G B) (J : ℕ) :
    Typical (fun r : Root (Window.Cells J) => Window.Interior J r →
      (∀ᶠ n in U, observed S.plane B.root D.markedCells (Window.centers J r n)) →
        ∃ B' : Rooted S, Transport B B' G (Window.centers J r)) := by
  obtain ⟨A,hA,hp⟩ := h.preserved.list
  apply (Window.sparse J hA).mono
  intro r hr hi hm
  let q := Window.centers J r
  obtain ⟨s,hs⟩ := transfer_tests S.plane B.root (D.probe A) q
  have he : observed S.plane s D.markedCells (0,0) := by
    apply (hs (.inl true) (0,0)).mpr
    filter_upwards [hm] with n hn
    rw [show (0,0) = (0:Index) from rfl,add_zero]
    exact hn
  have ho : S.active s := by
    rw [observed_zero] at he
    exact he.mono fun _ hn => hn.1
  let B' : Rooted S := ⟨s,ho⟩
  have hu : B'.chosen D B'.center := (B'.observed_at D.chosen B'.center).mp he
  have had : Admissible G B' := by
    refine ⟨hu,hp s ?_⟩
    intro k
    obtain ⟨j,hj⟩ := hr hi k
    refine ⟨j,?_⟩
    intro he
    have hh := (hs (.inr (.inr (.inr (.inr (k,j))))) (0,0)).mp he
    obtain ⟨n,h₁,h₂⟩ := (hh.and hj).exists
    rw [show (0,0) = (0 : Index) from rfl,add_zero] at h₁
    exact h₂ h₁
  exact ⟨B',h,had,hs (.inl false),hs (.inl true),fun i => hs (.inr (.inl i)),
    fun d i => hs (.inr (.inr (.inl (d,i)))),
    fun i c t => hs (.inr (.inr (.inr (.inl (i,c,t)))))⟩

def copyNode (B : Rooted S) (q : ℕ → Index) (x : Index) (n : ℕ) : B.Node :=
  if h : S.active (S.atIndex B.root (q n + x)) then ⟨q n + x,h⟩ else B.center

namespace Transport

variable (H : Transport B B' G q)

include H in
theorem copy (p : B'.Node) :
    ∀ᶠ n in U, (B.copyNode q p n).val = q n + p := by
  have hh : ∀ᶠ n in U, S.active (S.atIndex B.root (q n + p)) := (H.active p).mp p.2
  filter_upwards [hh] with n hn
  rw [copyNode,dif_pos hn]

include H in
theorem inactive {x : Index} (h : ¬ S.active (S.atIndex B'.root x)) :
    ∀ᶠ n in U, ¬ S.active (S.atIndex B.root (q n + x)) :=
  Ultrafilter.eventually_not.mpr (mt (H.active x).mpr h)

include H in
theorem mask (p : B'.Node) {M : Mask S.Cells} (h : linked B B' q M) :
    observed S.plane B'.root M p ↔
      ∀ᶠ n in U, observed S.plane B.root M (B.copyNode q p n) := by
  rw [h p]
  exact eventually_congr ((H.copy p).mono fun _ hn => by rw [hn])

include H in
theorem copy_chosen (p : B'.Node) :
    B'.chosen D p ↔ ∀ᶠ n in U, B.chosen D (B.copyNode q p n) := by
  rw [chosen,← B'.observed_at D.chosen p]
  exact (H.mask p H.marked).trans
    (eventually_congr (.of_forall fun _ => B.observed_at D.chosen _))

include H in
theorem copy_live (p : B'.Node) (i : Fin 4) :
    B'.live D (B'.atRole p i) ↔
      ∀ᶠ n in U, B.live D (B.atRole (B.copyNode q p n) i) := by
  rw [atRole,H.target.rich.good.live_iff]
  exact (H.mask p (H.live i)).trans
    (eventually_congr (.of_forall fun n => (H.source.rich.good.live_iff (B.copyNode q p n,i)).symm))

theorem shared {C : Rooted S} (p z : C.Node) (i : Fin 4) {d : Index}
    (hd : d + p.val = z.val) :
    observed S.plane C.root (sameShift S d i) p ↔ C.atRole p i = C.atRole z i := by
  rw [atRole,atRole,← C.same_iff]
  have he (n) : S.plane.translate d n (S.atIndex C.root p n) = S.atIndex C.root z n := by
    unfold Patches.atIndex
    rw [← hd,move,move,S.plane.translate_add,Equiv.Perm.mul_apply]
  apply eventually_congr
  exact .of_forall fun n => by
    change label (F := S.fam n) (S.read n (S.atIndex C.root p n),i) =
      label (F := S.fam n) (S.read n (S.plane.translate d n (S.atIndex C.root p n)),i) ↔ _
    rw [he]
    rfl

include H in
theorem copy_same (p z : B'.Node) (i : Fin 4) :
    B'.atRole p i = B'.atRole z i ↔
      ∀ᶠ n in U, B.atRole (B.copyNode q p n) i = B.atRole (B.copyNode q z n) i := by
  let d := z.val - p.val
  have hd : d + p.val = z.val := sub_add_cancel _ _
  rw [← shared p z i hd,H.mask p (H.same d i)]
  apply eventually_congr
  filter_upwards [H.copy p,H.copy z] with n hn hk
  apply shared
  rw [hn,hk,add_left_comm,hd]

include H in
theorem copy_carrier {p z : B'.Node} {i j : Fin 4} (h : B'.atRole p i = B'.atRole z j) :
    ∀ᶠ n in U, B.atRole (B.copyNode q p n) i = B.atRole (B.copyNode q z n) j := by
  have he : i = j := B'.same_role (i := (p,i)) (j := (z,j)) h
  subst j
  exact (H.copy_same p z i).mp h

theorem less_le {C : Rooted S} (h : C.Good D)
    {p : C.Node} {i : Fin 4} {c : Fin 3} {t : ℚ}
    (ht : observed S.plane C.root (D.less i c t) p) : C.attr D p i c ≤ t :=
  le_of_tendsto (h.attr_limit p i c) (ht.mono fun _ hn => le_of_lt hn)

theorem ge_less {C : Rooted S} (h : C.Good D)
    {p : C.Node} {i : Fin 4} {c : Fin 3} {t : ℚ}
    (ht : ¬ observed S.plane C.root (D.less i c t) p) : (t:ℝ) ≤ C.attr D p i c :=
  ge_of_tendsto (h.attr_limit p i c)
    ((Ultrafilter.eventually_not.mpr ht).mono fun _ hn => not_lt.mp hn)

include H in
theorem copy_attr (p : B'.Node) (i : Fin 4) (c : Fin 3) :
    Tendsto (fun n => B.attr D (B.copyNode q p n) i c) U (𝓝 (B'.attr D p i c)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨t,ht,ht'⟩ := exists_rat_btwn ha
    have hh := mt (less_le H.target.rich.good (p := p) (i := i) (c := c) (t := t)) ht'.not_ge
    rw [H.mask p (H.less i c t)] at hh
    filter_upwards [Ultrafilter.eventually_not.mpr hh] with n hn
    exact ht.trans_le (ge_less H.source.rich.good hn)
  · intro a ha
    obtain ⟨t,ht,ht'⟩ := exists_rat_btwn ha
    have hh : observed S.plane B'.root (D.less i c t) p :=
      by_contra fun hn => ht.not_ge (ge_less H.target.rich.good hn)
    rw [H.mask p (H.less i c t)] at hh
    filter_upwards [hh] with n hn
    exact lt_of_le_of_lt (less_le H.source.rich.good hn) ht'

include H in
theorem copy_slope (p : B'.Node) (i : Fin 4) :
    Tendsto (fun n => B.slope (B.atRole (B.copyNode q p n) i)) U
      (𝓝 (B'.slope (B'.atRole p i))) := H.copy_attr p i 0

end Transport

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteTransport

section SourceFiniteUniform

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace Arrays

theorem abs_sum_bound (a b : ℝ) : |a| ≤ |b| + |a-b| := by
  simpa only [sub_zero,add_comm] using abs_sub_le a b 0

def UniformError (f g : Index → ℝ) (ε : ℝ) := ∀ p : Index, |f p - g p| ≤ ε

def AllMeans (f : Index → ℝ) (c : ℝ) : Prop :=
  Homogeneous f c ∧ ∀ k : ℕ, 0 < k → ∃ d : ℝ,
    RectMean (fun p => |rectShift f k p - c|) d

variable {f g : Index → ℝ} {a b ε : ℝ}

theorem UniformError.rect (h : UniformError f g ε) (u v : Bool) (i j : ℕ) :
    |rectangle f u v i j - rectangle g u v i j| ≤ ε := by
  have he := (abs_nonneg _).trans (h (0,0))
  rcases i.eq_zero_or_pos with rfl | hi
  · simpa [rectangle] using he
  rcases j.eq_zero_or_pos with rfl | hj
  · simpa [rectangle] using he
  unfold rectangle
  rw [← expect_sub_distrib]
  apply (abs_expect_le _ _).trans
  apply expect_le (nonempty_range_iff.mpr hj.ne')
  intro y _
  rw [← expect_sub_distrib]
  apply (abs_expect_le _ _).trans
  exact expect_le (nonempty_range_iff.mpr hi.ne') fun _ _ => h _

theorem UniformError.shifted (h : UniformError f g ε) (k : ℕ) (p : Index) :
    |rectShift f k p - rectShift g k p| ≤ ε :=
  UniformError.rect (f := fun q => f (q+p)) (g := fun q => g (q+p))
    (fun q => h (q+p)) _ _ _ _

theorem UniformError.deviation (h : UniformError f g ε) (k : ℕ) (hc : |a-b| ≤ ε) :
    UniformError (fun p => |rectShift f k p - a|) (fun p => |rectShift g k p - b|) (2*ε) := by
  intro p
  apply (abs_abs_sub_abs_le _ _).trans
  rw [sub_sub_sub_comm,two_mul]
  exact (abs_sub _ _).trans (add_le_add (h.shifted _ _) hc)

theorem RectMean.diagonal (h : RectMean f a) :
    Tendsto (fun n => rectangle f true true n n) U (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro t ht
  obtain ⟨m,hm⟩ := h true true t ht
  filter_upwards [(eventually_ge_atTop m).filter_mono U_le] with n hn
  rw [Real.dist_eq]
  exact hm _ hn _ hn

theorem RectMean.le (h : RectMean f a) (k : RectMean g b) (hfg : ∀ p, f p ≤ g p) : a ≤ b := by
  apply le_of_tendsto_of_tendsto' h.diagonal k.diagonal
  intro n
  exact expect_le_expect fun _ _ => expect_le_expect fun _ _ => hfg _

theorem UniformError.mean (h : UniformError f g ε) (hf : RectMean f a) (hg : RectMean g b) :
    |a-b| ≤ ε :=
  le_of_tendsto' (hf.diagonal.sub hg.diagonal).abs fun _ => h.rect _ _ _ _

theorem means_closed (h : ∀ ε : ℝ, 0 < ε → ∃ g b, UniformError f g ε ∧ RectMean g b) :
    ∃ a : ℝ, RectMean f a := by
  let v := fun n => rectangle f true true n n
  have hv : Tendsto v U (𝓝 (limit v)) := by
    obtain ⟨g,b,he,hg⟩ := h _ one_pos
    apply limit_bounded (M := |b| + 2)
    filter_upwards [Metric.tendsto_nhds.mp hg.diagonal _ one_pos] with n hn
    rw [Real.dist_eq] at hn
    have hh := he.rect true true n n
    unfold v
    exact (abs_sum_bound _ _).trans (by
      linarith only [hh,hn,abs_sub_le (rectangle f true true n n) (rectangle g true true n n) b])
  refine ⟨limit v,?_⟩
  intro u w t ht
  obtain ⟨g,b,he,hg⟩ := h (t/4) (by positivity)
  have hc : |limit v - b| ≤ t/4 :=
    le_of_tendsto' (hv.sub hg.diagonal).abs fun _ => he.rect _ _ _ _
  obtain ⟨m,hm⟩ := hg u w (t/4) (by positivity)
  refine ⟨m,fun i hi j hj => ?_⟩
  rw [abs_sub_comm] at hc
  apply lt_of_le_of_lt (abs_sub_le _ b _)
  apply lt_of_le_of_lt (add_le_add (abs_sub_le _ (rectangle g u w i j) _) hc)
  linarith only [ht, he.rect u w i j, hm _ hi _ hj]

theorem uniform_homogeneous (h : ∀ ε : ℝ, 0 < ε → ∃ g b, UniformError f g ε ∧ AllMeans g b) :
    ∃ a : ℝ, Homogeneous f a := by
  obtain ⟨a,ha⟩ := means_closed (f := f) fun t ht => by
    obtain ⟨g,b,he,hg⟩ := h t ht
    exact ⟨g,b,he,hg.1.1⟩
  have hall (k : ℕ) (hk : 0 < k) : ∃ d, RectMean (fun p => |rectShift f k p - a|) d := by
    apply means_closed
    intro t ht
    obtain ⟨g,b,he,hg⟩ := h _ (half_pos ht)
    obtain ⟨d,hd⟩ := hg.2 k hk
    have hh := he.deviation k (he.mean ha hg.1.1)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
    exact ⟨_,_,hh,hd⟩
  refine ⟨a,ha,?_⟩
  intro t ht
  obtain ⟨g,b,he,hg⟩ := h (t/4) (by positivity)
  obtain ⟨k,hk,d,hd,hm⟩ := hg.1.2 _ (half_pos ht)
  obtain ⟨c,hc⟩ := hall k hk
  refine ⟨k,hk,c,?_,hc⟩
  have hh := (he.deviation k (he.mean ha hg.1.1)).mean hc hm
  exact lt_of_le_of_lt (abs_sum_bound _ d) (by linarith only [hd,hh])

end Arrays

end FourLines.FiniteRank

end
end SourceFiniteUniform

section SourceFiniteTests

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace Arrays

open TopologicalSpace

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
    {T : Plane Ω}

theorem Prediction.all_means {f g : Values Ω} {M : ℝ} (h : Prediction T f g M) :
    Typical (fun r => AllMeans (T.field r f) (here r g)) := by
  choose D hD using fun k => predict T (h.deviation_bound k)
  apply (h.homogeneous.and (h.field_const.and (Typical.nat (fun k => (hD k).rectangular)))).mono
  rintro r ⟨hr,hc,hs⟩
  refine ⟨hr,?_⟩
  rintro (_|k) hk
  · omega
  · exact ⟨_,by rw [← funext (h.deviation_eq hc k)]; exact hs k⟩

def Supported (f : Index → ℝ) : Prop :=
  ∃ c : ℝ, Homogeneous f c ∧ ∀ p : Index, 0 < f p → 0 < c

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [SecondCountableTopology K] (T) (A : Mask Ω) (v : ∀ n, Ω n → K)

def testValues (A : Mask Ω) (v : ∀ n, Ω n → K) (f : K → ℝ) : Values Ω :=
  fun n x => if A n x then f (v n x) else 0

omit [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)] [T2Space K] [SecondCountableTopology K] in
theorem testBound (f : C(K,ℝ)) : Bounded (testValues A v f) ‖f‖ := by
  intro n x
  unfold testValues
  split
  · exact f.norm_coe_le_norm _
  · rw [abs_zero]
    exact norm_nonneg _

omit [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)] [T2Space K] [SecondCountableTopology K] in
theorem testClose {f g : C(K,ℝ)} {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ k, |f k - g k| ≤ ε)
    (r : Root Ω) : UniformError (T.field r (testValues A v f)) (T.field r (testValues A v g)) ε := by
  intro p
  let s := move (T.translate p) r
  apply le_of_tendsto (((testBound A v f).sample_limit s).sub ((testBound A v g).sample_limit s)).abs
  filter_upwards with n
  unfold sample testValues
  split
  · exact h _
  · rwa [sub_zero,abs_zero]

omit [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)] [T2Space K] [SecondCountableTopology K] in
theorem testMono {f g : C(K,ℝ)} (h : ∀ k, f k ≤ g k) (r : Root Ω) (p : Index) :
    T.field r (testValues A v f) p ≤ T.field r (testValues A v g) p := by
  let s := move (T.translate p) r
  apply le_of_tendsto_of_tendsto' ((testBound A v f).sample_limit s)
    ((testBound A v g).sample_limit s)
  intro n
  unfold sample testValues
  split
  · exact h _
  · exact le_rfl

def lowerTest (f : C(K,ℝ)) (j : ℕ) : C(K,ℝ) :=
  ⟨fun x => max (f x - dyad j) 0, (f.continuous.sub continuous_const).max continuous_const⟩

omit [T2Space K] [SecondCountableTopology K] in
theorem positive_test (f : C(K,ℝ)) (j : ℕ) :
    Typical (fun r => Supported (T.field r (testValues A v (lowerTest f j)))) := by
  obtain ⟨g,hg⟩ := predict T (testBound A v (lowerTest f j))
  have hh (n) (x : Ω n) : 0 ≤ testValues A v (lowerTest f j) n x := by
    unfold testValues
    split
    · exact le_max_right _ _
    · exact le_rfl
  exact (hg.positive_density hh).mono fun _ hr => ⟨_,hr⟩

theorem continuous_tests :
    Typical (fun r => ∀ f : C(K,ℝ), ∃ c : ℝ, Homogeneous (T.field r (testValues A v f)) c ∧
      ((∀ k, 0 ≤ f k) → ∀ p, 0 < T.field r (testValues A v f) p → 0 < c)) := by
  let d := denseSeq C(K,ℝ)
  choose g hg using fun i => predict T (testBound A v (d i))
  have hh := Typical.nat (fun i => (hg i).all_means)
  have hc := Typical.nat (fun i => Typical.nat (fun j => positive_test T A v (d i) j))
  apply (hh.and hc).mono
  rintro r ⟨hr,hs⟩ f
  have approx (ε : ℝ) (hε : 0 < ε) : ∃ i, ∀ k, |f k - d i k| ≤ ε := by
    obtain ⟨i,hi⟩ := (denseRange_denseSeq C(K,ℝ)).exists_dist_lt f hε
    refine ⟨i,fun k => ?_⟩
    rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist _).trans hi.le
  obtain ⟨c,hm⟩ := uniform_homogeneous (f := T.field r (testValues A v f)) fun ε hε => by
    obtain ⟨i,hi⟩ := approx ε hε
    exact ⟨_,_,testClose T A v hε.le hi r,hr i⟩
  refine ⟨c,hm,?_⟩
  intro hf p hp
  obtain ⟨j,hj⟩ := ((tendsto_order.mp dyad_zero).2 _ (half_pos hp)).exists
  obtain ⟨i,hi⟩ := approx _ (dyad_pos j)
  let a := lowerTest (d i) j
  have ha (k) : a k ≤ f k := by
    show max (d i k - dyad j) 0 ≤ f k
    exact max_le (by linarith only [(abs_le.mp (hi k)).1]) (hf k)
  have he (k) : |f k - a k| ≤ 2*dyad j := by
    rw [abs_of_nonneg (sub_nonneg.mpr (ha k))]
    have h' : d i k - dyad j ≤ a k := le_max_left _ _
    linarith only [h',(abs_le.mp (hi k)).2]
  have hw := (abs_le.mp (testClose T A v (by have := dyad_pos j; positivity) he r p)).2
  obtain ⟨b,hb,hb'⟩ := hs i j
  apply lt_of_lt_of_le (hb' p ?_) (hb.1.le hm.1 (testMono T A v ha r))
  change 0 < T.field r (testValues A v a) p
  linarith only [hw,hj]

def TestedField {V : Type*} [TopologicalSpace V] (T : Plane Ω) (A : Mask Ω)
    (v : ∀ n, Ω n → V) (r : Root Ω) : Prop :=
  ∀ f : V → ℝ, Continuous f → ∃ c : ℝ, Homogeneous (T.field r (testValues A v f)) c ∧
    ((∀ k, 0 ≤ f k) → ∀ p, 0 < T.field r (testValues A v f) p → 0 < c)

theorem bounded_tests {V : Type*} [NormedAddCommGroup V] [ProperSpace V]
    [SecondCountableTopology V] (v : ∀ n, Ω n → V)
    {M : ℝ} (hM : 0 < M) (h : ∀ n x, A n x → ‖v n x‖ ≤ M) :
    Typical (TestedField T A v) := by
  let W := Metric.closedBall (0 : V) M
  have : CompactSpace W := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let z : W := ⟨0,Metric.mem_closedBall.mpr ((dist_self _).le.trans hM.le)⟩
  let u := fun n x => if h' : A n x then (⟨v n x,by
    rw [show W = Metric.closedBall (0 : V) M from rfl,Metric.mem_closedBall,dist_zero_right]
    exact h _ _ h'⟩ : W) else z
  apply (continuous_tests T A u).mono
  intro r hr f hf
  let g : C(W,ℝ) := ⟨f ∘ Subtype.val,hf.comp continuous_subtype_val⟩
  have he : testValues A u g = testValues A v f := by
    funext n x
    by_cases hh : A n x
    · simp only [testValues,u,hh,if_true,dif_pos]
      rfl
    · simp only [testValues,hh,if_false]
  obtain ⟨c,hc,hp⟩ := hr g
  rw [he] at hc hp
  exact ⟨c,hc,fun hnn => hp (fun x => hnn x.val)⟩

end Arrays

end FourLines.FiniteRank

end
end SourceFiniteTests

section SourceFiniteMeasured

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace Rooted

variable {L a δ : ℝ} {S : Patches L a δ} (B : Rooted S)

abbrev Kind := Option (Fin 4)
abbrev Bundle (d : ℕ) := Fin 4 → (Fin d → ℝ) × (Fin 3 → ℝ)
abbrev Assignment (d : ℕ) := B.Node → Fin 4 → Fin d → ℝ

variable (D : S.Data) {d : ℕ}

def sees : Kind → B.Node → Prop
  | none, p => B.chosen D p
  | some i, p => B.live D (B.atRole p i)

def bundle (v : B.Assignment d) (p : B.Node) : Bundle d :=
  fun i => if B.live D (B.atRole p i) then (v p i,B.attr D p i) else 0

def readBundle (v : B.Decoration d) := B.bundle D (fun p i => v (B.atRole p i))

def readValues (v : B.Decoration d) (k : Kind) (f : Bundle d → ℝ) : Index → ℝ :=
  B.cells fun p => if B.sees D k p then f (B.readBundle D v p) else 0

structure Measured (v : B.Decoration d) : Prop where
  bounded : ∃ K : ℝ, 0 < K ∧ ∀ l, ∀ j, |v l j| ≤ K
  law : ∀ k : Kind, ∀ f : Bundle d → ℝ, Continuous f →
    ∃ c : ℝ, Homogeneous (B.readValues D v k f) c ∧
      ((∀ x, 0 ≤ f x) → ∀ p, B.sees D k p → 0 < f (B.readBundle D v p) → 0 < c)

variable {B D}

namespace Physical

variable (P : B.Physical D)

def project {d : ℕ} (x : (Fin d → ℝ) × (Fin 3 → ℝ)) : Feature d :=
  (x.1,x.2 0,(P.A ((mesh L a)⁻¹ • (x.2 1,x.2 2))).1)

theorem project_continuous : Continuous (P.project (d := d)) := by
  unfold project
  fun_prop

theorem project_eq {p : B.Node} {r : Fin 4} (v : B.Decoration d)
    (h : B.live D (B.atRole p r)) :
    P.project (B.readBundle D v p r) = P.feature v (B.atRole p r) := by
  unfold readBundle bundle
  rw [if_pos h]
  rfl

theorem live_eq (v : B.Decoration d) (r : Fin 4) (f : Feature d → ℝ) :
    P.liveField v r f = B.readValues D v (some r) (fun x => f (P.project (x r))) := by
  unfold liveField readValues
  congr 1
  funext p
  rw [sees]
  split
  · exact congrArg f (P.project_eq v (by assumption)).symm
  · rfl

theorem mark_eq (v : B.Decoration d) (f : (Fin 4 → Feature d) → ℝ) :
    P.markedField v f = B.readValues D v none (fun x => f (P.project ∘ x)) := by
  unfold markedField readValues
  congr 1
  funext p
  rw [sees]
  split
  · rename_i h
    exact congrArg f (funext fun i => (P.project_eq v (P.good.chosen_live h i)).symm)
  · rfl

theorem measured {v : B.Decoration d} (h : B.Measured D v) : P.Generic v := by
  refine ⟨h.bounded,?_,?_⟩
  · intro r f hf
    let g := fun x : Bundle d => f (P.project (x r))
    have hg : Continuous g := hf.comp (P.project_continuous.comp (continuous_apply r))
    obtain ⟨c,hc,he⟩ := h.law (some r) g hg
    refine ⟨c,by rw [P.live_eq]; exact hc,?_⟩
    intro hn l hr hl hp
    let p := (B.rep l).1
    have hh : B.atRole p r = l := by
      rw [← hr]
      exact B.carrier_rep l
    have ha : B.live D (B.atRole p r) := by rwa [hh]
    apply he (fun x => hn _) p ha
    unfold g
    rwa [P.project_eq _ ha,hh]
  · intro f hf
    let g := fun x : Bundle d => f (P.project ∘ x)
    have hg : Continuous g := hf.comp (continuous_pi fun i =>
      P.project_continuous.comp (continuous_apply i))
    obtain ⟨c,hc,he⟩ := h.law none g hg
    refine ⟨c,by rw [P.mark_eq]; exact hc,?_⟩
    intro hn p hp hv
    have hh : P.project ∘ B.readBundle D v p = P.feature v ∘ B.atRole p :=
      funext fun i => P.project_eq v (P.good.chosen_live hp i)
    apply he (fun x => hn _) p hp
    unfold g
    rwa [hh]

end Physical

theorem Good.bundle_bound (h : B.Good D)
    {K : ℝ} (hK : 0 < K) {v : B.Assignment d} (hv : ∀ p i j, |v p i j| ≤ K)
    (p : B.Node) : ‖B.bundle D v p‖ ≤ K+L+1/Patches.threshold L δ := by
  let c := K+L+1/Patches.threshold L δ
  have ht := S.threshold_pos
  have hL := (S.patch 0).L_pos
  have hc : 0 ≤ c := by unfold c; positivity
  apply (pi_norm_le_iff_of_nonneg hc).mpr
  intro i
  rw [bundle]
  split
  · rename_i hi
    have hh := h.live_bound hi
    rw [Prod.norm_def]
    apply max_le
    · apply (pi_norm_le_iff_of_nonneg hc).mpr
      intro j
      rw [Real.norm_eq_abs]
      exact (hv _ _ _).trans (by unfold c; linarith [show 0 < 1 / Patches.threshold L δ by positivity])
    · apply (pi_norm_le_iff_of_nonneg hc).mpr
      intro j
      rw [Real.norm_eq_abs]
      change |B.attr D p i j| ≤ c
      fin_cases j
      · exact (B.slope_bound _).trans (by unfold c; linarith [show 0 < 1 / Patches.threshold L δ by positivity])
      · change |B.wx D (B.atRole p i)| ≤ c
        unfold c
        linarith only [hh,hK,hL,abs_nonneg (B.wy D (B.atRole p i))]
      · change |B.wy D (B.atRole p i)| ≤ c
        unfold c
        linarith only [hh,hK,hL,abs_nonneg (B.wx D (B.atRole p i))]
  · rw [norm_zero]
    exact hc

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteMeasured

section SourceFiniteRead

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace Rooted

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {q : ℕ → Index}

open Patches.Data

variable {d J : ℕ} {V : ℕ → B.Assignment d} {v : B'.Decoration d}

def lookup (B : Rooted S) (x : Index) : B.Node :=
  if h : S.active (S.atIndex B.root x) then ⟨x,h⟩ else B.center

def windowMask (B : Rooted S) (D : S.Data) (J : ℕ) (k : Kind) : Mask (Window.Cells J) :=
  fun n x => S.active (S.atIndex B.root (Window.decode J n x)) ∧
    B.sees D k (B.lookup (Window.decode J n x))

def windowData (B : Rooted S) (D : S.Data) {d : ℕ} (J : ℕ) (V : ℕ → B.Assignment d) :
    ∀ n, Window.Cells J n → Bundle d :=
  fun n x => B.bundle D (V n) (B.lookup (Window.decode J n x))

def Recorded (B : Rooted S) (D : S.Data) {d : ℕ} (J : ℕ) (V : ℕ → B.Assignment d)
    (r : Root (Window.Cells J)) : Prop :=
  ∀ k : Kind, TestedField (Window.plane J) (B.windowMask D J k) (B.windowData D J V) r

theorem Good.recorded (h : B.Good D) (J : ℕ)
    {K : ℝ} (hK : 0 < K) (hv : ∀ n p i j, |V n p i j| ≤ K) :
    Typical (B.Recorded D J V) := by
  apply Typical.all
  intro k
  apply bounded_tests _ _ _ (M := K+L+1/Patches.threshold L δ)
  · have := S.threshold_pos
    have := (S.patch 0).L_pos
    positivity
  · intro n x _
    exact h.bundle_bound hK (hv n) _

def Transfers (B B' : Rooted S) (D : S.Data) {d : ℕ} (q : ℕ → Index)
    (V : ℕ → B.Assignment d) (v : B'.Decoration d) : Prop :=
  ∀ p : B'.Node, ∀ i, B'.live D (B'.atRole p i) →
    Tendsto (fun n => V n (B.copyNode q p n) i) U (𝓝 (v (B'.atRole p i)))

namespace Transport

variable (H : Transport B B' G q)

include H in
theorem copy_sees (k : Kind) (p : B'.Node) :
    ∀ᶠ n in U, B.sees D k (B.copyNode q p n) ↔ B'.sees D k p := by
  have he : B'.sees D k p ↔ ∀ᶠ n in U, B.sees D k (B.copyNode q p n) := by
    cases k with
    | none => exact H.copy_chosen _
    | some i => exact H.copy_live _ _
  rw [he]
  exact eventual_truth _

include H in
theorem copy_bundle (h : Transfers B B' D q V v) (p : B'.Node) :
    Tendsto (fun n => B.bundle D (V n) (B.copyNode q p n)) U
      (𝓝 (B'.readBundle D v p)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have he := H.copy_sees (some i) p
  unfold readBundle bundle
  by_cases hi : B'.live D (B'.atRole p i)
  · rw [if_pos hi]
    have ha : Tendsto (fun n => B.attr D (B.copyNode q p n) i) U
        (𝓝 (B'.attr D p i)) := tendsto_pi_nhds.mpr (fun c => H.copy_attr p i c)
    apply ((h p i hi).prodMk_nhds ha).congr'
    filter_upwards [he] with n hn
    rw [if_pos (show B.live D _ from hn.mpr hi)]
  · rw [if_neg hi]
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    rw [if_neg (show ¬ B.live D _ from mt hn.mp hi)]

variable {r : Root (Window.Cells J)}

theorem field_eq (H : Transport B B' G (Window.centers J r))
    (h : Transfers B B' D (Window.centers J r) V v) (hi : Window.Interior J r)
    (k : Kind) {f : Bundle d → ℝ} (hf : Continuous f) :
    (Window.plane J).field r (testValues (B.windowMask D J k) (B.windowData D J V) f)
      = B'.readValues D v k f := by
  funext x
  let s := move ((Window.plane J).translate x) r
  let g := testValues (B.windowMask D J k) (B.windowData D J V) f
  have he : ∀ᶠ n in U, Window.decode J n (s n) = Window.centers J r n + x :=
    Window.shift J hi x
  suffices Tendsto (sample s g) U (𝓝 (B'.readValues D v k f x)) from this.limUnder_eq
  by_cases hx : S.active (S.atIndex B'.root x)
  · let p : B'.Node := ⟨x,hx⟩
    have hp : ∀ᶠ n in U, S.active (S.atIndex B.root (Window.centers J r n + x)) :=
      (H.active x).mp hx
    have hh := H.copy_sees k p
    have hw := (hf.tendsto _).comp (H.copy_bundle h p)
    have hc : B'.readValues D v k f x =
        if B'.sees D k p then f (B'.readBundle D v p) else 0 := B'.cells_node _ p
    rw [hc]
    by_cases hk : B'.sees D k p
    · rw [if_pos hk]
      apply hw.congr'
      filter_upwards [he,hp,hh] with n hn ha hb
      unfold sample g testValues windowMask windowData
      rw [hn,if_pos (show S.active _ ∧ B.sees D k (B.lookup (Window.centers J r n + x))
        from ⟨ha,hb.mpr hk⟩)]
      rfl
    · rw [if_neg hk]
      apply tendsto_const_nhds.congr'
      filter_upwards [he,hh] with n hn hb
      unfold sample g testValues windowMask
      rw [hn,if_neg (fun h => hk (hb.mp h.2))]
  · have hz : B'.readValues D v k f x = 0 := by rw [readValues,cells,dif_neg hx]
    rw [hz]
    apply tendsto_const_nhds.congr'
    filter_upwards [he,H.inactive hx] with n hn ha
    unfold sample g testValues windowMask
    rw [hn,if_neg (fun h => ha h.1)]

theorem measured (H : Transport B B' G (Window.centers J r))
    (h : Transfers B B' D (Window.centers J r) V v) (hi : Window.Interior J r)
    (ht : B.Recorded D J V r)
    (hb : ∃ K : ℝ, 0 < K ∧ ∀ l, ∀ j, |v l j| ≤ K) :
    B'.Measured D v := by
  refine ⟨hb,?_⟩
  intro k f hf
  obtain ⟨c,hc,he⟩ := ht k f hf
  rw [H.field_eq h hi k hf] at hc he
  refine ⟨c,hc,?_⟩
  intro hnn p hp hf'
  apply he hnn p
  rwa [readValues,B'.cells_node,if_pos hp]

end Transport

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteRead

section SourceFiniteInitial

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace Rooted

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {q : ℕ → Index}

open Patches.Data

structure ListData (G : Schedule D.tests) (B : Rooted S) {d : ℕ} (v : B.Decoration d) :
    Prop where
  root : Admissible G B
  measured : B.Measured D v
  redraws : B.Redraws D v
  spans : B.Spans D v
  one : ∃ j, ∀ l, B.live D l → v l j = 1
  slope : ∃ j, ∀ l, B.live D l → v l j = B.slope l

def firstPair (B : Rooted S) : B.Decoration 2 := fun l => ![1,B.slope l]

theorem firstPair_bound (B : Rooted S) (l : B.Carrier) (j : Fin 2) :
    |B.firstPair l j| ≤ L := by
  fin_cases j
  · exact abs_one.le.trans (S.patch 0).one_le
  · exact B.slope_bound _

theorem firstPair_redraws (B : Rooted S) (D : S.Data) : B.Redraws D B.firstPair := by
  intro p _ j
  fin_cases j
  · exact redraw_iff.mp (redraw_one B.atRole B.slope) p
  · exact redraw_iff.mp (redraw_slope B.atRole B.slope) p

theorem Admissible.firstPair_spans (h : Admissible G B) :
    B.Spans D B.firstPair := by
  intro θ hh
  let m := fun i => B.slope (B.atRole B.center i)
  have he (i) : θ 0 + m i * θ 1 = 0 := by
    have hu := hh _ (h.rich.good.chosen_live h.chosen i)
    simpa [firstPair, Fin.sum_univ_two, m] using hu
  have hn : m 0 ≠ m 1 := by
    have hs : a ≤ |m 0 - m 1| := B.cross (i := (B.center,0)) (j := (B.center,1)) (show (0:Fin 4) ≠ 1 by decide)
    exact sub_ne_zero.mp (abs_pos.mp ((S.patch 0).pos.trans_le hs))
  have hz : θ 1 = 0 := by
    by_contra ht
    exact hn (mul_right_cancel₀ ht (by linarith only [he 0,he 1]))
  funext i
  fin_cases i
  · simpa [hz] using he 0
  · exact hz

theorem Admissible.many (h : Admissible G B) :
    ∃ E, Window.Populous 1 E ∧
      ∀ n, ∀ p ∈ E n, observed S.plane B.root D.markedCells p := by
  let A := observed S.plane B.root D.markedCells
  obtain ⟨c,hc,hm⟩ := h.rich.density
  refine ⟨fun n => votes A n n, ⟨.of_forall fun n => ?_,c/2,half_pos hc,?_⟩,
    fun _ _ hp => (mem_votes.mp hp).2⟩
  · rw [one_mul]
    exact fun _ hp => corner_subset _ (mem_votes.mp hp).1
  · filter_upwards [(RectMean.votes_near hm.1 (half_pos hc)).filter_mono U_le] with n hn
    rw [sub_half] at hn
    exact hn.1

theorem first_list (G : Schedule D.tests) :
    ∃ B : Rooted S, ListData G B B.firstPair := by
  obtain ⟨B,h⟩ := admissible_exists G
  let V : ℕ → B.Assignment 2 := fun _ p i => B.firstPair (B.atRole p i)
  obtain ⟨E,hE,hm⟩ := h.many
  have hu := h.rich.good.recorded (V := V) 1 (S.patch 0).L_pos
    (fun _ _ _ _ => B.firstPair_bound _ _)
  obtain ⟨r,⟨ht,hr⟩,hi,he⟩ := hE.select ((h.transport 1).and hu)
  obtain ⟨B',H⟩ := ht hi (he.mono fun n => hm n _)
  have hv : Transfers B B' D (Window.centers 1 r) V B'.firstPair := by
    intro p i _
    apply tendsto_pi_nhds.mpr
    intro j
    fin_cases j
    · exact tendsto_const_nhds
    · exact H.copy_slope p i
  exact ⟨B',H.target,H.measured hv hi hr ⟨L,(S.patch 0).L_pos,B'.firstPair_bound⟩,
    B'.firstPair_redraws D,H.target.firstPair_spans,⟨0,fun _ _ => rfl⟩,⟨1,fun _ _ => rfl⟩⟩

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteInitial

section SourceFiniteBadRoots

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace Rooted

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {q : ℕ → Index}

open Patches.Data

variable {d J t : ℕ} {v : B.Decoration d} {C ε : ℝ} {E : ℕ → Set Index}
    {z : ℕ → B.Node → Fin 4 → ℝ}

theorem GoodNear.weaken {x y : Index} {s k : ℕ} {w : B.Node → Fin 4 → ℝ} {a b : ℝ}
    (h : B.GoodNear D w x s a) (hxy : y ∈ box x k) (hst : t+k ≤ s) (hab : a ≤ b) :
    B.GoodNear D w y t b := by
  have he : box y t ⊆ box x s := fun _ hp => box_mono hst (mem_box_add hp hxy)
  exact ⟨fun p hp hc => (h.1 p (he hp) hc).trans hab,
    fun p u hp hu i hi hl => (h.2 p u (he hp) (he hu) i hi hl).trans hab⟩

theorem FitsNear.reduce {x y : Index} {k : ℕ} {w : B.Node → Fin 4 → ℝ}
    (h : B.FitsNear D v C w y (t+k) ε) (hxy : y ∈ box x k) :
    B.FitsNear D v C w x t ε := by
  obtain ⟨θ,hθ,hh⟩ := h
  exact ⟨θ,hθ,fun p hp => hh p (mem_box_add hp (mem_box_comm.mp hxy))⟩

def trials (E : ℕ → Set Index) (D : S.Data) (v : B.Decoration d) (C : ℝ)
    (z : ℕ → B.Node → Fin 4 → ℝ) (J t : ℕ) (ε : ℝ) (n : ℕ) :=
  (box (0,0) (J*n)).filter fun q => q ∈ E n ∧ ¬ B.FitsNear D v C (z n) q t ε

theorem trials_many (h : ¬ MostCenters J E (fun n q => B.FitsNear D v C (z n) q t ε)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in U,
      η*(n:ℝ)^2 ≤ (trials E D v C z J t ε n).card := by
  unfold MostCenters at h
  push Not at h
  obtain ⟨η,hη,hh⟩ := h
  refine ⟨η,hη,?_⟩
  exact hh

theorem many_candidates (h : B.Rich G)
    (hg : ∀ s : ℕ, ∀ b : ℝ, 0 < b → MostCenters J E (fun n q => B.GoodNear D (z n) q s b))
    (hf : ¬ MostCenters J E (fun n q => B.FitsNear D v C (z n) q t ε)) :
    ∃ k : ℕ, ∃ s : ℕ → ℕ, Tendsto s U atTop ∧ ∃ F : ℕ → Finset Index,
      Window.Populous J F ∧ ∀ n, ∀ x ∈ F n,
        (¬ B.FitsNear D v C (z n) x t ε) ∧ B.GoodNear D (z n) x (s n) (dyad (s n)) ∧
        ∃ y ∈ box x k, observed S.plane B.root D.markedCells y := by
  obtain ⟨η,hη,hh⟩ := trials_many hf
  let A := observed S.plane B.root D.markedCells
  let f := fun x => gate (A x)
  obtain ⟨c,hc,hm⟩ := h.density
  have ht : 0 < η/4 := by positivity
  obtain ⟨k,hk⟩ := Window.few_miss J hm hc ht
  let W := fun n => (box (0,0) (J*n)).filter (Window.Miss f k)
  let V := fun j n => (box (0,0) (J*n)).filter fun q =>
    q ∈ E n ∧ ¬ B.GoodNear D (z n) q j (dyad j)
  have he (j) : ∀ᶠ n in U, ((V j n).card:ℝ) < η/4*(n:ℝ)^2 :=
    hg j _ (dyad_pos j) _ ht
  obtain ⟨s,hs,hv⟩ := slow _ he
  let R := trials E D v C z J t ε
  let F := fun n => R n \ (V (s n) n ∪ W n)
  refine ⟨k,s,hs,F,⟨?_,η/2,half_pos hη,?_⟩,?_⟩
  · exact .of_forall fun _ _ hp => (mem_filter.mp (mem_sdiff.mp hp).1).1
  · filter_upwards [hh,hk,hv] with n hn hw hv'
    have hcard : (R n).card ≤ (F n).card + ((V (s n) n).card + (W n).card) := by
      apply le_trans _ (Nat.add_le_add_left (card_union_le _ _) _)
      exact (card_le_card (show R n ⊆ F n ∪ (V (s n) n ∪ W n) from by
        intro x hx
        by_cases hp : x ∈ V (s n) n ∪ W n
        · exact mem_union_right _ hp
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hp⟩))).trans (card_union_le _ _)
    have hle := Nat.cast_le (α := ℝ) |>.mpr hcard
    push_cast at hle
    change ((W n).card:ℝ) ≤ _ at hw
    change η * (n:ℝ)^2 ≤ (R n).card at hn
    linarith only [hle,hw,hn,hv' (s n) le_rfl]
  · intro n x hx
    obtain ⟨hx,hb⟩ := mem_sdiff.mp hx
    obtain ⟨hi,ha,hf'⟩ := mem_filter.mp hx
    refine ⟨hf',?_,?_⟩
    · exact by_contra fun hp => hb (mem_union_left _ (mem_filter.mpr ⟨hi,ha,hp⟩))
    · have hmiss : ¬ Window.Miss f k x :=
        fun hp => hb (mem_union_right _ (mem_filter.mpr ⟨hi,hp⟩))
      unfold Window.Miss at hmiss
      push Not at hmiss
      obtain ⟨y,hy,hh⟩ := hmiss
      refine ⟨x+y,box_shift _ hy,?_⟩
      by_contra he
      exact hh.ne' (gate_of_not he)

def Nearby (B : Rooted S) (D : S.Data) (F : ℕ → Finset Index) (k n : ℕ) :=
  (F n).biUnion fun x => (box x k).filter (observed S.plane B.root D.markedCells)

theorem nearby_populous {F : ℕ → Finset Index} (h : Window.Populous J F) (k : ℕ)
    (he : ∀ n, ∀ x ∈ F n, ∃ y ∈ box x k, observed S.plane B.root D.markedCells y) :
    Window.Populous (J+k) (B.Nearby D F k) := by
  obtain ⟨η,hη,hh⟩ := h.dense
  refine ⟨?_,η/(2*(k:ℝ)+1)^2,by positivity,?_⟩
  · filter_upwards [h.inside,(eventually_ge_atTop 1).filter_mono U_le] with n hn ht
    intro y hy
    obtain ⟨x,hx,hx'⟩ := mem_biUnion.mp hy
    apply box_mono _ (mem_box_add (mem_filter.mp hx').1 (hn hx))
    rw [add_mul,add_comm]
    exact Nat.add_le_add le_rfl (Nat.le_mul_of_pos_right _ ht)
  · filter_upwards [hh] with n hn
    let V := B.Nearby D F k n
    have hc : (F n).card ≤ V.card * (2*k+1)^2 := by
      have hh : F n ⊆ V.biUnion (fun y => box y k) := by
        intro x hx
        obtain ⟨y,hy,hz⟩ := he n x hx
        exact mem_biUnion.mpr ⟨y,mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hy,hz⟩⟩,
          mem_box_comm.mp hy⟩
      exact ((card_le_card hh).trans card_biUnion_le).trans (by
        simp only [card_box,sum_const,smul_eq_mul,le_refl])
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact hn.trans (by exact_mod_cast hc)

theorem bad_roots (h : B.Rich G)
    (hg : ∀ s : ℕ, ∀ b : ℝ, 0 < b → MostCenters J E (fun n q => B.GoodNear D (z n) q s b))
    (hf : ¬ MostCenters J E (fun n q => B.FitsNear D v C (z n) q t ε)) :
    ∃ J' t' : ℕ, ∃ F : ℕ → Finset Index,
      Window.Populous J' F ∧ (∀ n, ∀ x ∈ F n, observed S.plane B.root D.markedCells x ∧
        ¬ B.FitsNear D v C (z n) x t' ε) ∧
      ∀ m : ℕ, ∀ b : ℝ, 0 < b → ∀ᶠ n in U, ∀ x ∈ F n, B.GoodNear D (z n) x m b := by
  obtain ⟨k,s,hs,X,hX,hh⟩ := many_candidates h hg hf
  let F := B.Nearby D X k
  refine ⟨J+k,t+k,F,nearby_populous hX k (fun n x hx => (hh n x hx).2.2),?_,?_⟩
  · intro n y hy
    obtain ⟨x,hx,hp⟩ := mem_biUnion.mp hy
    obtain ⟨hxy,hm⟩ := mem_filter.mp hp
    exact ⟨hm,fun he => (hh n _ hx).1 (he.reduce hxy)⟩
  · intro m b hb
    filter_upwards [hs.eventually (eventually_ge_atTop (m+k)),
      (tendsto_order.mp (dyad_zero.comp hs)).2 _ hb] with n hn hk
    intro y hy
    obtain ⟨x,hx,hp⟩ := mem_biUnion.mp hy
    exact (hh n _ hx).2.1.weaken (mem_filter.mp hp).1 hn hk.le

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteBadRoots

section SourceFiniteSpanning

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace Rooted

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {q : ℕ → Index}

open Patches.Data

variable {d : ℕ} {v : B.Decoration d} {w : B'.Decoration d}

theorem Spans.coefficient (h : B.Spans D v) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ θ : Fin d → ℝ,
      (∀ l, B.live D l → |∑ j, v l j * θ j| ≤ K) → ∀ j, |θ j| ≤ C := by
  by_contra! he
  choose θ hb j hj using fun n : ℕ => he ((n:ℝ)+1) (by positivity)
  have hn (n : ℕ) : (n:ℝ)+1 ≤ ‖θ n‖ := by
    exact (hj n).le.trans (norm_le_pi_norm (θ n) (j n))
  have hp (n) : 0 < ‖θ n‖ := lt_of_lt_of_le (by positivity) (hn n)
  let f := fun n => ‖θ n‖⁻¹ • θ n
  have hf (n) : ‖f n‖ = 1 := by
    rw [show f n = _ from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hp n)).le,
      inv_mul_cancel₀ (hp n).ne']
  have hl : Tendsto f U (𝓝 (limit f)) := by
    apply limit_compact (isCompact_closedBall (0 : Fin d → ℝ) 1)
    exact .of_forall fun n => by rw [Metric.mem_closedBall,dist_zero_right,hf]
  have hg : Tendsto (fun n => ‖θ n‖) U atTop :=
    tendsto_atTop_mono' U (.of_forall fun n => (le_add_of_nonneg_right zero_le_one).trans (hn n))
      (tendsto_natCast_atTop_atTop.mono_left U_le)
  have hz : limit f = 0 := by
    apply h
    intro l hh
    have hc : Continuous (fun x : Fin d → ℝ => |∑ i, v l i * x i|) := by fun_prop
    apply abs_eq_zero.mp
    apply le_antisymm _ (abs_nonneg _)
    apply le_of_tendsto_of_tendsto' ((hc.tendsto _).comp hl) (hg.const_div_atTop K)
    intro n
    have h₁ : ∑ i, v l i * f n i = (∑ i, v l i * θ n i) / ‖θ n‖ := by
      rw [sum_div]
      apply sum_congr rfl
      intro i _
      simp [f,div_eq_mul_inv]
      ring
    simp only [Function.comp_apply,h₁,abs_div,abs_of_pos (hp n)]
    exact div_le_div_of_nonneg_right (hb n l hh) (hp n).le
  have heq : ‖limit f‖ = 1 :=
    tendsto_nhds_unique_of_eventuallyEq hl.norm tendsto_const_nhds (.of_forall hf)
  rw [hz,norm_zero] at heq
  exact zero_ne_one heq

def Covers (B B' : Rooted S) (D : S.Data) {d : ℕ} (v : B.Decoration d) (w : B'.Decoration d) :
    Prop :=
  ∀ l, B.live D l → ∀ j, ∃ l', B'.live D l' ∧ ‖w l' - v l‖ ≤ dyad j

theorem Covers.bound (h : Covers B B' D v w) {K : ℝ} {θ : Fin d → ℝ}
    (hb : ∀ l', B'.live D l' → |∑ j, w l' j * θ j| ≤ K) :
    ∀ l, B.live D l → |∑ j, v l j * θ j| ≤ K := by
  intro l hl
  choose u hu he using h l hl
  have hh : Tendsto (fun k => w (u k)) atTop (𝓝 (v l)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(tendsto_order.mp dyad_zero).2 _ hε] with k hk
    rw [dist_eq_norm]
    exact (he k).trans_lt hk
  have hc : Continuous (fun x : Fin d → ℝ => |∑ i, x i * θ i|) := by fun_prop
  exact le_of_tendsto' ((hc.tendsto _).comp hh) fun k => hb _ (hu k)

theorem Covers.spans (h : Covers B B' D v w) (hs : B.Spans D v) : B'.Spans D w := by
  intro θ hθ
  have hb := h.bound (K := 0) (θ := θ) (fun l hl => by rw [hθ _ hl,abs_zero])
  exact hs θ fun l hl => abs_eq_zero.mp ((hb l hl).antisymm (abs_nonneg _))

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteSpanning

section SourceFiniteCover

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace Rooted

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {q : ℕ → Index}

open Patches.Data

variable {d : ℕ} {v : B.Decoration d} {w : B'.Decoration d}

def Recaptures (B : Rooted S) (D : S.Data) {d : ℕ} (v : B.Decoration d) (q : ℕ → Index) :
    Prop :=
  ∀ l, B.live D l → ∀ j, ∃ x : Index, ∀ᶠ n in U, ∃ p : B.Node, p.val = q n + x ∧
    B.live D (B.atRole p (B.role l)) ∧ ‖v (B.atRole p (B.role l)) - v l‖ < dyad j

theorem Measured.recapture (h : B.Measured D v) (J : ℕ) :
    Typical (fun r : Root (Window.Cells J) => Window.Interior J r →
      B.Recaptures D v (Window.centers J r)) := by
  let Good := fun (l : {l : B.Carrier // B.live D l}) (j : ℕ) (r : Root (Window.Cells J)) =>
    Window.Interior J r → ∃ x : Index, ∀ᶠ n in U, ∃ p : B.Node, p.val = Window.centers J r n + x ∧
      B.live D (B.atRole p (B.role l.val)) ∧ ‖v (B.atRole p (B.role l.val)) - v l.val‖ < dyad j
  have hh (l : B.Carrier) (hl : B.live D l) (j : ℕ) : Typical (Good ⟨l,hl⟩ j) := by
    let i := B.role l
    let f := fun x : Bundle d => max (dyad j - ‖(x i).1 - v l‖) 0
    have hf : Continuous f := by unfold f; fun_prop
    obtain ⟨c,hc,he⟩ := h.law (some i) f hf
    have hp : B.atRole (B.rep l).1 i = l := B.carrier_rep l
    have hm : B.sees D (some i) (B.rep l).1 := by rw [sees,hp]; exact hl
    have hpos : 0 < c := by
      apply he (fun _ => le_max_right _ _) _ hm
      unfold f readBundle bundle
      rw [hp,if_pos hl]
      simp only [hp,sub_self,norm_zero,sub_zero]
      exact lt_of_lt_of_le (dyad_pos _) (le_max_left _ _)
    apply (Window.seen J hc hpos).mono
    intro r hr hi
    obtain ⟨x,hx⟩ := hr hi
    refine ⟨x,?_⟩
    filter_upwards [hx] with n hn
    unfold readValues cells at hn
    split at hn
    · rename_i hq
      let p : B.Node := ⟨Window.centers J r n + x,hq⟩
      change 0 < (if B.sees D (some i) p then f (B.readBundle D v p) else 0) at hn
      rw [sees] at hn
      split at hn
      · rename_i hu
        refine ⟨p,rfl,hu,?_⟩
        unfold f readBundle bundle at hn
        rw [if_pos hu,lt_max_iff] at hn
        exact sub_pos.mp (hn.resolve_right (lt_irrefl _))
      · exact (lt_irrefl _ hn).elim
    · exact (lt_irrefl _ hn).elim
  have ht := Typical.all (fun l : {l : B.Carrier // B.live D l} =>
    Typical.nat (fun j => hh l l.2 j))
  exact ht.mono fun _ hr hi l hl j => hr ⟨l,hl⟩ j hi

theorem Transport.cover (H : Transport B B' G q)
    (hu : B.Recaptures D v q)
    (hv : ∀ p : B'.Node, ∀ i, B'.live D (B'.atRole p i) →
      Tendsto (fun n => v (B.atRole (B.copyNode q p n) i)) U (𝓝 (w (B'.atRole p i)))) :
    Covers B B' D v w := by
  intro l hl j
  obtain ⟨x,hx⟩ := hu l hl j
  have hp : S.active (S.atIndex B'.root x) := by
    apply (H.active x).mpr
    filter_upwards [hx] with n hn
    obtain ⟨p,he,_⟩ := hn
    rw [← he]
    exact p.2
  let p : B'.Node := ⟨x,hp⟩
  let i := B.role l
  have hh : ∀ᶠ n in U, B.live D (B.atRole (B.copyNode q p n) i) ∧
      ‖v (B.atRole (B.copyNode q p n) i) - v l‖ < dyad j := by
    filter_upwards [hx,H.copy p] with n hn hk
    obtain ⟨u,he,hu⟩ := hn
    rw [show B.copyNode q p n = u from Subtype.ext (hk.trans he.symm)]
    exact hu
  have he := (H.copy_live p i).mpr (hh.mono fun _ hn => hn.1)
  exact ⟨_,he,le_of_tendsto ((hv p i he).sub_const (v l)).norm
    (hh.mono fun _ hn => hn.2.le)⟩

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteCover

section SourceFiniteClone

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace Rooted

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {q : ℕ → Index}

open Patches.Data

variable {d : ℕ} {v : B.Decoration d} {w : B'.Decoration d}

variable {z : ℕ → B.Node → Fin 4 → ℝ} {g : B'.Carrier → ℝ}

def Along (B : Rooted S) (D : S.Data) (q : ℕ → Index) (z : ℕ → B.Node → Fin 4 → ℝ) : Prop :=
  ∀ t : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in U, B.GoodNear D (z n) (q n) t ε

def OldLimit (B B' : Rooted S) (D : S.Data) (q : ℕ → Index)
    (v : B.Decoration d) (w : B'.Decoration d) : Prop :=
  ∀ p : B'.Node, ∀ i, B'.live D (B'.atRole p i) →
    Tendsto (fun n => v (B.atRole (B.copyNode q p n) i)) U (𝓝 (w (B'.atRole p i)))

def NewLimit (B B' : Rooted S) (D : S.Data) (q : ℕ → Index)
    (z : ℕ → B.Node → Fin 4 → ℝ) (g : B'.Carrier → ℝ) : Prop :=
  ∀ p : B'.Node, ∀ i, B'.live D (B'.atRole p i) →
    Tendsto (fun n => z n (B.copyNode q p n) i) U (𝓝 (g (B'.atRole p i)))

namespace Transport

variable (H : Transport B B' G q)

include H in
theorem copy_mem (p : B'.Node) {t : ℕ} (ht : reach p ≤ t) :
    ∀ᶠ n in U, (B.copyNode q p n).val ∈ box (q n) t := by
  filter_upwards [H.copy p] with n hn
  rw [hn]
  exact box_mono ht (reach_mem _ _)

include H in
theorem old_limit {K : ℝ} (hb : ∀ l, ∀ j, |v l j| ≤ K) :
    ∃ w : B'.Decoration d, OldLimit B B' D q v w ∧ ∀ l, ∀ j, |w l j| ≤ K := by
  let f := fun l n => v (B.atRole (B.copyNode q (B'.rep l).1 n) (B'.rep l).2)
  let w := fun l j => limit (fun n => f l n j)
  have he (l) (j) : Tendsto (fun n => f l n j) U (𝓝 (w l j)) :=
    limit_bounded (.of_forall fun _ => hb _ _)
  refine ⟨w,?_,fun l j => le_of_tendsto' (he l j).abs fun _ => hb _ _⟩
  intro p i _
  let l := B'.atRole p i
  have hh : B'.atRole (B'.rep l).1 (B'.rep l).2 = B'.atRole p i := B'.carrier_rep l
  apply (show Tendsto (f l) U (𝓝 (w l)) from tendsto_pi_nhds.mpr (he l)).congr'
  exact (H.copy_carrier hh).mono fun _ hn => congrArg v hn

include H in
theorem along_change (ha : B.Along D q z) {p u : B'.Node} {i j : Fin 4}
    (hl : B'.live D (B'.atRole p i)) (he : B'.atRole p i = B'.atRole u j) :
    Tendsto (fun n => z n (B.copyNode q p n) i - z n (B.copyNode q u n) j) U (𝓝 0) := by
  have hh : i = j := B'.same_role (i := (p,i)) (j := (u,j)) he
  subst j
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let t := max (reach p) (reach u)
  filter_upwards [ha t _ (half_pos hε),H.copy_mem p (le_max_left _ (reach u)),
    H.copy_mem u (le_max_right (reach p) _),H.copy_carrier he,(H.copy_live p i).mp hl]
    with n hn hp hu hk hv
  rw [Real.dist_eq,sub_zero]
  exact (hn.2 _ _ hp hu i hk hv).trans_lt (half_lt_self hε)

include H in
theorem new_limit {K : ℝ} (hb : ∀ n p i, |z n p i| ≤ K) (ha : B.Along D q z) :
    ∃ g : B'.Carrier → ℝ, NewLimit B B' D q z g ∧ ∀ l, |g l| ≤ K := by
  let f := fun l n => z n (B.copyNode q (B'.rep l).1 n) (B'.rep l).2
  let g := fun l => limit (f l)
  have he (l) : Tendsto (f l) U (𝓝 (g l)) := limit_bounded (.of_forall fun _ => hb _ _ _)
  refine ⟨g,?_,fun l => le_of_tendsto' (he l).abs fun _ => hb _ _ _⟩
  intro p i hp
  let l := B'.atRole p i
  have hh : B'.atRole p i = B'.atRole (B'.rep l).1 (B'.rep l).2 := (B'.carrier_rep l).symm
  have hu := (H.along_change ha hp hh).add (he l)
  rw [zero_add] at hu
  apply hu.congr'
  exact .of_forall fun _ => sub_add_cancel _ _

end Transport

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteClone

section SourceFiniteCloneDet

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace Rooted

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {q : ℕ → Index}

open Patches.Data

variable {d : ℕ} {v : B.Decoration d} {w : B'.Decoration d}

variable {z : ℕ → B.Node → Fin 4 → ℝ} {g : B'.Carrier → ℝ}

theorem det_limit {x y : ℕ → Fin 4 → ℝ} {m u : Fin 4 → ℝ}
    (hx : ∀ i, Tendsto (fun n => x n i) U (𝓝 (m i)))
    (hy : ∀ i, Tendsto (fun n => y n i) U (𝓝 (u i))) :
    Tendsto (fun n => detTest (x n) (y n)) U (𝓝 (detTest m u)) :=
  tendsto_pi_nhds.mpr fun r =>
    ((((hx 1).sub (hx r)).mul (hy 0)).add (((hx r).sub (hx 0)).mul (hy 1))).add
      (((hx 0).sub (hx 1)).mul (hy r))

namespace Transport

variable (H : Transport B B' G q)

include H in
theorem old_redraw (h : OldLimit B B' D q v w) (hv : B.Redraws D v) :
    B'.Redraws D w := by
  intro p hp j
  let s := fun n => B.copyNode q p n
  let x := fun n => B.slope ∘ B.atRole (s n)
  let y := fun n i => v (B.atRole (s n) i) j
  have hh := det_limit (x := x) (y := y) (m := B'.slope ∘ B'.atRole p)
    (u := fun i => w (B'.atRole p i) j) (H.copy_slope p)
      (fun i => (tendsto_pi_nhds.mp (h p i (H.target.rich.good.chosen_live hp i))) j)
  exact tendsto_nhds_unique_of_eventuallyEq hh tendsto_const_nhds
    (((H.copy_chosen p).mp hp).mono fun _ hn => hv _ hn j)

include H in
theorem new_redraw (h : NewLimit B B' D q z g) (ha : B.Along D q z) (p : B'.Node)
    (hp : B'.chosen D p) :
    detTest (B'.slope ∘ B'.atRole p) (g ∘ B'.atRole p) = 0 := by
  let s := fun n => B.copyNode q p n
  let x := fun n => B.slope ∘ B.atRole (s n)
  let y := fun n => z n (s n)
  have hh := det_limit (x := x) (y := y) (m := B'.slope ∘ B'.atRole p)
    (u := g ∘ B'.atRole p) (H.copy_slope p)
      (fun i => h p i (H.target.rich.good.chosen_live hp i))
  apply tendsto_nhds_unique hh
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ha (reach p) _ (half_pos hε), H.copy_mem p le_rfl, (H.copy_chosen p).mp hp]
    with n hn hm hk
  rw [dist_zero_right]
  exact (hn.1 _ hm hk).trans_lt (half_lt_self hε)

include H in
theorem old_one (h : OldLimit B B' D q v w)
    (hv : ∃ j, ∀ l, B.live D l → v l j = 1) : ∃ j, ∀ l, B'.live D l → w l j = 1 := by
  obtain ⟨j,hj⟩ := hv
  refine ⟨j,fun l hl => ?_⟩
  let p := (B'.rep l).1
  let i := (B'.rep l).2
  have he : B'.atRole p i = l := B'.carrier_rep l
  have hh : B'.live D (B'.atRole p i) := he.symm ▸ hl
  have hw := tendsto_pi_nhds.mp (h p i hh) j
  rw [he] at hw
  exact tendsto_nhds_unique_of_eventuallyEq hw tendsto_const_nhds
    (((H.copy_live p i).mp hh).mono fun _ hn => hj _ hn)

include H in
theorem old_slope (h : OldLimit B B' D q v w)
    (hv : ∃ j, ∀ l, B.live D l → v l j = B.slope l) :
    ∃ j, ∀ l, B'.live D l → w l j = B'.slope l := by
  obtain ⟨j,hj⟩ := hv
  refine ⟨j,fun l hl => ?_⟩
  let p := (B'.rep l).1
  let i := (B'.rep l).2
  have he : B'.atRole p i = l := B'.carrier_rep l
  have hh : B'.live D (B'.atRole p i) := he.symm ▸ hl
  rw [← he]
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_pi_nhds.mp (h p i hh) j)
    (H.copy_slope p i) (((H.copy_live p i).mp hh).mono fun _ hn => hj _ hn)

end Transport

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteCloneDet

section SourceFiniteCloneFit

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace Rooted

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {q : ℕ → Index}

open Patches.Data

variable {d : ℕ} {v : B.Decoration d} {w : B'.Decoration d}

variable {z : ℕ → B.Node → Fin 4 → ℝ} {g : B'.Carrier → ℝ}

theorem Transport.fit (H : Transport B B' G q)
    (hv : OldLimit B B' D q v w) (hg : NewLimit B B' D q z g)
    {θ : Fin d → ℝ} (he : ∀ l, B'.live D l → g l = ∑ j, w l j * θ j)
    {C : ℝ} (hc : ∀ j, |θ j| ≤ C) (t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in U, B.FitsNear D v C (z n) (q n) t ε := by
  let P := fun (n : ℕ) (x : Index) (i : Fin 4) =>
    ∀ p : B.Node, p.val = q n+x → B.live D (B.atRole p i) →
      |z n p i - ∑ j, v (B.atRole p i) j * θ j| ≤ ε
  have hh (x : Index) (i : Fin 4) : ∀ᶠ n in U, P n x i := by
    by_cases hx : S.active (S.atIndex B'.root x)
    · let u : B'.Node := ⟨x,hx⟩
      by_cases hl : B'.live D (B'.atRole u i)
      · have ha : Continuous (fun v : Fin d → ℝ => ∑ j, v j * θ j) := by fun_prop
        have hw := ((hg u i hl).sub ((ha.tendsto _).comp (hv u i hl))).abs
        rw [he _ hl,sub_self,abs_zero] at hw
        filter_upwards [H.copy u,(tendsto_order.mp hw).2 _ hε] with n hn hk
        intro p hp _
        rw [show p = B.copyNode q u n from Subtype.ext (hp.trans hn.symm)]
        exact hk.le
      · have hh := Ultrafilter.eventually_not.mpr (mt (H.copy_live u i).mpr hl)
        filter_upwards [H.copy u,hh] with n hn hk
        intro p hp hv
        rw [show p = B.copyNode q u n from Subtype.ext (hp.trans hn.symm)] at hv
        exact (hk hv).elim
    · filter_upwards [H.inactive hx] with n hn
      intro p hp _
      rw [← hp] at hn
      exact (hn p.2).elim
  have hh' : ∀ᶠ n in U, ∀ x ∈ box (0,0) t, ∀ i, P n x i :=
    (eventually_all_finite (box (0,0) t).finite_toSet).mpr
      fun x _ => eventually_all.mpr (hh x)
  filter_upwards [hh'] with n hn
  refine ⟨θ,hc,?_⟩
  intro p hp i hl
  have hm : p.val - q n ∈ box (0,0) t := by
    rw [mem_box] at hp ⊢
    simp only [Prod.fst_sub,Prod.snd_sub]
    omega
  exact hn _ hm i p (add_sub_cancel _ _).symm hl

def extended (w : B.Decoration d) (g : B.Carrier → ℝ) : B.Decoration (d+1) :=
  fun l => Fin.cons (g l) (w l)

theorem extended_spans (hw : B'.Spans D w)
    (he : ¬ ∃ θ : Fin d → ℝ, ∀ l, B'.live D l → g l = ∑ j, w l j * θ j) :
    B'.Spans D (extended w g) := by
  intro θ hθ
  have hs (l) (hl : B'.live D l) :
      g l * θ 0 + ∑ j : Fin d, w l j * θ j.succ = 0 := by
    simpa only [Fin.sum_univ_succ,extended,Fin.cons_zero,Fin.cons_succ] using hθ l hl
  have hz : θ 0 = 0 := by
    by_contra hn
    apply he
    refine ⟨fun j => -(θ j.succ) / θ 0,?_⟩
    intro l hl
    simp only [← mul_div_assoc, mul_neg, sum_neg_distrib,← sum_div]
    rw [eq_div_iff hn]
    linarith only [hs l hl]
  have hu : (fun j : Fin d => θ j.succ) = 0 := by
    apply hw
    intro l hl
    simpa [hz] using hs l hl
  funext i
  refine Fin.cases hz ?_ i
  intro j
  exact congrFun hu j

theorem Transport.extra_spans (H : Transport B B' G q) (hc : Covers B B' D v w)
    (hs : B.Spans D v)
    (hv : OldLimit B B' D q v w) (hg : NewLimit B B' D q z g)
    {K C : ℝ} (hb : ∀ l, |g l| ≤ K)
    (hC : ∀ θ : Fin d → ℝ, (∀ l, B.live D l → |∑ j, v l j * θ j| ≤ K) → ∀ j, |θ j| ≤ C)
    {t : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ᶠ n in U, ¬ B.FitsNear D v C (z n) (q n) t ε) :
    B'.Spans D (extended w g) := by
  apply extended_spans (hc.spans hs)
  rintro ⟨θ,hθ⟩
  have he := hC θ (hc.bound (by intro l hl; rw [← hθ l hl]; exact hb l))
  obtain ⟨_,h₁,h₂⟩ := (hf.and (H.fit hv hg hθ he t hε)).exists
  exact h₁ h₂

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteCloneFit

section SourceFiniteAugment

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace Rooted

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {q : ℕ → Index}

open Patches.Data

variable {d : ℕ} {v : B.Decoration d} {w : B'.Decoration d}

variable {z : ℕ → B.Node → Fin 4 → ℝ} {g : B'.Carrier → ℝ}

def stacked (v : B.Decoration d) (z : ℕ → B.Node → Fin 4 → ℝ) :
    ℕ → B.Assignment (d+1) :=
  fun n p i => Fin.cons (z n p i) (v (B.atRole p i))

theorem stackBound {K M : ℝ} (hz : ∀ n p i, |z n p i| ≤ K)
    (hv : ∀ l, ∀ j, |v l j| ≤ M) :
    ∀ n p i j, |stacked v z n p i j| ≤ max K M := by
  intro n p i j
  refine Fin.cases ?_ (fun u => ?_) j
  · exact (hz _ _ _).trans (le_max_left _ _)
  · simpa only [stacked,Fin.cons_succ] using
      (hv (B.atRole p i) u).trans (le_max_right K M)

theorem extendedBound {K M : ℝ} (hg : ∀ l, |g l| ≤ K) (hw : ∀ l, ∀ j, |w l j| ≤ M) :
    ∀ l j, |extended w g l j| ≤ max K M := by
  intro l j
  refine Fin.cases ?_ (fun u => ?_) j
  · exact (hg _).trans (le_max_left _ _)
  · simpa only [extended,Fin.cons_succ] using (hw l u).trans (le_max_right K M)

theorem stacked_limit (hv : OldLimit B B' D q v w) (hg : NewLimit B B' D q z g) :
    Transfers B B' D q (stacked v z) (extended w g) := by
  intro p i hl
  apply tendsto_pi_nhds.mpr
  intro j
  refine Fin.cases ?_ (fun u => ?_) j
  · exact hg _ _ hl
  · simpa only [stacked,extended,Fin.cons_succ] using tendsto_pi_nhds.mp (hv p i hl) u

theorem extendedRedraws (hw : B'.Redraws D w)
    (hg : ∀ p : B'.Node, B'.chosen D p → detTest (B'.slope ∘ B'.atRole p)
      (g ∘ B'.atRole p) = 0) : B'.Redraws D (extended w g) := by
  intro p hp j
  refine Fin.cases ?_ (fun u => ?_) j
  · exact hg _ hp
  · simpa only [extended,Fin.cons_succ] using hw p hp u

theorem extended_preserves {f : B'.Carrier → ℝ}
    (h : ∃ j, ∀ l, B'.live D l → w l j = f l) :
    ∃ j, ∀ l, B'.live D l → extended w g l j = f l := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j.succ,fun l hl => by rw [extended,Fin.cons_succ,hj _ hl]⟩

theorem ListData.augment (h : ListData G B v) {K C : ℝ} (hK : 0 < K)
    (hC : ∀ θ : Fin d → ℝ, (∀ l, B.live D l → |∑ j, v l j * θ j| ≤ K) → ∀ j, |θ j| ≤ C)
    {J : ℕ} {E : ℕ → Set Index} (hb : ∀ n p i, |z n p i| ≤ K)
    (hg : ∀ t : ℕ, ∀ ε : ℝ, 0 < ε → MostCenters J E (fun n q => B.GoodNear D (z n) q t ε))
    {t : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hf : ¬ MostCenters J E (fun n q => B.FitsNear D v C (z n) q t ε)) :
    ∃ B' : Rooted S, ∃ w' : B'.Decoration (d+1), ListData G B' w' := by
  obtain ⟨J',t',F,hF,hbad,hgood⟩ := bad_roots h.root.rich hg hf
  obtain ⟨M,_,hm⟩ := h.measured.bounded
  have hp : 0 < max K M := hK.trans_le (le_max_left _ _)
  have he := h.root.rich.good.recorded J' hp (stackBound hb hm)
  obtain ⟨r,⟨hs,ht,hr⟩,hi,hx⟩ :=
    hF.select ((h.root.transport J').and (he.and (h.measured.recapture J')))
  let q := Window.centers J' r
  obtain ⟨B',H⟩ := hs hi (hx.mono fun n hn => (hbad n _ hn).1)
  have ha : B.Along D q z :=
    fun m b hb => (hx.and (hgood m b hb)).mono fun _ hn => hn.2 _ hn.1
  obtain ⟨w,hw,hw'⟩ := H.old_limit hm
  obtain ⟨g,hl,hl'⟩ := H.new_limit hb ha
  have hv := H.measured (stacked_limit hw hl) hi ht ⟨_,hp,extendedBound hl' hw'⟩
  have hc := H.cover (hr hi) (w := w) hw
  refine ⟨B',extended w g,H.target,hv,
    extendedRedraws (H.old_redraw hw h.redraws) (H.new_redraw hl ha),
    H.extra_spans hc h.spans hw hl hl' hC (t := t') hε (hx.mono fun n hn => (hbad n _ hn).2),
    ?_,?_⟩
  · exact extended_preserves (f := fun _ => 1) (H.old_one hw h.one)
  · exact extended_preserves (H.old_slope hw h.slope)

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteAugment

section SourceDimensionGram

open Filter Topology Finset
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Sweep.Dimension
variable {d : ℕ}

abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Triple (d : ℕ) := Fin 4 → Vec d

def dot (x y : Vec d) : ℝ := ∑ j, x j * y j

theorem dot_add (x y z : Vec d) : dot x (y+z) = dot x y + dot x z := by
  simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]

theorem dot_smul (x y : Vec d) (c : ℝ) : dot x (c • y) = c * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_left_comm (x _) c, mul_sum]

theorem dot_comm (x y : Vec d) : dot x y = dot y x :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem dot_self (x : Vec d) : 0 ≤ dot x x :=
  sum_nonneg fun _ _ => mul_self_nonneg _

def gramTest (x y : Vec d) (w : Triple d) := ∑ r, dot (w r) x * dot (w r) y

theorem gramTest_continuous (x y : Vec d) : Continuous (gramTest x y) := by
  unfold gramTest dot
  fun_prop

theorem gramTest_comm (x y : Vec d) (w : Triple d) :
    gramTest x y w = gramTest y x w := sum_congr rfl fun _ _ => mul_comm _ _

theorem gramTest_add (x y z : Vec d) (w : Triple d) :
    gramTest x (y+z) w = gramTest x y w + gramTest x z w := by
  simp only [gramTest, dot_add, mul_add, sum_add_distrib]

theorem gramTest_smul (x y : Vec d) (c : ℝ) (w : Triple d) :
    gramTest x (c • y) w = c * gramTest x y w := by
  simp only [gramTest, dot_smul, mul_left_comm (dot _ x) c, mul_sum]

theorem gramTest_nonneg (x : Vec d) (w : Triple d) : 0 ≤ gramTest x x w :=
  sum_nonneg fun _ _ => mul_self_nonneg _

theorem gramTest_pos {x : Vec d} {w : Triple d} {r : Fin 4} (hr : dot (w r) x ≠ 0) :
    0 < gramTest x x w :=
  sum_pos' (fun _ _ => mul_self_nonneg _) ⟨r, mem_univ _, mul_self_pos.mpr hr⟩

variable {Site : Type*}

def mean (S : ℕ → Finset Site) (w : Site → Triple d) (x y : Vec d) (n : ℕ) : ℝ :=
  (∑ p ∈ S n, gramTest x y (w p))/(n:ℝ)^2

variable {S : ℕ → Finset Site} {w : Site → Triple d} {g : Vec d → Vec d → ℝ}

def Limits (S : ℕ → Finset Site) (w : Site → Triple d) (g : Vec d → Vec d → ℝ) : Prop :=
  ∀ x y, Tendsto (mean S w x y) atTop (𝓝 (g x y))

namespace Limits

variable (H : Limits S w g)

include H

theorem comm (x y : Vec d) : g x y = g y x := by
  refine tendsto_nhds_unique (H x y) ?_
  exact (H y x).congr' (.of_forall fun n => by simp only [mean, gramTest_comm y x])

theorem add (x y z : Vec d) : g x (y+z) = g x y + g x z := by
  refine tendsto_nhds_unique (H x (y+z)) ?_
  exact ((H x y).add (H x z)).congr' (.of_forall fun n => by
    simp only [mean, gramTest_add, sum_add_distrib, add_div])

theorem smul (x y : Vec d) (c : ℝ) : g x (c • y) = c * g x y := by
  refine tendsto_nhds_unique (H x (c • y)) ?_
  exact ((H x y).const_mul c).congr' (.of_forall fun n => by
    simp only [mean, gramTest_smul, ← mul_sum, mul_div_assoc])

def form : LinearMap.BilinForm ℝ (Vec d) where
  toFun x :=
    { toFun := g x
      map_add' := H.add x
      map_smul' := fun c y => H.smul x y c }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change g (x+y) z = g x z + g y z
    rw [H.comm, H.add, H.comm z x, H.comm z y]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro z
    change g (c • x) z = c*g x z
    rw [H.comm, H.smul, H.comm]

theorem orthogonal (hp : ∀ x, x ≠ 0 → 0 < g x x) :
    ∃ T : Fin d → Vec d, ∀ i j, g (T i) (T j) = if i = j then 1 else 0 := by
  have hs : LinearMap.IsSymm H.form := ⟨H.comm⟩
  have hd : Module.finrank ℝ (Vec d) = d := by simp [Vec]
  obtain ⟨e, he⟩ := LinearMap.BilinForm.exists_orthogonal_basis hs
  let b := finCongr hd.symm
  let c (i : Fin d) := Real.sqrt (g (e (b i)) (e (b i)))
  refine ⟨fun i => (c i)⁻¹ • e (b i), fun i j => ?_⟩
  rw [H.smul, H.comm, H.smul]
  split
  · subst j
    have hu := hp _ (e.ne_zero (b i))
    have ht : c i ^ 2 = g (e (b i)) (e (b i)) := Real.sq_sqrt hu.le
    have hc : 0 < c i := Real.sqrt_pos.mpr hu
    rw [← ht]
    field_simp
  · have hh : g (e (b j)) (e (b i)) = 0 := he (b.injective.ne (Ne.symm ‹_›))
    rw [hh, mul_zero, mul_zero]

end Limits
def transform (T : Fin d → Vec d) (x : Vec d) : Vec d := fun j => dot x (T j)

def trace (w : Triple d) : ℝ := ∑ r, dot (w r) (w r)

theorem trace_nonneg (w : Triple d) : 0 ≤ trace w :=
  sum_nonneg fun _ _ => dot_self _

theorem trace_eq (w : Triple d) :
    trace w = ∑ j, ∑ r, w r j * w r j := by unfold trace dot; rw [sum_comm]

theorem transform_bound (T : Fin d → Vec d) (C : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : Triple d, (∀ r j, |w r j| ≤ C) → trace (transform T ∘ w) ≤ M := by
  let c (j : Fin d) := ∑ k, C*|T j k|
  refine ⟨∑ _r : Fin 4, ∑ j, c j*c j, sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => mul_self_nonneg _, fun w hw => ?_⟩
  refine sum_le_sum fun r _ => sum_le_sum fun j _ => ?_
  have hh : |dot (w r) (T j)| ≤ c j := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro k _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hw _ _) (abs_nonneg _)
  rw [← sq, ← sq]
  exact sq_le_sq' (abs_le.mp hh).1 (abs_le.mp hh).2

theorem transform_redraw (T : Fin d → Vec d) {w : Triple d} {m : Fin 4 → ℝ}
    (h : ∀ j, detTest m (fun r => w r j) = 0) :
    ∀ j, detTest m (fun r => transform T (w r) j) = 0 := by
  intro j
  have he : (fun r => transform T (w r) j) = ∑ k, T j k • (fun r => w r k) := by
    funext r
    simp only [transform, dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun k _ => mul_comm (w r k) (T j k)
  rw [he, map_sum]
  exact sum_eq_zero fun k _ => by rw [map_smul, h k, smul_zero]

def Isotropic (S : ℕ → Finset Site) (w : Site → Triple d) : Prop :=
  ∀ i j, Tendsto (fun n => (∑ p ∈ S n, ∑ r, w p r i * w p r j)/(n:ℝ)^2) atTop
    (𝓝 (if i = j then (1:ℝ) else 0))

theorem normalize (H : Limits S w g) (hp : ∀ x, x ≠ 0 → 0 < g x x) :
    ∃ T : Fin d → Vec d, Isotropic S (fun p => transform T ∘ w p) := by
  obtain ⟨T, hT⟩ := H.orthogonal hp
  refine ⟨T, fun i j => ?_⟩
  rw [← hT]
  exact H _ _

end FourLines.FiniteRank.Sweep.Dimension
end
end SourceDimensionGram

section SourceDimensionSquares

open Filter Topology Finset
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Sweep.Dimension
variable {d : ℕ} {Site : Type*}

theorem exchange {α β γ η : Type*} (s : Finset α) (t : Finset β)
    (u : Finset γ) (v : Finset η) (f : α → β → γ → η → ℝ) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ i ∈ u, ∑ j ∈ v, f a b i j =
      ∑ i ∈ u, ∑ j ∈ v, ∑ a ∈ s, ∑ b ∈ t, f a b i j := by
  rw [← sum_product' s t, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_product' s t (fun a b => f a b i j)

theorem dot_sq (x y : Vec d) :
    dot x y ^ 2 = ∑ i, ∑ j, (x i * x j) * (y i * y j) := by
  unfold dot
  rw [sq, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

def cov (w : Triple d) (i j : Fin d) : ℝ := ∑ r, w r i * w r j

def correlation (w z : Triple d) := ∑ r, ∑ s, dot (w r) (z s)^2

def squareSum (w : Site → Triple d) (V : Finset Site) :=
  ∑ p ∈ V, ∑ q ∈ V, correlation (w p) (w q)

theorem correlation_eq (w z : Triple d) :
    correlation w z = ∑ i, ∑ j, cov w i j * cov z i j := by
  unfold correlation
  simp_rw [dot_sq]
  rw [exchange]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [cov, sum_mul, mul_sum]
  exact sum_comm

theorem squareSum_eq (w : Site → Triple d) (V : Finset Site) :
    squareSum w V = ∑ i, ∑ j, (∑ p ∈ V, cov (w p) i j)^2 := by
  unfold squareSum
  simp_rw [correlation_eq]
  rw [exchange]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [sq, sum_mul, mul_sum]
  exact sum_comm

theorem squareSum_nonneg (w : Site → Triple d) (V : Finset Site) : 0 ≤ squareSum w V := by
  rw [squareSum_eq]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem squareSum_scaled (w : Site → Triple d) (V : Finset Site) (t : ℝ) :
    squareSum w V / t^2 = ∑ i, ∑ j, ((∑ p ∈ V, cov (w p) i j)/t)^2 := by
  simp only [squareSum_eq, div_pow]
  simp only [sum_div]

variable {S : ℕ → Finset Site} {w : Site → Triple d}

theorem Isotropic.trace_limit (H : Isotropic S w) :
    Tendsto (fun n => (∑ p ∈ S n, trace (w p))/(n:ℝ)^2) atTop (𝓝 (d:ℝ)) := by
  have hh := tendsto_finsetSum univ fun i _ => H i i
  simp only [if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hh
  refine hh.congr' (.of_forall fun n => ?_)
  simp_rw [trace_eq]
  rw [sum_comm (s := S n), sum_div]

theorem Isotropic.square_limit (H : Isotropic S w) :
    Tendsto (fun n => squareSum w (S n)/((n:ℝ)^2)^2) atTop (𝓝 (d:ℝ)) := by
  have hh := tendsto_finsetSum univ fun i _ =>
    tendsto_finsetSum univ fun j _ => (H i j).pow 2
  simp only [ite_pow, one_pow, zero_pow (by decide : 2 ≠ (0:ℕ)), sum_ite_eq, mem_univ,
    if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hh
  exact hh.congr' (.of_forall fun n => (squareSum_scaled w (S n) ((n:ℝ)^2)).symm)

theorem Isotropic.enlarged_limit (H : Isotropic S w) {K : ℕ} (hK : 0 < K) :
    Tendsto (fun n => squareSum w (S (K*n))/((n:ℝ)^2)^2) atTop (𝓝 ((K:ℝ)^4*d)) := by
  have ht : Tendsto (fun n : ℕ => K*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ hK) tendsto_id
  have hh := (H.square_limit.comp ht).const_mul ((K:ℝ)^4)
  refine hh.congr' (.of_forall fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [Nat.cast_mul]
  have hk : 0 < (K:ℝ) := by positivity
  field_simp
theorem Isotropic.subset_trace [DecidableEq Site] (H : Isotropic S w) {V : ℕ → Finset Site}
    (hv : ∀ n, V n ⊆ S n) (hl : Tendsto (fun n => ((S n \ V n).card : ℝ)/(n:ℝ)^2)
      atTop (𝓝 0)) {M : ℝ} (hm : ∀ p, trace (w p) ≤ M) :
    Tendsto (fun n => (∑ p ∈ V n, trace (w p))/(n:ℝ)^2) atTop (𝓝 (d:ℝ)) := by
  have hh : Tendsto (fun n => (∑ p ∈ S n \ V n, trace (w p))/(n:ℝ)^2) atTop (𝓝 0) := by
    have hu := hl.mul_const M
    rw [zero_mul] at hu
    apply squeeze_zero (fun n => div_nonneg
      (sum_nonneg fun _ _ => trace_nonneg _) (sq_nonneg _)) _ hu
    intro n
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    simpa only [sum_const, nsmul_eq_mul] using
      sum_le_sum (s := S n \ V n) (fun p _ => hm p)
  have he := H.trace_limit.sub hh
  rw [sub_zero] at he
  refine he.congr' (.of_forall fun n => ?_)
  rw [← sub_div, sum_sdiff_eq_sub (hv n), sub_sub_cancel]

end FourLines.FiniteRank.Sweep.Dimension
end
end SourceDimensionSquares

section SourceDimensionPairs

open Filter Topology Finset
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Sweep.Dimension
variable {Site Label : Type*} [DecidableEq Label] {d : ℕ}

theorem rectangles (V T : Finset Site) (a b : Site → Label) (f : Label → Label → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) {u : ℝ} (hu : 0 ≤ u)
    (ha : ∀ p ∈ V, u ≤ ((T.filter fun x => a x = a p).card : ℝ))
    (hb : ∀ p ∈ V, u ≤ ((T.filter fun x => b x = b p).card : ℝ))
    (hp : ∀ i j, (V.filter fun p => a p = i ∧ b p = j).card ≤ 2) :
    u^2 * (∑ p ∈ V, f (a p) (b p)) ≤ 2 * ∑ x ∈ T, ∑ y ∈ T, f (a x) (b y) := by
  let R (p : Site) (w : Site × Site) := a p = a w.1 ∧ b p = b w.2
  let F (w : Site × Site) := f (a w.1) (b w.2)
  have he (p : Site) (h : p ∈ V) :
      u^2 * f (a p) (b p) ≤ ∑ w ∈ T ×ˢ T, if R p w then F w else 0 := by
    rw [← sum_filter]
    have hr : ((T ×ˢ T).filter (R p)) =
        (T.filter fun x => a x = a p) ×ˢ (T.filter fun y => b y = b p) := by
      rw [← filter_product]
      ext w
      simp only [mem_filter, R, eq_comm]
    have hi : ∑ w ∈ (T ×ˢ T).filter (R p), F w =
        ∑ _w ∈ (T ×ˢ T).filter (R p), f (a p) (b p) := by
      refine sum_congr rfl fun w hw => ?_
      obtain ⟨hl, hm⟩ := (mem_filter.mp hw).2
      rw [hl, hm]
    rw [hi, sum_const, nsmul_eq_mul, hr, card_product, Nat.cast_mul, sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (ha _ h) (hb _ h) hu (by positivity)) (hf _ _)
  rw [mul_sum]
  apply (sum_le_sum he).trans
  rw [sum_comm, ← sum_product' T T, mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hcard : ((V.filter fun p => R p w).card : ℝ) ≤ 2 := by
    exact_mod_cast hp (a w.1) (b w.2)
  exact mul_le_mul_of_nonneg_right hcard (hf _ _)

theorem one_term (w z : Triple d) (r s : Fin 4) : dot (w r) (z s)^2 ≤ correlation w z := by
  apply le_trans (b := ∑ t, dot (w r) (z t)^2)
  · exact single_le_sum (f := fun t => dot (w r) (z t)^2) (fun _ _ => sq_nonneg _) (mem_univ s)
  · exact single_le_sum (f := fun i => ∑ t, dot (w i) (z t)^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ r)

def Signals (V T : Finset Site) (a : Site → Fin 4 → Label) (u : ℝ) : Prop :=
  ∀ p ∈ V, ∀ r, u ≤ ((T.filter fun x => a x r = a p r).card : ℝ)

def PairCap (V : Finset Site) (a : Site → Fin 4 → Label) : Prop :=
  ∀ r s, r ≠ s → ∀ i j, (V.filter fun p => a p r = i ∧ a p s = j).card ≤ 2

def field (a : Site → Fin 4 → Label) (v : Label → Vec d) (p : Site) : Triple d :=
  v ∘ a p

def cross (w : Triple d) :=
  dot (w 0) (w 1)^2 + dot (w 1) (w 2)^2 + dot (w 2) (w 0)^2 + dot (w 0) (w 3)^2 + dot (w 1) (w 3)^2

variable {V T : Finset Site} {a : Site → Fin 4 → Label} {u : ℝ}

theorem pair_square (v : Label → Vec d) (hu : 0 ≤ u)
    (h : Signals V T a u) (hp : PairCap V a) {r s : Fin 4} (hr : r ≠ s) :
    u^2 * (∑ p ∈ V, dot (field a v p r) (field a v p s)^2) ≤ 2 * squareSum (field a v) T := by
  have hh := rectangles V T (fun p => a p r) (fun p => a p s)
    (fun i j => dot (v i) (v j)^2) (fun _ _ => sq_nonneg _) hu
    (fun p h₁ => h p h₁ r) (fun p h₁ => h p h₁ s) (hp r s hr)
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => one_term (field a v x) (field a v y) r s

theorem cross_bound (v : Label → Vec d) (hu : 0 ≤ u)
    (h : Signals V T a u) (hp : PairCap V a) :
    u^2 * (∑ p ∈ V, cross (field a v p)) ≤ 10 * squareSum (field a v) T := by
  have h₁ := pair_square v hu h hp (by decide : (0 : Fin 4) ≠ 1)
  have h₂ := pair_square v hu h hp (by decide : (1 : Fin 4) ≠ 2)
  have h₃ := pair_square v hu h hp (by decide : (2 : Fin 4) ≠ 0)
  have h₄ := pair_square v hu h hp (by decide : (0 : Fin 4) ≠ 3)
  have h₅ := pair_square v hu h hp (by decide : (1 : Fin 4) ≠ 3)
  simp only [cross, sum_add_distrib, mul_add]
  linarith only [h₁, h₂, h₃, h₄, h₅]

end FourLines.FiniteRank.Sweep.Dimension
end
end SourceDimensionPairs
