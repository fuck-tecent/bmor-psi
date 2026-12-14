import Mathlib
import Conjectures.Erdos.P588.Part007

/-
Part of the port of ThVerg/open-math-agents pull request 275920 (commit 44de71b5eb1ea99501b996db5388d63f6fe7fbb2,
Apache License, Version 2.0), modified: comments removed and split into parts. See Conjectures.Erdos.P588.
-/


section SourceSweepEnergy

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

variable {ν η : ℕ → ℕ} {Q : ℕ → Live B D → Polynomial ℝ} {ε C : ℝ} {k : ℕ}
    {θ : Τ → Fin d → ℝ}

namespace Cut
variable (A : Cut P G)

theorem nonzero (s : Survey P G U (rootView ν)) (u : Survey P G (typical J) (moving η))
    (Z : B.Routing) (hv : P.Generic v) (hs : B.Spans D v) (hr : B.Redraws D v)
    (he : 0 < ε) (hq : ∀ᶠ n in U, A.Solves (rootView ν n) v ε n k (Q n))
    (hJ : aperture P.A 4 ≤ J) (hN : J+1 ≤ A.K) (hK : aperture P.A 1 ≤ K)
    (hc : 0 < C) (hθ : ∀ x j, |θ x j| ≤ C) (hfit : FlagFit A v ν Q θ J K) :
    ¬ A.Vanishes (rootView ν) v Q := by
  intro hz
  have hn := hJ.trans ((Nat.le_succ J).trans hN)
  have hi := s.includes K hN η
  have ht := A.energy_mean_zero s u Z hv hs hr hq hz hn hK hJ hi hc hθ
    (hfit.pair_close s hq hK)
  have hh := ht.sub ((flag_mass s u hv hn hK hN).compare hJ
    (A.energy_approx u hv hK hc hθ hq hfit))
  simp only [sub_sub_cancel,sub_zero] at hh
  have hl := nested_global.eventually (A.energy_lower s Z he hq)
  obtain ⟨n,h₁,h₂⟩ := nested_exists
    (hl.and (hh.eventually (gt_mem_nhds (half_pos he))))
  rw [← A.large_energy] at h₁
  exact (not_lt.mpr h₁) h₂

end Cut

end FourLines.FiniteRank.Sweep
end
end SourceSweepEnergy

section SourceFiniteAnchor

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace Rooted

variable {L a δ : ℝ} {S : Patches L a δ} {D : S.Data} {G : Schedule D.tests} {B : Rooted S}

structure Anchor (B : Rooted S) {D : S.Data} (G : Schedule D.tests) where
  rich : B.Rich G
  route : B.Routing
  p : B.Node
  selected : B.chosen D p
  transverse : ∀ i j : Fin 4, i ≠ j → ¬ Routing.aligned D p i j
  level : ℕ → ℕ
  level_ge : ∀ j, j ≤ level j
  E : ℕ → Index → Prop
  enough : ∀ j, ∃ c : ℝ, 0 < c ∧ Homogeneous (fun x => gate (E j x)) c
  pattern : ∀ j x, E j x → ∃ q : B.Node, q.val = x ∧ B.chosen D q ∧
    ¬ B.bad G (level j) x ∧ B.similar D q p (dyad j)

theorem Rich.anchor (h : B.Rich G) : Nonempty (Anchor B G) := by
  obtain ⟨p,hp,ht⟩ := Routing.transverse_exists h
  obtain ⟨R⟩ := h.good.routing
  have hh (j) := ((eventually_ge_atTop j).and (h.support hp (dyad_pos j))).exists
  choose level hl hu using hh
  choose E c hc hc' he using hu
  exact ⟨⟨h,R,p,hp,ht,level,hl,E,fun j => ⟨_,hc j,hc' j⟩,he⟩⟩

namespace Anchor

variable (A : Anchor B G)

def w (i : Fin 4) : Vec := (mesh L a)⁻¹ • B.velocity D (B.atRole A.p i)
def m (i : Fin 4) : ℝ := B.slope (B.atRole A.p i)

theorem w_ne (i : Fin 4) : A.w i ≠ 0 :=
  smul_ne_zero (inv_pos.mpr (mesh_pos S)).ne' (A.route.velocity_ne A.rich.good _)

theorem w_det {i j : Fin 4} (h : i ≠ j) : det (A.w i) (A.w j) ≠ 0 := by
  have hp := A.transverse i j h
  have hu := (mesh_pos S).ne'
  unfold Routing.aligned at hp
  have he (x y : Vec) : det ((mesh L a)⁻¹ • x) ((mesh L a)⁻¹ • y) =
      (mesh L a)⁻¹ * (mesh L a)⁻¹ * det x y := by
    simp [det]
    ring
  rw [w, w, he]
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero hu) (inv_ne_zero hu)) hp

theorem m_ne {i j : Fin 4} (h : i ≠ j) : A.m i ≠ A.m j := by
  have he : a ≤ |A.m i - A.m j| := B.cross (i := (A.p,i)) (j := (A.p,j)) h
  intro hi
  rw [hi, sub_self, abs_zero] at he
  exact (S.patch 0).pos.not_ge he

structure Prepared (q : ℕ → Index) (T : ℕ → ℕ) : Prop where
  grows : Tendsto T U atTop
  wide : ∀ j b C : ℕ, ∀ᶠ n in U, Wide (A.E j) (q n) (T n / (b+1)) C

def Tested (q : Index) (T n : ℕ) : Prop :=
  n ≤ T ∧ ∀ j ≤ n, ∀ b ≤ n, ∀ C ≤ n, Wide (A.E j) q (T/(b+1)) C

theorem transfer {ι : Type*} {F : Filter ι} (q : ι → Index) (T : ι → ℕ)
    (ht : Tendsto T F atTop)
    (hw : ∀ j b C : ℕ, ∀ᶠ i in F, Wide (A.E j) (q i) (T i/(b+1)) C)
    (P : Index → ℕ → Prop)
    (hp : ∀ q T, A.Prepared q T → ∀ᶠ n in U, P (q n) (T n)) :
    ∀ᶠ i in F, P (q i) (T i) := by
  have hh (n : ℕ) : ∀ᶠ i in F, A.Tested (q i) (T i) n :=
    (ht.eventually (eventually_ge_atTop n)).and
      ((eventually_all_finite (Set.finite_Iic n)).mpr fun j _ =>
       (eventually_all_finite (Set.finite_Iic n)).mpr fun b _ =>
       (eventually_all_finite (Set.finite_Iic n)).mpr fun C _ => hw j b C)
  by_contra he
  have hf : ∃ᶠ i in F, ¬ P (q i) (T i) := not_eventually.mp he
  choose u hu hu' using fun n => (hf.and_eventually (hh n)).exists
  have hpre : A.Prepared (q ∘ u) (T ∘ u) := by
    refine ⟨tendsto_atTop.mpr ?_, ?_⟩
    · intro k
      filter_upwards [(eventually_ge_atTop k).filter_mono U_le] with n hn
      exact hn.trans (hu' n).1
    · intro j b C
      filter_upwards [(eventually_ge_atTop (j+b+C)).filter_mono U_le] with n hn
      exact (hu' n).2 j (by omega) b (by omega) C (by omega)
  obtain ⟨n, hn⟩ := (hp _ _ hpre).exists
  exact hu n hn

theorem global (P : Index → ℕ → Prop)
    (hp : ∀ q T, A.Prepared q T → ∀ᶠ n in U, P (q n) (T n)) :
    ∀ᶠ T in atTop, P (0,0) T := by
  apply A.transfer (fun _ => (0,0)) id tendsto_id _ P hp
  intro j b C
  obtain ⟨_,hc,hm⟩ := A.enough j
  exact (Nat.tendsto_div_const_atTop (Nat.succ_ne_zero b)).eventually
    (RectMean.wide hm.1 hc C)

theorem localCenters (P : Index → ℕ → Prop)
    (hp : ∀ q T, A.Prepared q T → ∀ᶠ n in U, P (q n) (T n)) (K : ℕ) :
    ∀ᶠ t in typical K, P t.2.2 t.1 := by
  apply A.transfer (fun t : Τ => t.2.2) (fun t => t.1) (typical_local K) _ P hp
  intro j b C
  obtain ⟨_,hc,hm⟩ := A.enough j
  have hw := eventually_typical.mp (Homogeneous.wide hm hc C K)
  apply eventually_typical.mpr
  intro ε hε
  exact (Nat.tendsto_div_const_atTop (Nat.succ_ne_zero b)).eventually (hw ε hε)

variable {A} {q : ℕ → Index} {T : ℕ → ℕ} {r : ℕ → ℝ}

theorem Prepared.large (h : A.Prepared q T) (hr : ∀ᶠ n in U, (T n : ℝ) ≤ r n) :
    Tendsto r U atTop :=
  tendsto_atTop_mono' U hr (tendsto_natCast_atTop_atTop.comp h.grows)

theorem Prepared.larger (h : A.Prepared q T) {T' : ℕ → ℕ}
    (ht : ∀ᶠ n in U, T n ≤ T' n) : A.Prepared q T' := by
  refine ⟨tendsto_atTop_mono' U ht h.grows, ?_⟩
  intro j b C
  filter_upwards [h.wide j b C, ht] with n hn hn'
  exact fun k hk => hn k ((Nat.div_le_div_right hn').trans hk)

end Anchor

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteAnchor

section SourceFiniteSample

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace Rooted

variable {L a δ : ℝ} {S : Patches L a δ} {D : S.Data} {G : Schedule D.tests} {B : Rooted S}

namespace Anchor

variable (A : Anchor B G)

def target (q : Index) (t : ℝ) (y : Vec) : Index := q + lowerCell (t • y)

theorem target_mem (q : Index) {t : ℝ} (ht : 0 < t) (y : Vec) (b : ℕ) :
    target q t y ∈ box q (⌈((b : ℝ)+1)*l1 y + 2⌉₊ * ⌈t/(b+1)⌉₊) := by
  let k := ⌈t/(b+1)⌉₊
  let C := ((b : ℝ)+1)*l1 y + 2
  have hb : (0 : ℝ) < (b:ℝ)+1 := by positivity
  have hk : t ≤ k * ((b:ℝ)+1) := (div_le_iff₀ hb).mp (Nat.le_ceil _)
  have hk' : (1 : ℝ) ≤ k := by
    have hpos : (0 : ℝ) < k := (div_pos ht hb).trans_le (Nat.le_ceil _)
    have hp : 0 < k := by exact_mod_cast hpos
    exact_mod_cast hp
  apply box_of_index
  rw [target, add_sub_cancel_left, Nat.cast_mul]
  have hh := l1_add (indexReal (lowerCell (t • y)) - t • y) (t • y)
  rw [sub_add_cancel, l1_scale, abs_of_pos ht] at hh
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg k))
  unfold C
  linarith only [hh, lowerCell_gap (t • y), hk', mul_le_mul_of_nonneg_right hk (l1_nonneg y)]

theorem target_close {q : Index} {t : ℝ} (ht : 0 < t) (y : Vec) (b : ℕ)
    {p : B.Node} (hp : p.val ∈ box (target q t y) (2*⌈t/(b+1)⌉₊)) :
    l1 (B.scaled q t p - y) ≤ 4/((b:ℝ)+1) + 8/t := by
  let k := ⌈t/(b+1)⌉₊
  have he : B.scaled q t p - y = t⁻¹ • (B.cellPoint p - indexReal q - t • y) := by
    rw [smul_sub, inv_smul_smul₀ ht.ne', scaled]
  have h₁ := index_bound hp
  rw [target, indexReal_add, Nat.cast_mul, Nat.cast_ofNat] at h₁
  have h₂ : l1 (B.cellPoint p - indexReal q - t • y) ≤ 4*k+4 := by
    rw [sub_sub]
    apply (l1_triangle _ (indexReal p) _).trans
    apply (add_le_add (B.cell_error p)
      (l1_triangle _ (indexReal q + indexReal (lowerCell (t • y))) _)).trans
    rw [add_sub_add_left_eq_sub]
    apply (add_le_add le_rfl (add_le_add h₁ (lowerCell_gap _))).trans
    unfold k
    linarith
  rw [he, l1_scale, abs_of_pos (inv_pos.mpr ht), inv_mul_le_iff₀ ht]
  apply h₂.trans
  have hk : (k : ℝ) < t / ((b : ℝ)+1) + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [mul_add, mul_div_cancel₀ _ ht.ne']
  simp only [div_eq_mul_inv] at hk ⊢
  linarith only [hk]

variable {A} {q : ℕ → Index} {T : ℕ → ℕ} {r : ℕ → ℝ}

theorem Prepared.draw (h : A.Prepared q T) (hr : ∀ᶠ n in U, (T n : ℝ) ≤ r n)
    (j : ℕ) (y : Vec) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in U, ∃ p : B.Node, A.E j p ∧ l1 (B.scaled (q n) (r n) p - y) ≤ ε := by
  obtain ⟨b,hb⟩ := exists_nat_one_div_lt (show 0 < ε/8 by positivity)
  have hlarge := h.large hr
  let C := ⌈((b : ℝ)+1)*l1 y+2⌉₊
  filter_upwards [h.wide j b C, hr, hlarge.eventually (eventually_gt_atTop 0),
    (tendsto_order.mp (hlarge.const_div_atTop 8)).2 _ (half_pos hε)] with n hn hn' hrn hsmall
  let k := ⌈r n/(b+1)⌉₊
  have hk : T n / (b+1) ≤ k := by
    have hh : (T n : ℝ) ≤ k * ((b:ℝ)+1) :=
      hn'.trans ((div_le_iff₀ (by positivity)).mp (Nat.le_ceil _))
    apply (Nat.div_le_iff_le_mul (Nat.succ_pos b)).mpr
    have h' : T n ≤ k*(b+1) := by exact_mod_cast hh
    rw [Nat.succ_eq_add_one]
    omega
  obtain ⟨x,hx,hE⟩ := hn k hk _ (target_mem (q n) hrn y b)
  obtain ⟨p,hp,_⟩ := A.pattern j x hE
  rw [← hp] at hx hE
  refine ⟨p,hE,(target_close hrn y b hx).trans ?_⟩
  rw [show 4 / ((b : ℝ)+1) = 4*(1/((b : ℝ)+1)) by ring]
  linarith only [hb,hsmall]

structure Drawn (A : Anchor B G) (q : ℕ → Index) (r : ℕ → ℝ) (y : Vec) where
  node : ℕ → B.Node
  depth : ℕ → ℕ
  growing : Tendsto depth U atTop
  positive : ∀ᶠ n in U, 0 < r n
  hit : ∀ᶠ n in U, A.E (depth n) (node n)
  ready : ∀ᶠ n in U,
    ((depth n : ℝ)+1) * ((G.start (A.level (depth n)) : ℝ)+1) ≤ r n
  atTarget : Tendsto (fun n => B.scaled (q n) (r n) (node n)) U (𝓝 y)

theorem Prepared.sample (h : A.Prepared q T) (hr : ∀ᶠ n in U, (T n : ℝ) ≤ r n) (y : Vec) :
    Nonempty (Drawn A q r y) := by
  let e := fun j n (p : B.Node) => A.E j p ∧ l1 (B.scaled (q n) (r n) p - y) ≤ dyad j
  let test := fun (j n : ℕ) => ((j : ℝ)+1) * ((G.start (A.level j) : ℝ)+1) ≤ r n ∧ ∃ p, e j n p
  have hh (j) : ∀ᶠ n in U, test j n :=
    ((h.large hr).eventually (eventually_ge_atTop _)).and (h.draw hr j y (dyad_pos j))
  obtain ⟨ν,hν,hv⟩ := slow test hh
  let p := fun n => Classical.epsilon (e (ν n) n)
  have he : ∀ᶠ n in U, e (ν n) n (p n) :=
    hv.mono fun n hn => Classical.epsilon_spec (hn (ν n) le_rfl).2
  refine ⟨⟨p,ν,hν,(h.large hr).eventually (eventually_gt_atTop 0),
    he.mono (fun _ hn => hn.1), hv.mono (fun n hn => (hn (ν n) le_rfl).1),?_⟩⟩
  apply tendsto_of_l1
  intro ε hε
  filter_upwards [he, (tendsto_order.mp (dyad_zero.comp hν)).2 _ hε] with n hn hn'
  exact hn.2.trans hn'.le

variable {y : Vec}

theorem close_real {x y e : ℕ → ℝ} {a : ℝ} (hy : Tendsto y U (𝓝 a))
    (he : Tendsto e U (𝓝 0)) (h : ∀ᶠ n in U, |x n - y n| ≤ e n) :
    Tendsto x U (𝓝 a) := by
  have ht := hy.sub he
  have ht' := hy.add he
  rw [sub_zero] at ht
  rw [add_zero] at ht'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht ht'
  · filter_upwards [h] with n hn
    linarith only [(abs_le.mp hn).1]
  · filter_upwards [h] with n hn
    linarith only [(abs_le.mp hn).2]

namespace Drawn

variable (Z : Drawn A q r y)

theorem fresh : ∀ᶠ n in U, ¬ B.bad G (A.level (Z.depth n)) (Z.node n) ∧
    B.similar D (Z.node n) A.p (dyad (Z.depth n)) := by
  filter_upwards [Z.hit] with n hn
  obtain ⟨p,hp,_,hb,he⟩ := A.pattern _ _ hn
  exact ⟨hb, (Subtype.ext hp : p = Z.node n) ▸ he⟩

theorem attr (i : Fin 4) (c : Fin 3) :
    Tendsto (fun n => B.attr D (Z.node n) i c) U (𝓝 (B.attr D A.p i c)) :=
  close_real tendsto_const_nhds (dyad_zero.comp Z.growing)
    (Z.fresh.mono fun _ hn => (hn.2 _ _).le)

theorem slope (i : Fin 4) : Tendsto (fun n => B.slope (B.atRole (Z.node n) i)) U (𝓝 (A.m i)) :=
  Z.attr i 0

theorem speedX (i : Fin 4) :
    Tendsto (fun n => B.wx D (B.atRole (Z.node n) i)) U (𝓝 (B.wx D (B.atRole A.p i))) :=
  Z.attr i 1

theorem speedY (i : Fin 4) :
    Tendsto (fun n => B.wy D (B.atRole (Z.node n) i)) U (𝓝 (B.wy D (B.atRole A.p i))) :=
  Z.attr i 2

theorem small :
    Tendsto (fun n => dyad (A.level (Z.depth n))) U (𝓝 0) :=
  dyad_zero.comp (tendsto_atTop_mono' U (.of_forall fun _ => A.level_ge _) Z.growing)

theorem threshold :
    Tendsto (fun n => (G.start (A.level (Z.depth n)) : ℝ) / r n) U (𝓝 0) := by
  have hh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp Z.growing
  refine squeeze_zero' ?_ ?_ hh
  · filter_upwards [Z.positive] with n hn
    positivity
  · filter_upwards [Z.positive, Z.ready] with n hn hrn
    rw [Function.comp_apply, div_le_div_iff₀ hn (by positivity)]
    linarith only [hrn, Nat.cast_nonneg (α := ℝ) (Z.depth n)]

include Z in
theorem large : Tendsto r U atTop := by
  apply tendsto_atTop_mono' U _ (tendsto_natCast_atTop_atTop.comp Z.growing)
  filter_upwards [Z.ready] with n hn
  change (Z.depth n : ℝ) ≤ r n
  exact le_trans (le_trans (le_add_of_nonneg_right zero_le_one)
    (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_left (Nat.cast_nonneg _)))) hn

omit Z in
theorem floor_limit (s : ℝ) (hr : Tendsto r U atTop) :
    Tendsto (fun n => (⌊s*r n⌋ : ℝ)/r n) U (𝓝 s) := by
  apply close_real tendsto_const_nhds (hr.const_div_atTop 1)
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with n hn
  have he : ((⌊s*r n⌋ : ℝ)/r n - s) = ((⌊s*r n⌋ : ℝ) - s*r n)/r n := by field_simp
  rw [he, abs_div, abs_of_pos hn]
  exact div_le_div_of_nonneg_right
    (abs_le.mpr ⟨by linarith only [Int.lt_floor_add_one (s*r n)],
      by linarith only [Int.floor_le (s*r n)]⟩) hn.le

theorem exceeds {s : ℝ} (hs : s ≠ 0) :
    ∀ᶠ n in U, G.start (A.level (Z.depth n)) < (⌊s*r n⌋).natAbs := by
  have hh := (floor_limit s Z.large).abs
  have hlt : ∀ᶠ n in U,
      (G.start (A.level (Z.depth n)) : ℝ)/r n < |(⌊s*r n⌋ : ℝ)/r n| :=
    Z.threshold.eventually_lt hh (abs_pos.mpr hs)
  filter_upwards [hlt, Z.positive] with n hn hrn
  rw [abs_div, abs_of_pos hrn, div_lt_div_iff_of_pos_right hrn] at hn
  rw [← Int.cast_abs] at hn
  have hh : (G.start (A.level (Z.depth n)) : ℤ) < |⌊s*r n⌋| := by exact_mod_cast hn
  rw [← Int.natCast_natAbs] at hh
  exact_mod_cast hh

theorem near_slope (i : Fin 4) {s : ℝ} (hs : s ≠ 0) :
    ∀ᶠ n in U,
      let v := A.route.slopeAt (Z.node n,i) ⌊s*r n⌋
      let l := B.atRole (Z.node n) i
      |v.1 - B.wx D l| ≤ dyad (A.level (Z.depth n)) ∧
      |v.2 - B.wy D l| ≤ dyad (A.level (Z.depth n)) := by
  filter_upwards [Z.exceeds hs, Z.fresh] with n hn hf
  have he := B.accurate G A.rich.good A.route (i := (Z.node n,i)) hf.1 hn.le
  rcases le_total (0 : ℤ) ⌊s*r n⌋ with h | h
  · have hh := Int.natAbs_of_nonneg h
    exact hh ▸ And.intro he.xp he.yp
  · have hh : -((⌊s*r n⌋.natAbs : ℤ)) = ⌊s*r n⌋ := by omega
    exact hh ▸ And.intro he.xm he.ym

theorem step_limit (i : Fin 4) {s : ℝ} (hs : s ≠ 0) :
    Tendsto (fun n => A.route.slopeAt (Z.node n,i) ⌊s*r n⌋) U
      (𝓝 (B.velocity D (B.atRole A.p i))) := by
  have hx := close_real (Z.speedX i) Z.small
    ((Z.near_slope i hs).mono fun _ hn => hn.1)
  have hy := close_real (Z.speedY i) Z.small
    ((Z.near_slope i hs).mono fun _ hn => hn.2)
  exact hx.prodMk_nhds hy

def neighbor (i : Fin 4) (s : ℝ) (n : ℕ) : B.Node :=
  A.route.point (Z.node n, i) ⌊s*r n⌋

theorem neighbor_label (i : Fin 4) (s : ℝ) (n : ℕ) :
    B.atRole (Z.neighbor i s n) i = B.atRole (Z.node n) i :=
  A.route.point_label (Z.node n,i) _

theorem trajectory (i : Fin 4) (s : ℝ) :
    Tendsto (fun n => B.scaled (q n) (r n) (Z.neighbor i s n)) U
      (𝓝 (y+s • A.w i)) := by
  by_cases hs : s = 0
  · simpa [hs, neighbor, Routing.point_zero] using Z.atTarget
  apply (Z.atTarget.add ((floor_limit s Z.large).smul
    ((tendsto_const_nhds (x := (mesh L a)⁻¹)).smul (Z.step_limit i hs)))).congr'
  filter_upwards [Z.exceeds hs, Z.positive] with n hn hrn
  have hm := mesh_pos S
  have hk : (⌊s*r n⌋ : ℝ) ≠ 0 := by
    have hh : ⌊s*r n⌋ ≠ 0 := by omega
    exact_mod_cast hh
  ext <;> simp only [scaled, cellPoint, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_add, Prod.snd_add, smul_eq_mul, neighbor, Routing.slopeAt, Routing.atStep]
    <;> generalize (⌊s*r n⌋ : ℝ) = k at hk ⊢ <;> field_simp <;> ring

end Drawn

end Anchor

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteSample

section SourceFiniteRadius

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

theorem dot_self_nonneg (x : Vec) : 0 ≤ dot x x :=
  (add_nonneg) (mul_self_nonneg _) (mul_self_nonneg _)

theorem dot_self_pos {x : Vec} (h : x ≠ 0) : 0 < dot x x := by
  by_contra! h'
  apply h
  unfold dot at h'
  ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> nlinarith [sq_nonneg x.1, sq_nonneg x.2]

theorem dot_left_scale (s : ℝ) (x y : Vec) : dot (s • x) y = s * dot x y := by
  simp [dot]
  ring

theorem dot_right_scale (s : ℝ) (x y : Vec) : dot x (s • y) = s * dot x y := by
  simp [dot]
  ring

def rad (x : Vec) : ℝ := Real.sqrt (dot x x)

theorem rad_nonneg (x : Vec) : 0 ≤ rad x := Real.sqrt_nonneg _

theorem rad_sq (x : Vec) : rad x ^ 2 = dot x x :=
  Real.sq_sqrt (dot_self_nonneg x)

theorem rad_scale (s : ℝ) (x : Vec) : rad (s • x) = |s| * rad x := by
  rw [rad, dot_left_scale, dot_right_scale, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rfl

theorem l1_le_rad (x : Vec) : l1 x ≤ 2*rad x := by
  have he : |x.1|^2 + |x.2|^2 = rad x^2 := by rw [rad_sq, sq_abs, sq_abs]; unfold dot; ring
  unfold l1
  exact add_le_add (by nlinarith only [he, sq_nonneg |x.2|, rad_nonneg x] : |x.1| ≤ rad x)
    (by nlinarith only [he, sq_nonneg |x.1|, rad_nonneg x] : |x.2| ≤ rad x)
    |>.trans (by linarith)

theorem rad_le_l1 (x : Vec) : rad x ≤ l1 x := by
  nlinarith only [rad_sq x, (le_abs_self _).trans (dot_bound x x), l1_nonneg x]

theorem rad_zero : rad 0 = 0 := by simp [rad, dot]

theorem tendsto_rad {ι : Type*} {F : Filter ι} {x : ι → Vec} {a : Vec}
    (hx : Tendsto x F (𝓝 a)) : Tendsto (fun n => rad (x n)) F (𝓝 (rad a)) :=
  (tendsto_dot hx hx).sqrt

theorem least_cost {α : Type*} (f : α → ℝ)
    (h : ∀ t, {x | f x ≤ t}.Finite) (E : α → Prop) (he : ∃ x, E x) :
    ∃ x, E x ∧ ∀ y, E y → f x ≤ f y := by
  obtain ⟨x,hx⟩ := he
  let W := (h (f x)).toFinset.filter E
  have mem (y : α) : y ∈ W ↔ f y ≤ f x ∧ E y := by simp [W]
  obtain ⟨z,hz,hh⟩ := W.exists_min_image f ⟨x,(mem _).mpr ⟨le_rfl,hx⟩⟩
  have hk := (mem z).mp hz
  refine ⟨z,hk.2, fun y hy => ?_⟩
  rcases le_total (f y) (f x) with hf | hf
  · exact hh y ((mem y).mpr ⟨hf,hy⟩)
  · exact hk.1.trans hf

namespace Rooted

variable {L a δ : ℝ} {S : Patches L a δ} (B : Rooted S)

def radius (q : Index) (p : B.Node) : ℝ := rad (B.cellPoint p - indexReal q)

theorem scaled_rad (q : Index) {t : ℝ} (ht : 0 < t) (p : B.Node) :
    rad (B.scaled q t p) = B.radius q p / t := by
  rw [scaled, rad_scale, abs_of_pos (inv_pos.mpr ht), inv_mul_eq_div]
  rfl

theorem radius_box {q : Index} {t : ℝ} {p : B.Node} (h : B.radius q p ≤ t) :
    p.val ∈ box q ⌈2*t+2⌉₊ := by
  apply box_of_index
  rw [indexReal_sub]
  apply le_trans (l1_triangle _ (B.cellPoint p) _) (le_trans _ (Nat.le_ceil _))
  rw [← neg_sub (B.cellPoint p) _, l1_neg]
  have hr := l1_le_rad (B.cellPoint p - indexReal q)
  unfold radius at h
  linarith only [B.cell_error p, hr, h]

theorem finite_radius (q : Index) (t : ℝ) : {p | B.radius q p ≤ t}.Finite := by
  exact Set.Finite.of_injOn
    (fun p hp => B.radius_box (q := q) (t := t) (p := p) hp)
    Subtype.val_injective.injOn (Finset.finite_toSet (box q ⌈2*t+2⌉₊))

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteRadius

section SourceFiniteInward

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace Rooted

variable {L a δ : ℝ} {S : Patches L a δ} {D : S.Data} {G : Schedule D.tests} {B : Rooted S}

namespace Anchor

variable (A : Anchor B G)

theorem inward {y w : Vec} (hy : rad y ≤ 1) (hw : dot y w ≠ 0) :
    ∃ t : ℝ, rad (y+t • w) < 1 := by
  have hn : w ≠ 0 := by rintro rfl; simp [dot] at hw
  have hp := dot_self_pos hn
  have he (t : ℝ) : dot (y+t • w) (y+t • w) =
      dot y y + 2*t*dot y w + t^2*dot w w := by simp [dot]; ring
  let t := -(dot y w) / dot w w
  have hd : dot (y+t • w) (y+t • w) = dot y y - dot y w ^ 2 / dot w w := by
    rw [he]
    unfold t
    field_simp
    ring
  refine ⟨t,?_⟩
  have hh := sub_lt_self (dot y y) (div_pos (sq_pos_of_ne_zero hw) hp)
  nlinarith only [rad_nonneg y, hy, hh, hd, rad_sq y, rad_sq (y+t • w)]

theorem two_orthogonal {y v w : Vec} (hd : det v w ≠ 0)
    (h : dot y v = 0) (k : dot y w = 0) : y = 0 := by
  have hh : y.1 * det v w = 0 := by
    unfold det
    unfold dot at h k
    linear_combination w.2 * h - v.2 * k
  have hk : y.2 * det v w = 0 := by
    unfold det
    unfold dot at h k
    linear_combination v.1 * k - w.1 * h
  exact Prod.ext ((mul_eq_zero.mp hh).resolve_right hd) ((mul_eq_zero.mp hk).resolve_right hd)

theorem two_inward {y : Vec} (hy : rad y ≤ 1) :
    ∃ i j : Fin 4, i ≠ j ∧ ∃ t u : ℝ, rad (y+t • A.w i) < 1 ∧ rad (y+u • A.w j) < 1 := by
  by_cases h : y = 0
  · exact ⟨0,1,by decide,0,0,by simp [h, rad_zero]⟩
  have hob {i j : Fin 4} (e : i ≠ j) (hi : dot y (A.w i) = 0) : dot y (A.w j) ≠ 0 :=
    fun hj => h (two_orthogonal (A.w_det e) hi hj)
  suffices ∃ i j : Fin 4, i ≠ j ∧ dot y (A.w i) ≠ 0 ∧ dot y (A.w j) ≠ 0 by
    obtain ⟨i,j,hij,hi,hj⟩ := this
    obtain ⟨t,ht⟩ := inward hy hi
    obtain ⟨u,hu⟩ := inward hy hj
    exact ⟨i,j,hij,t,u,ht,hu⟩
  by_cases h0 : dot y (A.w 0) = 0
  · exact ⟨1,2,by decide,hob (by decide) h0,hob (by decide) h0⟩
  by_cases h1 : dot y (A.w 1) = 0
  · exact ⟨0,2,by decide,h0,hob (by decide) h1⟩
  exact ⟨0,1,by decide,h0,h1⟩

theorem displaced {y e : Vec} (hy : rad y ≤ 1) (he : e ≠ 0) :
    ∃ z : Vec, 0 < dot (z-y) e ∧ ∃ i j : Fin 4, i ≠ j ∧
      ∃ t u : ℝ, rad (z+t • A.w i) < 1 ∧ rad (z+u • A.w j) < 1 := by
  obtain ⟨i,j,hij,t,u,ht,hu⟩ := A.two_inward hy
  have hid : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hpos : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  have hlim : Tendsto (fun s : ℝ => y + s • e) (𝓝[>] 0) (𝓝 y) := by
    simpa using (tendsto_const_nhds (x := y)).add (hid.smul (tendsto_const_nhds (x := e)))
  obtain ⟨s,hp,hs,hk⟩ := (hpos.and
    (((tendsto_rad (hlim.add_const (t • A.w i))).eventually (gt_mem_nhds ht)).and
     ((tendsto_rad (hlim.add_const (u • A.w j))).eventually (gt_mem_nhds hu)))).exists
  refine ⟨_,?_,i,j,hij,t,u,hs,hk⟩
  rw [add_sub_cancel_left, dot_left_scale]
  exact mul_pos hp (dot_self_pos he)

theorem standard : A.Prepared (fun _ => (0,0)) id := by
  refine ⟨U_le, ?_⟩
  intro j b C
  obtain ⟨_,hc,hm⟩ := A.enough j
  exact ((Nat.tendsto_div_const_atTop (Nat.succ_ne_zero b)).eventually
    (RectMean.wide hm.1 hc C)).filter_mono U_le

variable {A} {q : ℕ → Index} {T : ℕ → ℕ} {r : ℕ → ℝ}

theorem scaled_interior {x : ℕ → B.Node} {u : Vec} (hr : ∀ᶠ n in U, 0 < r n)
    (hx : Tendsto (fun n => B.scaled (q n) (r n) (x n)) U (𝓝 u)) (hu : rad u < 1) :
    ∀ᶠ n in U, B.radius (q n) (x n) < r n := by
  filter_upwards [hr, (tendsto_rad hx).eventually (gt_mem_nhds hu)] with n hn hk
  change rad (B.scaled (q n) (r n) (x n)) < 1 at hk
  rwa [B.scaled_rad _ hn, div_lt_one hn] at hk

theorem Prepared.inward_witness (h : A.Prepared q T) (hr : ∀ᶠ n in U, (T n : ℝ) ≤ r n)
    {y e : Vec} (hy : rad y ≤ 1) (he : e ≠ 0) :
    ∃ z : Vec, 0 < dot (z-y) e ∧ ∃ x u v : ℕ → B.Node,
      Tendsto (fun n => B.scaled (q n) (r n) (x n)) U (𝓝 z) ∧
      ∀ᶠ n in U, B.radius (q n) (u n) < r n ∧ B.radius (q n) (v n) < r n ∧
        ∃ i j : Fin 4, i ≠ j ∧ B.atRole (u n) i = B.atRole (x n) i ∧
          B.atRole (v n) j = B.atRole (x n) j := by
  obtain ⟨z,hz,i,j,hij,t,s,ht,hs⟩ := A.displaced hy he
  obtain ⟨Z⟩ := h.sample hr z
  refine ⟨z,hz,Z.node,Z.neighbor i t,Z.neighbor j s,Z.atTarget, ?_⟩
  filter_upwards [scaled_interior Z.positive (Z.trajectory i t) ht,
    scaled_interior Z.positive (Z.trajectory j s) hs] with n hu hv
  exact ⟨hu,hv,i,j,hij,Z.neighbor_label _ _ _,Z.neighbor_label _ _ _⟩

theorem inside_limit {p : ℕ → Vec} {f : ℕ → ℝ}
    (hf : Tendsto f U (𝓝 1)) (h : ∀ᶠ n in U, rad (p n) ≤ f n) :
    ∃ y, Tendsto p U (𝓝 y) ∧ rad y ≤ 1 := by
  have hh : ∀ᶠ n in U, l1 (p n) ≤ 4 := by
    filter_upwards [h, hf.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with n hn hk
    change f n < 2 at hk
    linarith only [hn, hk, l1_le_rad (p n)]
  have he := vec_limit hh
  exact ⟨_,he,le_of_tendsto_of_tendsto (tendsto_rad he) hf h⟩

end Anchor

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteInward

section SourceFiniteRaw

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace Rooted

variable {L a δ : ℝ} {S : Patches L a δ} (B : Rooted S)

def rawSize (p : B.Node) (n : ℕ) : ℝ := l1 (B.raw p n - B.raw B.center n)
def rawView (s : ℕ → ℝ) (p : B.Node) (n : ℕ) : Vec :=
  magnify (B.raw B.center n) (s n) (B.raw p n)

theorem raw_size (p : B.Node) : Tendsto (B.rawSize p) U (𝓝 0) := B.raw_close _ _

theorem raw_nonneg (p : B.Node) (n : ℕ) : 0 ≤ B.rawSize p n := l1_nonneg _

theorem raw_pos {p : B.Node} (h : p ≠ B.center) : ∀ᶠ n in U, 0 < B.rawSize p n := by
  filter_upwards [B.distinct h] with n hn
  apply l1_pos
  intro he
  exact hn ((S.patch n).inj (B.z_mem _ n) (B.z_mem _ n) (sub_eq_zero.mp he))

theorem raw_center (n) : B.rawSize B.center n = 0 := by
  simp [rawSize, l1_zero]

theorem raw_scaled (s : ℕ → ℝ) (p : B.Node) (n : ℕ) :
    B.rawView s p n = (s n)⁻¹ • (B.raw p n - B.raw B.center n) := by
  ext <;> simp [rawView, magnify, inv_mul_eq_div]

theorem raw_norm {s : ℕ → ℝ} (p : B.Node) {n : ℕ} (h : 0 < s n) :
    l1 (B.rawView s p n) = B.rawSize p n / s n := by
  rw [raw_scaled, l1_scale, abs_of_pos (inv_pos.mpr h), inv_mul_eq_div]
  rfl

theorem raw_monotone {s : ℕ → ℝ} (hs : ∀ᶠ n in U, 0 < s n)
    {p q : B.Node} {u v : Vec}
    (hu : Tendsto (B.rawView s p) U (𝓝 u)) (hv : Tendsto (B.rawView s q) U (𝓝 v)) :
    0 ≤ dot (B.cellPoint q - B.cellPoint p) (v-u) := by
  rw [cellPoint, cellPoint, ← smul_sub, dot_left_scale]
  apply mul_nonneg (inv_pos.mpr (mesh_pos S)).le
  apply ge_of_tendsto (tendsto_dot (B.displacement p q) (hv.sub hu))
  filter_upwards [hs] with n hn
  rw [raw_scaled,raw_scaled,← smul_sub,sub_sub_sub_cancel_right,dot_right_scale]
  apply mul_nonneg (inv_pos.mpr hn).le
  exact le_trans (mul_nonneg (S.patch n).n_nonneg
    (add_nonneg (sq_nonneg _) (sq_nonneg _))) ((S.patch n).strong _ _
    ((S.patch n).horiz _ (B.z_mem p n)) ((S.patch n).horiz _ (B.z_mem q n)))

def at_scale {α : Type*} (p : α → B.Node) (hp : Function.Injective p)
    (s : ℕ → ℝ) (hs : ∀ n, 0 < s n) (ht : Tendsto s U (𝓝 0)) (X : α → Vec)
    (hX : ∀ i, Tendsto (B.rawView s (p i)) U (𝓝 (X i))) :
    Blowup S (B.atRole ∘ p) X B.slope where
  scale := s
  positive := hs
  shrink := ht
  origin := B.raw B.center
  horiz n := (S.patch n).horiz _ (B.z_mem _ n)
  vert n := (S.patch n).loc_height (B.z_mem _ n)
  z := B.z ∘ p
  i := B.labelSeq
  site i := .of_forall fun _ => B.z_mem (p i) _
  label l := .of_forall fun _ => B.label_mem l _
  sepSite _ _ h := B.distinct (hp.ne h)
  sepLabel _ _ h := B.label_distinct h
  through i r := B.label_realized (p i,r)
  loc i := hX i
  slope i r := B.label_slope (p i) r

theorem raw_incidence {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (ht : Tendsto s U (𝓝 0))
    {p q : B.Node} {u v : Vec}
    (hu : Tendsto (B.rawView s p) U (𝓝 u)) (hv : Tendsto (B.rawView s q) U (𝓝 v))
    {i j : Fin 4} (hij : B.atRole p i = B.atRole q j) :
    v.2 - u.2 = B.slope (B.atRole p i) * (v.1 - u.1) := by
  let W := {x : B.Node // x = p ∨ x = q}
  let X := fun x : B.Node => limit (B.rawView s x)
  have he {x : B.Node} {w : Vec} (h : Tendsto (B.rawView s x) U (𝓝 w)) : X x = w :=
    h.limUnder_eq
  have hh (x : W) : Tendsto (B.rawView s x.val) U (𝓝 (X x.val)) := by
    rcases x.2 with hx | hx
    · rw [hx,he hu]
      exact hu
    · rw [hx,he hv]
      exact hv
  let Y := B.at_scale (@Subtype.val _ (fun x => x = p ∨ x = q))
    Subtype.val_injective s hs ht (X ∘ Subtype.val) hh
  rw [← he hu, ← he hv]
  exact Y.incidence (s := ⟨p,.inl rfl⟩) (t := ⟨q,.inr rfl⟩) (r := i) (q := j) hij

def rawScale (p : B.Node) (n : ℕ) : ℝ :=
  if 0 < B.rawSize p n then B.rawSize p n else 1

theorem rawScale_pos (p : B.Node) (n : ℕ) : 0 < B.rawScale p n := by
  unfold rawScale
  split <;> first | assumption | norm_num

theorem rawScale_eq {p : B.Node} (h : p ≠ B.center) :
    ∀ᶠ n in U, B.rawScale p n = B.rawSize p n :=
  (B.raw_pos h).mono fun _ hn => if_pos hn

theorem rawScale_zero {p : B.Node} (h : p ≠ B.center) :
    Tendsto (B.rawScale p) U (𝓝 0) :=
  (B.raw_size p).congr' ((B.rawScale_eq h).mono fun _ hn => hn.symm)

def direction (p : B.Node) : Vec := limit (B.rawView (B.rawScale p) p)

theorem direction_unit {p : B.Node} (hp : p ≠ B.center) :
    ∀ᶠ n in U, l1 (B.rawView (B.rawScale p) p n) = 1 := by
  filter_upwards [B.rawScale_eq hp] with n hn
  rw [B.raw_norm _ (B.rawScale_pos p n), ← hn, div_self (B.rawScale_pos p n).ne']

theorem direction_limit {p : B.Node} (hp : p ≠ B.center) :
    Tendsto (B.rawView (B.rawScale p) p) U (𝓝 (B.direction p)) :=
  vec_limit ((B.direction_unit hp).mono fun _ hn => hn.le)

theorem direction_norm {p : B.Node} (hp : p ≠ B.center) : l1 (B.direction p) = 1 :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_l1 (B.direction_limit hp))
    tendsto_const_nhds (B.direction_unit hp)

theorem direction_ne {p : B.Node} (hp : p ≠ B.center) : B.direction p ≠ 0 := by
  intro h
  have hh := B.direction_norm hp
  rw [h, l1_zero] at hh
  exact zero_ne_one hh

def controlled (q p : B.Node) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in U, B.rawSize p n ≤ C * B.rawSize q n

theorem center_controlled (q : B.Node) : B.controlled q B.center :=
  ⟨1,one_pos,.of_forall fun n => by rw [B.raw_center,one_mul]; exact B.raw_nonneg q n⟩

theorem negligible {q p u : B.Node} (hp : ¬ B.controlled q p)
    (hu : B.controlled q u) :
    Tendsto (B.rawView (B.rawScale p) u) U (𝓝 0) := by
  have hne : p ≠ B.center := by rintro rfl; exact hp (B.center_controlled q)
  obtain ⟨C,hC,h⟩ := hu
  apply tendsto_of_l1
  intro ε hε
  have hlt : ∀ᶠ n in U, ¬ B.rawSize p n ≤ C / ε * B.rawSize q n :=
    Ultrafilter.eventually_not.mpr (fun he => hp ⟨_,div_pos hC hε,he⟩)
  filter_upwards [h,hlt,B.rawScale_eq hne] with n hu hn he
  rw [sub_zero,B.raw_norm _ (B.rawScale_pos p n),div_le_iff₀ (B.rawScale_pos p n),he]
  apply le_trans hu
  rw [← mul_div_right_comm, not_le, div_lt_iff₀ hε] at hn
  exact hn.le.trans_eq (mul_comm _ _)

theorem controlled_intersection {q u v p : B.Node} {i j : Fin 4} (hij : i ≠ j)
    (hi : B.atRole u i = B.atRole p i) (hj : B.atRole v j = B.atRole p j)
    (hu : B.controlled q u) (hv : B.controlled q v) : B.controlled q p := by
  by_contra hp
  have hne : p ≠ B.center := by rintro rfl; exact hp (B.center_controlled q)
  have he := B.direction_limit hne
  have hx := B.raw_incidence (B.rawScale_pos p) (B.rawScale_zero hne) (B.negligible hp hu) he hi
  have hy := B.raw_incidence (B.rawScale_pos p) (B.rawScale_zero hne) (B.negligible hp hv) he hj
  simp only [Prod.fst_zero,Prod.snd_zero,sub_zero] at hx hy
  have hs : B.slope (B.atRole u i) ≠ B.slope (B.atRole v j) := by
    have hh : a ≤ |B.slope (B.atRole u i) - B.slope (B.atRole v j)| :=
      B.cross (i := (u,i)) (j := (v,j)) hij
    exact sub_ne_zero.mp (abs_pos.mp ((S.patch 0).pos.trans_le hh))
  have hz : (B.direction p).1 = 0 := by
    by_contra he
    exact hs (mul_right_cancel₀ he (hx.symm.trans hy))
  apply B.direction_ne hne
  exact Prod.ext hz (by rw [hx,hz,mul_zero]; rfl)

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteRaw

section SourceFiniteDrawing

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace Rooted

variable {L a δ : ℝ} {S : Patches L a δ} (B : Rooted S)

theorem local_control (W : Finset B.Node) {d : B.Node} (hd : d ≠ B.center) :
    ∃ q, q ≠ B.center ∧ ∀ x ∈ W, B.controlled q x := by
  let V := insert d W
  have hn : V.Nonempty := ⟨d,mem_insert_self _ _⟩
  choose p hp hu using fun n => V.exists_max_image (fun x => B.rawSize x n) hn
  obtain ⟨q,hq⟩ := stabilize p (.of_forall hp)
  have he (x) (hx : x ∈ V) : ∀ᶠ n in U, B.rawSize x n ≤ B.rawSize q n := by
    filter_upwards [hq] with n hh
    rw [← hh]
    exact hu n x hx
  refine ⟨q,?_,fun x hx => ⟨1,one_pos,?_⟩⟩
  · intro h
    obtain ⟨n,hlt,hle⟩ := ((B.raw_pos hd).and (he d (mem_insert_self _ _))).exists
    rw [h,B.raw_center] at hle
    exact hlt.not_ge hle
  · exact (he x (mem_insert_of_mem hx)).mono fun _ hn => by rwa [one_mul]

theorem record_exists (d : B.Node) (hd : d ≠ B.center)
    (h : ¬ ∃ q, q ≠ B.center ∧ ∀ x, B.controlled q x) (t : ℝ) :
    ∃ p q, t < B.radius (0,0) p ∧ ¬ B.controlled q p ∧
      ∀ x, B.radius (0,0) x < B.radius (0,0) p → B.controlled q x := by
  let V := (B.finite_radius (0,0) t).toFinset
  obtain ⟨q,hq,hw⟩ := B.local_control V hd
  have he : ∃ p, ¬ B.controlled q p := not_forall.mp (fun hq' => h ⟨q,hq,hq'⟩)
  obtain ⟨p,hp,hm⟩ := least_cost _ (B.finite_radius (0,0)) _ he
  refine ⟨p,q,?_,hp,fun x hx => by_contra fun hu => hx.not_ge (hm _ hu)⟩
  exact lt_of_not_ge fun hn => hp (hw p (by simpa [V] using hn))

theorem blocked {p q z : B.Node} (hp : ¬ B.controlled q p) (hz : B.controlled q z) :
    dot (B.cellPoint z - B.cellPoint p) (B.direction p) ≤ 0 := by
  have hne : p ≠ B.center := by rintro rfl; exact hp (B.center_controlled q)
  have hh := B.raw_monotone (.of_forall (B.rawScale_pos p)) (B.direction_limit hne)
    (B.negligible hp hz)
  rw [zero_sub] at hh
  simp only [dot, Prod.fst_neg, Prod.snd_neg, mul_neg] at hh ⊢
  linarith only [hh]

variable {D : S.Data} {G : Schedule D.tests}

theorem global_control (A : Anchor B G) :
    ∃ q, q ≠ B.center ∧ ∀ x, B.controlled q x := by
  by_contra h
  let d := A.route.point (B.center,0) 1
  have hd : d ≠ B.center :=
    (A.route.site_injective (B.center,0)).ne (show (1:ℤ) ≠ 0 by decide) ∘
      (fun he => he.trans (A.route.point_zero (B.center,0)).symm)
  choose p q hr hp hq using fun n : ℕ => B.record_exists d hd h n
  let r := fun n => B.radius (0,0) (p n)
  let Y := fun n => B.scaled (0,0) (r n) (p n)
  let E := fun n => B.direction (p n)
  have hrs (n) : 0 < r n := lt_of_le_of_lt (Nat.cast_nonneg _) (hr n)
  have hy (n) : rad (Y n) ≤ 1 := by
    unfold Y
    rw [B.scaled_rad _ (hrs n)]
    exact (div_self (hrs n).ne').le
  have hu (n) : p n ≠ B.center := fun he => hp n (he.symm ▸ B.center_controlled (q n))
  have he (n) : l1 (E n) = 1 := B.direction_norm (hu n)
  obtain ⟨y,hY,hy⟩ := Anchor.inside_limit tendsto_const_nhds (.of_forall hy)
  have hE := vec_limit (.of_forall (fun n => (he n).le))
  have hn : limit E ≠ 0 := by
    have hh := tendsto_nhds_unique_of_eventuallyEq (tendsto_l1 hE)
      tendsto_const_nhds (.of_forall he)
    intro hk
    rw [hk,l1_zero] at hh
    exact zero_ne_one hh
  obtain ⟨z,hz,x,u,v,hx,he⟩ := A.standard.inward_witness
    (r := r) (.of_forall fun n => (hr n).le) hy hn
  apply hz.not_ge
  apply le_of_tendsto (tendsto_dot (hx.sub hY) hE)
  filter_upwards [he] with n hh
  obtain ⟨hu,hv,i,j,hij,hi,hj⟩ := hh
  have hx' := B.controlled_intersection hij hi hj (hq n _ hu) (hq n _ hv)
  unfold Y scaled
  rw [← smul_sub,sub_sub_sub_cancel_right,dot_left_scale]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (hrs n)).le (B.blocked (hp n) hx')

structure Drawing (B : Rooted S) where
  X : B.Node → Vec
  blowup : Blowup S B.atRole X B.slope
  center_zero : X B.center = 0
  nonzero : ∃ p, X p ≠ 0
  monotone : ∀ p q, 0 ≤ dot (B.cellPoint q - B.cellPoint p) (X q - X p)
  source : ∃ s : ℕ → ℝ, (∀ n, 0 < s n) ∧ Tendsto s U (𝓝 0) ∧
    ∀ p, Tendsto (B.rawView s p) U (𝓝 (X p))

theorem drawing (A : Anchor B G) : Nonempty B.Drawing := by
  obtain ⟨q,hq,h⟩ := B.global_control A
  let s := B.rawScale q
  let X := fun p => limit (B.rawView s p)
  have he (p : B.Node) : Tendsto (B.rawView s p) U (𝓝 (X p)) := by
    obtain ⟨C,_,hc⟩ := h p
    apply vec_limit (K := C)
    filter_upwards [hc,B.rawScale_eq hq] with n hn hm
    rw [B.raw_norm _ (B.rawScale_pos q n), div_le_iff₀ (B.rawScale_pos q n),hm]
    exact hn
  refine ⟨X,B.at_scale id Function.injective_id s (B.rawScale_pos q)
    (B.rawScale_zero hq) X he,?_,⟨q,B.direction_ne hq⟩,
    fun p u => B.raw_monotone (.of_forall (B.rawScale_pos q)) (he p) (he u),
    ⟨s,B.rawScale_pos q,B.rawScale_zero hq,he⟩⟩
  apply tendsto_nhds_unique_of_eventuallyEq (he B.center) tendsto_const_nhds
  exact .of_forall fun n => by rw [B.raw_scaled, sub_self, smul_zero]

namespace Drawing

variable {B} (Y : B.Drawing)

def offset (i : B.Carrier) : ℝ :=
  (Y.X (B.rep i).1).2 - B.slope i * (Y.X (B.rep i).1).1

theorem incident (p : B.Node) (i : Fin 4) :
    (Y.X p).2 = B.slope (B.atRole p i) * (Y.X p).1 + Y.offset (B.atRole p i) := by
  have he := Y.blowup.incidence (s := p) (r := i)
    (t := (B.rep (B.atRole p i)).1) (q := (B.rep (B.atRole p i)).2)
    (B.carrier_rep (B.atRole p i)).symm
  unfold offset
  linarith only [he]

end Drawing

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteDrawing

section SourceFiniteExtent

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace Rooted

variable {L a δ : ℝ} {S : Patches L a δ} (B : Rooted S)

theorem closest (y : Vec) : ∃ p, ∀ x, l1 (B.cellPoint p - y) ≤ l1 (B.cellPoint x - y) := by
  let f := fun x => l1 (B.cellPoint x - y)
  have he (t : ℝ) : {x | f x ≤ t}.Finite := by
    apply (B.finite_radius (0,0) (t + l1 (y - indexReal (0,0)))).subset
    intro x hx
    exact (rad_le_l1 _).trans ((l1_triangle _ y _).trans (add_le_add_left hx _))
  obtain ⟨p,_,h⟩ := least_cost f he (fun _ => True) ⟨B.center,trivial⟩
  exact ⟨p,fun x => h x trivial⟩

def nearest (y : Vec) : B.Node := (B.closest y).choose

theorem nearest_le (y : Vec) (p : B.Node) :
    l1 (B.cellPoint (B.nearest y) - y) ≤ l1 (B.cellPoint p - y) :=
  (B.closest y).choose_spec p

def baseNode (q : Index) : B.Node :=
  if q = (0,0) then B.center else B.nearest (indexReal q)

theorem base_zero : B.baseNode (0,0) = B.center := if_pos rfl

theorem base_le (q : Index) (p : B.Node) :
    l1 (B.cellPoint (B.baseNode q) - indexReal q) ≤ l1 (B.cellPoint p - indexReal q) + 2 := by
  unfold baseNode
  split
  · subst q
    exact (B.cell_error B.center).trans (le_add_of_nonneg_left (l1_nonneg _))
  · exact (B.nearest_le _ p).trans (le_add_of_nonneg_right (by norm_num))

namespace Drawing

variable {B} (Y : B.Drawing)

def origin (q : Index) := Y.X (B.baseNode q)
def height (q : Index) (p : B.Node) := l1 (Y.X p - Y.origin q)

theorem origin_zero : Y.origin (0,0) = 0 := by rw [origin,base_zero,Y.center_zero]

theorem height_nonneg (q : Index) (p : B.Node) : 0 ≤ Y.height q p := l1_nonneg _

def weights (q : Index) (t : ℝ) : Finset ℝ :=
  insert 0 ((B.finite_radius q t).toFinset.image (Y.height q))

def extent (q : Index) (t : ℝ) : ℝ :=
  (Y.weights q t).max' ⟨0,mem_insert_self _ _⟩

theorem extent_nonneg (q : Index) (t : ℝ) : 0 ≤ Y.extent q t :=
  Finset.le_max' _ _ (mem_insert_self _ _)

theorem height_le {q : Index} {t : ℝ} {p : B.Node} (h : B.radius q p ≤ t) :
    Y.height q p ≤ Y.extent q t :=
  Finset.le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ (by simpa using h :
    p ∈ (B.finite_radius q t).toFinset)))

theorem attained {q : Index} {t : ℝ} (h : 0 < Y.extent q t) :
    ∃ p, B.radius q p ≤ t ∧ Y.height q p = Y.extent q t := by
  have he : Y.extent q t ∈ Y.weights q t := Finset.max'_mem _ _
  rw [weights,mem_insert] at he
  obtain ⟨p,hp,hq⟩ := mem_image.mp (he.resolve_left h.ne')
  exact ⟨p,by simpa using hp,hq⟩

theorem extent_mono (q : Index) : Monotone (Y.extent q) := by
  intro t u h
  by_cases hh : 0 < Y.extent q t
  · obtain ⟨p,hp,he⟩ := Y.attained hh
    exact he.symm.le.trans (Y.height_le (hp.trans h))
  · exact (not_lt.mp hh).trans (Y.extent_nonneg _ _)

theorem residual_bound {u p : B.Node} {q : Index} {i : Fin 4}
    (hi : B.atRole u i = B.atRole p i) {t : ℝ} (hu : Y.height q u ≤ t) :
    |(Y.X p - Y.origin q).2 - B.slope (B.atRole p i) * (Y.X p - Y.origin q).1| ≤ L*t := by
  let m := B.slope (B.atRole p i)
  have he : (Y.X p - Y.origin q).2 - m * (Y.X p - Y.origin q).1 =
      (Y.X u - Y.origin q).2 - m * (Y.X u - Y.origin q).1 := by
    simp only [Prod.fst_sub, Prod.snd_sub, Y.incident p i, Y.incident u i, hi, m]
    ring
  rw [he]
  apply le_trans (abs_sub _ _)
  rw [abs_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (S.patch 0).L_pos.le)
  unfold height l1
  rw [mul_add,add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_right (B.slope_bound _) (abs_nonneg _))
    (le_mul_of_one_le_left (abs_nonneg _) (S.patch 0).one_le)

def crossFactor (L a : ℝ) := (1+L)*(2*L/a) + L

theorem crossing {u v p : B.Node} {q : Index} {i j : Fin 4} (hij : i ≠ j)
    (hi : B.atRole u i = B.atRole p i) (hj : B.atRole v j = B.atRole p j)
    {t : ℝ} (hu : Y.height q u ≤ t) (hv : Y.height q v ≤ t) :
    Y.height q p ≤ crossFactor L a * t := by
  let m := B.slope (B.atRole p i)
  let m' := B.slope (B.atRole p j)
  let z := Y.X p - Y.origin q
  have h₁ : |z.2 - m * z.1| ≤ L*t := Y.residual_bound hi hu
  have h₂ : |z.2 - m' * z.1| ≤ L*t := Y.residual_bound hj hv
  have hd : a ≤ |m-m'| := B.cross (i := (p,i)) (j := (p,j)) hij
  have hx : |z.1| ≤ 2*L/a*t := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (S.patch 0).pos, mul_comm, mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_right hd (abs_nonneg _))
    rw [← abs_mul, show (m-m')*z.1 = (z.2-m'*z.1)-(z.2-m*z.1) by ring, two_mul]
    exact (abs_sub _ _).trans (add_le_add h₂ h₁)
  have hy : |z.2| ≤ L*t + L*|z.1| := by
    have hh := abs_add_le (z.2-m*z.1) (m*z.1)
    rw [sub_add_cancel,abs_mul] at hh
    exact hh.trans (add_le_add h₁ (mul_le_mul_of_nonneg_right (B.slope_bound _) (abs_nonneg _)))
  change |z.1| + |z.2| ≤ _
  unfold crossFactor
  linarith only [hx, hy, mul_le_mul_of_nonneg_left hx (S.patch 0).L_pos.le]

end Drawing

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteExtent

section SourceFiniteGrowth

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace Rooted

variable {L a δ : ℝ} {S : Patches L a δ} {B : Rooted S}

namespace Drawing

variable (Y : B.Drawing)

def view (q : Index) (s : ℝ) (p : B.Node) := s⁻¹ • (Y.X p - Y.origin q)

theorem view_norm (q : Index) {s : ℝ} (hs : 0 < s) (p : B.Node) :
    l1 (Y.view q s p) = Y.height q p / s := by
  rw [view,l1_scale,abs_of_pos (inv_pos.mpr hs),inv_mul_eq_div]
  rfl

theorem view_monotone (q : Index) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (p z : B.Node) :
    0 ≤ dot (B.scaled q r z - B.scaled q r p) (Y.view q s z - Y.view q s p) := by
  unfold view scaled
  rw [← smul_sub,← smul_sub,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,
    dot_left_scale,dot_right_scale]
  exact mul_nonneg (inv_pos.mpr hr).le (mul_nonneg (inv_pos.mpr hs).le (Y.monotone p z))

variable {D : S.Data} {G : Schedule D.tests} {A : Anchor B G}
    {q : ℕ → Index} {T j : ℕ → ℕ} {r : ℕ → ℝ}

theorem exclude (h : A.Prepared q T) (hr : ∀ᶠ n in U, (T n : ℝ) ≤ r n)
    (hj : Tendsto j U atTop) {p : ℕ → B.Node}
    (hp : ∀ᶠ n in U, B.radius (q n) (p n) ≤ (1+1/((j n : ℝ)+1))*r n ∧
      ((j n : ℝ)+1) * Y.extent (q n) (r n) < Y.height (q n) (p n)) : False := by
  let s := fun n => Y.height (q n) (p n)
  let V := fun n => Y.view (q n) (s n)
  let H := fun n => B.scaled (q n) (r n)
  have hpos : ∀ᶠ n in U, 0 < r n := (h.large hr).eventually (eventually_gt_atTop 0)
  have hs : ∀ᶠ n in U, 0 < s n := by
    filter_upwards [hp] with n hn
    exact (mul_nonneg (by positivity) (Y.extent_nonneg _ _)).trans_lt hn.2
  have he : ∀ᶠ n in U, l1 (V n (p n)) = 1 := by
    filter_upwards [hs] with n hn
    rw [show V n (p n) = Y.view (q n) (s n) (p n) from rfl, Y.view_norm _ hn]
    exact div_self hn.ne'
  have hv := vec_limit (he.mono fun _ hn => hn.le)
  have hne : limit (fun n => V n (p n)) ≠ 0 := by
    have hh := tendsto_nhds_unique_of_eventuallyEq (tendsto_l1 hv) tendsto_const_nhds he
    intro hz
    rw [hz,l1_zero] at hh
    exact zero_ne_one hh
  have hi := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hj
  have hk : Tendsto (fun n => 1+1/((j n : ℝ)+1)) U (𝓝 1) := by
    simpa using hi.const_add 1
  have hh : ∀ᶠ n in U, rad (H n (p n)) ≤ 1+1/((j n : ℝ)+1) := by
    filter_upwards [hpos,hp] with n hn hn'
    unfold H
    rw [B.scaled_rad _ hn,div_le_iff₀ hn]
    exact hn'.1
  obtain ⟨y,hp',hy⟩ := Anchor.inside_limit hk hh
  obtain ⟨z,hz,x,u,v,hx,he⟩ := h.inward_witness hr hy hne
  have hzero : Tendsto (fun n => V n (x n)) U (𝓝 0) := by
    apply tendsto_of_l1
    intro ε hε
    have hlim := hi.const_mul (crossFactor L a)
    rw [mul_zero] at hlim
    filter_upwards [he,hs,hp,(tendsto_order.mp hlim).2 _ hε] with n hh hn hk ht
    obtain ⟨hu,hv,i,k,hij,h₁,h₂⟩ := hh
    have hc := Y.crossing hij h₁ h₂ (Y.height_le hu.le) (Y.height_le hv.le)
    rw [sub_zero]
    unfold V
    rw [Y.view_norm _ hn]
    apply le_trans _ ht.le
    rw [Function.comp_apply, mul_one_div, div_le_div_iff₀ hn (by positivity)]
    have hL := (S.patch 0).L_pos
    have ha := (S.patch 0).pos
    have hcf : 0 ≤ crossFactor L a := by unfold crossFactor; positivity
    have hh' := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (j n : ℝ)+1)
    exact hh'.trans (by
      rw [mul_assoc, mul_comm (Y.extent _ _)]
      exact mul_le_mul_of_nonneg_left hk.2.le hcf)
  apply hz.not_ge
  have hm := ge_of_tendsto (tendsto_dot (hx.sub hp') (hzero.sub hv))
    (show ∀ᶠ n in U, 0 ≤ dot (H n (x n) - H n (p n)) (V n (x n) - V n (p n)) from
      (hpos.and hs).mono fun n hn => Y.view_monotone _ hn.1 hn.2 _ _)
  rw [zero_sub] at hm
  simp only [dot, Prod.fst_neg, Prod.snd_neg, mul_neg] at hm ⊢
  linarith only [hm]

def Stretch (q : Index) (T j : ℕ) : Prop :=
  ∀ r : ℝ, (T : ℝ) ≤ r →
    Y.extent q ((1+1/((j:ℝ)+1))*r) ≤ ((j:ℝ)+1) * Y.extent q r

theorem violation {q : Index} {T j : ℕ} (h : ¬ Y.Stretch q T j) :
    ∃ r : ℝ, ∃ p : B.Node, (T : ℝ) ≤ r ∧ B.radius q p ≤ (1+1/((j:ℝ)+1))*r ∧
      ((j:ℝ)+1) * Y.extent q r < Y.height q p := by
  unfold Stretch at h
  push Not at h
  obtain ⟨r,hr,hh⟩ := h
  obtain ⟨p,hp,he⟩ := Y.attained ((mul_nonneg (by positivity) (Y.extent_nonneg _ _)).trans_lt hh)
  exact ⟨r,p,hr,hp,hh.trans_eq he.symm⟩

theorem stretch (h : A.Prepared q T) : ∃ j, ∀ᶠ n in U, Y.Stretch (q n) (T n) j := by
  by_contra he
  have hh (j) : ∀ᶠ n in U, ¬ Y.Stretch (q n) (T n) j :=
    Ultrafilter.eventually_not.mpr (fun hn => he ⟨j,hn⟩)
  obtain ⟨j,hj,hf⟩ := slow _ hh
  let E := fun n (z : ℝ × B.Node) => (T n : ℝ) ≤ z.1 ∧
    B.radius (q n) z.2 ≤ (1+1/((j n:ℝ)+1))*z.1 ∧
      ((j n:ℝ)+1) * Y.extent (q n) z.1 < Y.height (q n) z.2
  let z := fun n => Classical.epsilon (E n)
  have hz : ∀ᶠ n in U, E n (z n) := by
    filter_upwards [hf] with n hn
    obtain ⟨r,p,hp⟩ := Y.violation (hn (j n) le_rfl)
    exact Classical.epsilon_spec (p := E n) ⟨(r,p),hp⟩
  exact Y.exclude (p := fun n => (z n).2) (r := fun n => (z n).1)
    h (hz.mono fun _ hn => hn.1) hj (hz.mono fun _ hn => hn.2)

variable {Y}

theorem Stretch.iterate {q : Index} {T j : ℕ} (h : Y.Stretch q T j) (k : ℕ) :
    Y.extent q ((1+1/((j:ℝ)+1))^k * T) ≤ ((j:ℝ)+1)^k * Y.extent q T := by
  have h₁ : 1 ≤ 1+1/((j:ℝ)+1) := le_add_of_nonneg_right (by positivity)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
    exact (h _ (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ h₁))).trans
      (mul_le_mul_of_nonneg_left ih (by positivity))

theorem Stretch.nonzero {q : Index} {T j : ℕ} (h : Y.Stretch q T j) (ht : 0 < T) :
    0 < Y.extent q T := by
  obtain ⟨p,hp⟩ : ∃ p, Y.X p ≠ Y.origin q := by
    by_cases hz : Y.origin q = 0
    · rw [hz]; exact Y.nonzero
    · exact ⟨B.center, by rw [Y.center_zero]; exact Ne.symm hz⟩
  have h₁ : 1 < 1+1/((j:ℝ)+1) := lt_add_of_pos_right _ (by positivity)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (B.radius q p / T) h₁
  have hr := (div_lt_iff₀ (by positivity : 0 < (T : ℝ))).mp hk
  have he : 0 < Y.height q p := l1_pos (sub_ne_zero.mpr hp)
  have hh := he.trans_le ((Y.height_le hr.le).trans (h.iterate k))
  exact pos_of_mul_pos_right hh (by positivity)

variable (Y)

theorem positive (h : A.Prepared q T) : ∀ᶠ n in U, 0 < Y.extent (q n) (T n) := by
  obtain ⟨_,hj⟩ := Y.stretch h
  filter_upwards [hj,h.grows.eventually (eventually_gt_atTop 0)] with n hn ht
  exact hn.nonzero ht

theorem growth (h : A.Prepared q T) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in U, Y.extent (q n) (K*T n) ≤ C*Y.extent (q n) (T n) := by
  obtain ⟨j,hj⟩ := Y.stretch h
  have h₁ : 1 < 1+1/((j:ℝ)+1) := lt_add_of_pos_right _ (by positivity)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt K h₁
  refine ⟨((j:ℝ)+1)^k,by positivity,?_⟩
  filter_upwards [hj] with n hn
  exact (Y.extent_mono _ (mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg _))).trans
    (hn.iterate k)

end Drawing

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteGrowth

section SourceFiniteRelation

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

structure PlaneData (R : Vec → Vec → Prop) (w : Fin 4 → Vec) (m : Fin 4 → ℝ) : Prop where
  independent : ∀ i j, i ≠ j → det (w i) (w j) ≠ 0
  distinct : ∀ i j, i ≠ j → m i ≠ m j
  full : ∀ x, ∃ u, R x u
  mono : ∀ {x y u v}, R x u → R y v → 0 ≤ dot (y-x) (v-u)
  bounded : ∀ K : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ {x u}, R x u → l1 x ≤ K → l1 u ≤ C
  origin : R 0 0
  nonzero : ∃ x u, R x u ∧ u ≠ 0
  shift : ∀ (x : Vec) (i : Fin 4) (t : ℝ), ∃ u v,
    R x u ∧ R (x+t • w i) v ∧ v.2-u.2 = m i * (v.1-u.1)

namespace Rooted

variable {L a δ : ℝ} {S : Patches L a δ} {B : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {A : Anchor B G}
    {q : ℕ → Index} {T : ℕ → ℕ}

namespace Anchor.Prepared

theorem positive (h : A.Prepared q T) : ∀ᶠ n in U, 0 < (T n : ℝ) :=
  (tendsto_natCast_atTop_atTop.comp h.grows).eventually (eventually_gt_atTop 0)

theorem sample_at (h : A.Prepared q T) (y : Vec) :
    Nonempty (A.Drawn q (fun n => (T n : ℝ)) y) :=
  h.sample (.of_forall fun _ => le_rfl) _

theorem mesh_small (h : A.Prepared q T) :
    Tendsto (fun n => 2/(T n : ℝ)) U (𝓝 0) :=
  ((tendsto_natCast_atTop_atTop.comp h.grows) :
    Tendsto (fun n => (T n : ℝ)) U atTop).const_div_atTop _

theorem base_limit (h : A.Prepared q T) :
    Tendsto (fun n => B.scaled (q n) (T n) (B.baseNode (q n))) U (𝓝 0) := by
  obtain ⟨Z⟩ := h.sample_at 0
  have hh := (tendsto_l1 Z.atTarget).add h.mesh_small
  rw [l1_zero,zero_add] at hh
  apply tendsto_of_l1
  intro ε hε
  filter_upwards [h.positive, (tendsto_order.mp hh).2 ε hε] with n hn ht
  rw [sub_zero]
  apply le_trans _ ht.le
  unfold scaled
  rw [l1_scale,l1_scale,abs_of_pos (inv_pos.mpr hn),inv_mul_eq_div,inv_mul_eq_div,← add_div]
  exact div_le_div_of_nonneg_right (B.base_le _ _) hn.le

end Anchor.Prepared

namespace Drawing

variable (Y : B.Drawing)

def std (q : Index) (T : ℕ) (p : B.Node) : Vec := Y.view q (Y.extent q T) p

def Relation (q : ℕ → Index) (T : ℕ → ℕ) (x u : Vec) : Prop :=
  ∃ p : ℕ → B.Node, Tendsto (fun n => B.scaled (q n) (T n) (p n)) U (𝓝 x) ∧
    Tendsto (fun n => Y.std (q n) (T n) (p n)) U (𝓝 u)

theorem std_bound (h : A.Prepared q T) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in U, ∀ p : B.Node, rad (B.scaled (q n) (T n) p) ≤ K →
      l1 (Y.std (q n) (T n) p) ≤ C := by
  obtain ⟨C,hC,hc⟩ := Y.growth h K
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,h.positive,Y.positive h] with n hn ht hs
  intro p hp
  rw [B.scaled_rad _ ht, div_le_iff₀ ht] at hp
  rw [std,Y.view_norm _ hs,div_le_iff₀ hs]
  exact (Y.height_le hp).trans hn

theorem std_limit (h : A.Prepared q T) {p : ℕ → B.Node} {x : Vec}
    (hx : Tendsto (fun n => B.scaled (q n) (T n) (p n)) U (𝓝 x)) :
    ∃ u, Tendsto (fun n => Y.std (q n) (T n) (p n)) U (𝓝 u) := by
  obtain ⟨C,_,hc⟩ := Y.std_bound h (rad x + 1)
  refine ⟨_,vec_limit (K := C) ?_⟩
  filter_upwards [hc,(tendsto_order.mp (tendsto_rad hx)).2 _ (lt_add_one _)] with n hn hk
  exact hn _ hk.le

theorem view_incident (q : Index) (s : ℝ) {p z : B.Node} {i j : Fin 4}
    (h : B.atRole p i = B.atRole z j) :
    (Y.view q s z).2 - (Y.view q s p).2 =
      B.slope (B.atRole p i) * ((Y.view q s z).1 - (Y.view q s p).1) := by
  simp only [view,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul,
    ← mul_sub,sub_sub_sub_cancel_right,Y.blowup.incidence h]
  ring

theorem plane (h : A.Prepared q T) : PlaneData (Y.Relation q T) A.w A.m := by
  refine ⟨fun _ _ hij => A.w_det hij,fun _ _ hij => A.m_ne hij,?_,?_,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨Z⟩ := h.sample_at x
    obtain ⟨u,hu⟩ := Y.std_limit h Z.atTarget
    exact ⟨u,Z.node,Z.atTarget,hu⟩
  · rintro x y u v ⟨p,hp,hu⟩ ⟨z,hz,hv⟩
    apply ge_of_tendsto (tendsto_dot (hz.sub hp) (hv.sub hu))
    filter_upwards [h.positive,Y.positive h] with n hn hs
    exact Y.view_monotone _ hn hs _ _
  · intro K
    obtain ⟨C,hC,hc⟩ := Y.std_bound h (K+1)
    refine ⟨C,hC,?_⟩
    rintro x u ⟨p,hp,hu⟩ hx
    apply le_of_tendsto (tendsto_l1 hu)
    have hh' : rad x < K+1 := ((rad_le_l1 x).trans hx).trans_lt (lt_add_one _)
    filter_upwards [hc,(tendsto_order.mp (tendsto_rad hp)).2 _ hh'] with n hn hk
    exact hn _ hk.le
  · refine ⟨fun n => B.baseNode (q n),h.base_limit,?_⟩
    simp [std,view,origin]
  · let Q := fun n p => B.radius (q n) p ≤ (T n : ℝ) ∧
      Y.height (q n) p = Y.extent (q n) (T n)
    let p := fun n => Classical.epsilon (Q n)
    have hh : ∀ᶠ n in U, Q n (p n) :=
      (Y.positive h).mono fun n hn => Classical.epsilon_spec (Y.attained hn)
    have he : ∀ᶠ n in U, rad (B.scaled (q n) (T n) (p n)) ≤ 1 := by
      filter_upwards [hh,h.positive] with n hn ht
      rw [B.scaled_rad _ ht,div_le_one ht]
      exact hn.1
    obtain ⟨x,hx,_⟩ := Anchor.inside_limit tendsto_const_nhds he
    obtain ⟨u,hu⟩ := Y.std_limit h hx
    refine ⟨x,u,⟨p,hx,hu⟩,?_⟩
    have hone : l1 u = 1 := by
      apply tendsto_nhds_unique_of_eventuallyEq (tendsto_l1 hu) tendsto_const_nhds
      filter_upwards [hh,Y.positive h] with n hn hs
      rw [std,Y.view_norm _ hs,hn.2,div_self hs.ne']
    intro hz
    rw [hz,l1_zero] at hone
    exact zero_ne_one hone
  · intro x i t
    obtain ⟨Z⟩ := h.sample_at x
    obtain ⟨u,hu⟩ := Y.std_limit h Z.atTarget
    obtain ⟨v,hv⟩ := Y.std_limit h (Z.trajectory i t)
    refine ⟨u,v,⟨Z.node,Z.atTarget,hu⟩,⟨Z.neighbor i t,Z.trajectory i t,hv⟩,?_⟩
    apply tendsto_nhds_unique_of_eventuallyEq (hv.snd_nhds.sub hu.snd_nhds)
      ((Z.slope i).mul (hv.fst_nhds.sub hu.fst_nhds))
    exact .of_forall fun n => Y.view_incident _ _ (Z.neighbor_label i t n).symm

end Drawing

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteRelation

section SourceFiniteResidual

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace PlaneData

variable {R : Vec → Vec → Prop} {w : Fin 4 → Vec} {m : Fin 4 → ℝ} (H : PlaneData R w m)

theorem difference_bound {u v : Vec} {M : ℝ} (hu : l1 u ≤ M) (hv : l1 v ≤ M) :
    l1 (u-v) ≤ 2*M := by
  rw [sub_eq_add_neg, two_mul]
  exact (l1_add _ _).trans (add_le_add hu ((l1_neg _).le.trans hv))

def cut (R : Vec → Vec → Prop) (e : Vec) (a : ℝ) (M : ℝ) : Set Vec :=
  {x | ∃ u v, R x u ∧ R x v ∧ l1 u ≤ M ∧ l1 v ≤ M ∧ dot e u < a ∧ a < dot e v}

include H in
theorem thin (e : Vec) (a M : ℝ) : IsNowhereDense (cut R e a M) := by
  rw [isNowhereDense_iff_forall_notMem_nhds]
  rintro x ⟨_,v,_,hv,_,hv',_,hgt⟩ h
  have hid : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim : Tendsto (fun s : ℝ => x + s • e) (𝓝[>] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (hid.smul (tendsto_const_nhds (x := e)))
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hh⟩ := (ht.and (hlim.eventually (eventually_mem_set.mpr h))).exists
  let z := x + t • e
  have hz : ∃ᶠ y in 𝓝 z, y ∈ cut R e a M := mem_closure_iff_frequently.mp hh
  have hzero : Tendsto (fun y => l1 (y-z)*(2*M)) (𝓝 z) (𝓝 0) := by
    simpa [l1_zero] using (tendsto_l1 ((show Tendsto id (𝓝 z) (𝓝 z) from tendsto_id).sub_const z)).mul_const (2*M)
  apply (mul_pos ht (sub_pos.mpr hgt)).not_ge
  apply ge_of_tendsto_of_frequently hzero
  apply hz.mono
  rintro y ⟨u,_,hu,_,hu',_,hlt,_⟩
  have he : dot (y-z) (u-v) = dot (y-x) (u-v) + t * (dot e v - dot e u) := by
    simp [dot,z]
    ring
  apply le_trans _ ((le_abs_self _).trans ((dot_bound (y-z) (u-v)).trans
    (mul_le_mul_of_nonneg_left (difference_bound hu' hv') (l1_nonneg _))))
  rw [he]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hlt.le _) ht.le).trans
    (le_add_of_nonneg_left (H.mono hv hu))

include H in
theorem residual_order (e : Vec) :
    ∀ᶠ x in residual Vec, ∀ u v, R x u → R x v → dot e v ≤ dot e u := by
  have hh : ∀ᶠ x in residual Vec, ∀ a : ℚ, ∀ M : ℕ, x ∉ cut R e a M := by
    apply eventually_countable_forall.mpr
    intro a
    apply eventually_countable_forall.mpr
    intro M
    exact (H.thin e a M).isMeagre
  filter_upwards [hh] with x hx
  intro u v hu hv
  by_contra! h
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn h
  obtain ⟨M,hM⟩ := exists_nat_gt (max (l1 u) (l1 v))
  exact hx a M ⟨u,v,hu,hv,(le_max_left _ _).trans hM.le,
    (le_max_right _ _).trans hM.le,ha,ha'⟩

include H in
theorem unique_residual :
    ∀ᶠ x in residual Vec, ∀ u v, R x u → R x v → u = v := by
  filter_upwards [H.residual_order (1,0),H.residual_order (0,1)] with x h k
  intro u v hu hv
  ext
  · simpa [dot] using le_antisymm (h _ _ hv hu) (h _ _ hu hv)
  · simpa [dot] using le_antisymm (k _ _ hv hu) (k _ _ hu hv)

theorem translated {P : Vec → Prop} (h : ∀ᶠ x in residual Vec, P x) (t : Vec) :
    ∀ᶠ x in residual Vec, P (x+t) :=
  (show Tendsto (Homeomorph.addRight t) (residual Vec) (residual Vec) from
    (Homeomorph.addRight t).residual_map_eq.le).eventually h

end PlaneData

end FourLines.FiniteRank

end
end SourceFiniteResidual

section SourceFiniteBranch

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

structure PlaneBranch (R : Vec → Vec → Prop) (w : Fin 4 → Vec) (m : Fin 4 → ℝ)
    (F : Vec → Vec) : Prop where
  data : PlaneData R w m
  local_bound : ∃ C : ℝ, 0 < C ∧ ∀ x, l1 x ≤ 1 → l1 (F x) ≤ C
  paired : ∀ {x u}, R x u → ∀ y, 0 ≤ dot (y-x) (F y-u)
  shift : ∀ x i (t : ℝ), (F (x+t • w i)).2 - (F x).2 =
    m i * ((F (x+t • w i)).1 - (F x).1)

namespace PlaneData

variable {R : Vec → Vec → Prop} {w : Fin 4 → Vec} {m : Fin 4 → ℝ} (H : PlaneData R w m)

theorem auxiliary : ∃ f : Ultrafilter Vec, (f : Filter Vec) ≤ 𝓝 0 ∧
    (f : Filter Vec) ≤ residual Vec := by
  have : (𝓝 (0 : Vec) ⊓ residual Vec).NeBot := by
    apply inf_neBot_iff.mpr
    intro s hs t ht
    have hh := mem_closure_iff_frequently.mp ((dense_of_mem_residual ht) 0)
    exact frequently_iff.mp hh hs
  exact ⟨Ultrafilter.of _, (Ultrafilter.of_le _).trans inf_le_left,
    (Ultrafilter.of_le _).trans inf_le_right⟩

theorem small_limit {f : Ultrafilter Vec} (hf : (f : Filter Vec) ≤ 𝓝 0) (x : Vec) :
    Tendsto (fun t => t+x) f (𝓝 x) := by
  simpa using (show Tendsto id (f : Filter Vec) (𝓝 0) from tendsto_id.mono_left hf).add_const x

include H in
theorem branch : ∃ F, PlaneBranch R w m F := by
  obtain ⟨f,hf,hr⟩ := auxiliary
  choose g hg using H.full
  have small (x : Vec) := tendsto_l1 (small_limit hf x)
  have he (x : Vec) : ∃ u, Tendsto (fun t => g (t+x)) f (𝓝 u) := by
    obtain ⟨C,_,hc⟩ := H.bounded (l1 x + 1)
    have hh : ∀ᶠ t in (f : Filter Vec), g (t+x) ∈ Metric.closedBall (0 : Vec) C := by
      filter_upwards [(tendsto_order.mp (small x)).2 _ (lt_add_one _)] with t ht
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_l1 _).trans (hc (hg _) ht.le)
    obtain ⟨u,_,hu⟩ := (isCompact_closedBall (0 : Vec) C).ultrafilter_le_nhds'
      (f.map fun t => g (t+x)) hh
    rw [Ultrafilter.coe_map] at hu
    exact ⟨u,hu⟩
  choose F hF using he
  refine ⟨F,H,?_,?_,?_⟩
  · obtain ⟨C,hC,hc⟩ := H.bounded 2
    refine ⟨C,hC,fun x hx => ?_⟩
    apply le_of_tendsto (tendsto_l1 (hF x))
    filter_upwards [(tendsto_order.mp (small x)).2 2 (by linarith)] with t ht
    exact hc (hg _) ht.le
  · intro x u hu y
    apply ge_of_tendsto (tendsto_dot ((small_limit hf y).sub_const x) ((hF y).sub_const u))
    exact .of_forall fun _ => H.mono hu (hg _)
  · intro x i s
    let y := x + s • w i
    apply tendsto_nhds_unique_of_eventuallyEq ((hF y).snd_nhds.sub (hF x).snd_nhds)
      (((hF y).fst_nhds.sub (hF x).fst_nhds).const_mul (m i))
    filter_upwards [(translated H.unique_residual x).filter_mono hr,
      (translated H.unique_residual y).filter_mono hr] with t hx hy
    obtain ⟨u,v,hu,hv,hh⟩ := H.shift (t+x) i s
    rw [add_assoc] at hv
    have h₁ := hx _ _ hu (hg _)
    have h₂ := hy _ _ hv (hg _)
    rw [h₁,h₂] at hh
    exact hh

end PlaneData

end FourLines.FiniteRank

end
end SourceFiniteBranch

section SourceFiniteIncrements

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace PlaneBranch

variable {R : Vec → Vec → Prop} {w : Fin 4 → Vec} {m : Fin 4 → ℝ} {F : Vec → Vec} (H : PlaneBranch R w m F)

theorem span {u v : Vec} (h : det u v ≠ 0) (x : Vec) :
    ∃ a b : ℝ, x = a • u + b • v := by
  refine ⟨det x v / det u v, det u x / det u v,?_⟩
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    <;> field_simp <;> unfold det <;> ring

theorem two_lines {x : Vec} {a b : ℝ} (h : a ≠ b) (hx : x.2 = a*x.1) (hy : x.2 = b*x.1) :
    x = 0 := by
  have he : x.1 = 0 := by
    by_contra he
    exact h (mul_right_cancel₀ he (hx.symm.trans hy))
  exact Prod.ext he (by rw [hx,he,mul_zero]; rfl)

theorem rectangle (x p q : Vec) (F : Vec → Vec) :
    F (x+q+p) - F (x+q) - (F (x+p) - F x) =
    F (x+p+q) - F (x+p) - (F (x+q) - F x) := by
  rw [add_right_comm x q p]
  abel

include H in
theorem parallel (x q : Vec) (i : Fin 4) (a : ℝ) :
    let z := F (x+q+a • w i) - F (x+q) - (F (x+a • w i) - F x)
    z.2 = m i * z.1 := by
  simp only [Prod.snd_sub,Prod.fst_sub,H.shift, mul_sub]

include H in
theorem commute (x : Vec) {i j : Fin 4} (h : i ≠ j) (a b : ℝ) :
    F (x+b • w j+a • w i) - F (x+b • w j) = F (x+a • w i) - F x := by
  apply sub_eq_zero.mp
  apply two_lines (H.data.distinct i j h) (H.parallel x (b • w j) i a)
  rw [rectangle]
  exact H.parallel x (a • w i) j b

theorem others (i : Fin 4) : ∃ j k : Fin 4, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  fin_cases i
  · exact ⟨1,2,by decide⟩
  · exact ⟨0,2,by decide⟩
  · exact ⟨0,1,by decide⟩
  · exact ⟨0,1,by decide⟩

include H in
theorem fixed (x y : Vec) (i : Fin 4) (a : ℝ) :
    F (x+y+a • w i) - F (x+y) = F (x+a • w i) - F x := by
  obtain ⟨j,k,hj,hk,hjk⟩ := others i
  obtain ⟨b,c,rfl⟩ := span (H.data.independent _ _ hjk) y
  rw [← add_assoc x,H.commute _ hk,H.commute _ hj]

include H in
theorem increments (x y z : Vec) :
    F (x+y+z) - F (x+y) = F (x+z) - F x := by
  obtain ⟨b,c,rfl⟩ := span (H.data.independent 0 1 (by decide)) z
  rw [← add_assoc (x+y),← add_assoc x (b • w 0),add_right_comm x y (b • w 0)]
  have he := H.fixed x y 0 b
  have hf := H.fixed (x+b • w 0) y 1 c
  rw [add_right_comm x y (b • w 0)] at he
  exact sub_eq_sub_iff_add_eq_add.mpr (by
    have hh := congrArg₂ (· + ·) he hf
    linear_combination (norm := abel) hh)

include H in
theorem additive (x y : Vec) : F (x+y) - F 0 = (F x - F 0) + (F y - F 0) := by
  have hh := H.increments 0 x y
  rw [zero_add,zero_add] at hh
  rw [← sub_add_sub_cancel _ (F x) (F 0),hh,add_comm]

end PlaneBranch

end FourLines.FiniteRank

end
end SourceFiniteIncrements

section SourceFiniteAffine

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace PlaneBranch

variable {R : Vec → Vec → Prop} {w : Fin 4 → Vec} {m : Fin 4 → ℝ} {F : Vec → Vec} (H : PlaneBranch R w m F)

def incrementsHom : Vec →+ Vec where
  toFun x := F x - F 0
  map_zero' := sub_self _
  map_add' := H.additive

theorem hom_continuous : Continuous H.incrementsHom := by
  obtain ⟨C,_,hc⟩ := H.local_bound
  have he : {x : Vec | l1 x ≤ 1} ∈ 𝓝 0 :=
    (continuous_l1.tendsto 0).eventually (ge_mem_nhds (by rw [l1_zero]; norm_num))
  apply H.incrementsHom.continuous_of_isBounded_nhds_zero he
  apply (Metric.isBounded_iff_subset_closedBall 0).mpr
  refine ⟨2*C,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (norm_le_l1 _).trans (PlaneData.difference_bound (hc x hx)
    (hc 0 (by rw [l1_zero]; norm_num)))

include H in
theorem continuous : Continuous F := by
  have hh : Continuous (fun x => F x - F 0) := H.hom_continuous
  simpa only [sub_add_cancel] using hh.add_const (F 0)

include H in
theorem unique {x u : Vec} (hu : R x u) : F x = u := by
  let e := u - F x
  have hid : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim : Tendsto (fun s : ℝ => x + s • e) (𝓝[>] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (hid.smul (tendsto_const_nhds (x := e)))
  have hh : 0 ≤ dot e (F x - u) := by
    apply ge_of_tendsto (tendsto_dot (tendsto_const_nhds (x := e))
      (((H.continuous.tendsto x).comp hlim).sub_const u))
    have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    filter_upwards [ht] with t hp
    have hm := H.paired hu (x+t • e)
    rw [add_sub_cancel_left,dot_left_scale] at hm
    exact nonneg_of_mul_nonneg_right hm hp
  by_contra h
  have hp := dot_self_pos (show e ≠ 0 from sub_ne_zero.mpr (Ne.symm h))
  rw [← neg_sub u (F x)] at hh
  change 0 ≤ dot e (-e) at hh
  simp only [dot, Prod.fst_neg, Prod.snd_neg, mul_neg] at hh hp
  linarith only [hh,hp]

def linear : Vec →L[ℝ] Vec := H.incrementsHom.toRealLinearMap H.hom_continuous

theorem apply_linear (x : Vec) : H.linear x = F x := by
  change F x - F 0 = F x
  rw [H.unique H.data.origin, sub_zero]

end PlaneBranch

def FitsTriple (M : Vec →L[ℝ] Vec) (w : Fin 4 → Vec) (m : Fin 4 → ℝ) : Prop :=
  ∀ i, (M (w i)).2 = m i * (M (w i)).1

namespace PlaneData

variable {R : Vec → Vec → Prop} {w : Fin 4 → Vec} {m : Fin 4 → ℝ} (H : PlaneData R w m)

include H in
theorem linear : ∃ M : Vec →L[ℝ] Vec, FitsTriple M w m ∧ ∀ {x u}, R x u → M x = u := by
  obtain ⟨F,hF⟩ := H.branch
  refine ⟨hF.linear, ?_, fun {_ _} hu => (hF.apply_linear _).trans (hF.unique hu)⟩
  intro i
  have hh := hF.shift 0 i 1
  simpa only [one_smul,zero_add,hF.unique H.origin,Prod.fst_zero,Prod.snd_zero,
    sub_zero,hF.apply_linear] using hh

end PlaneData

namespace FitsTriple

variable {M N : Vec →L[ℝ] Vec} {w : Fin 4 → Vec} {m : Fin 4 → ℝ}

theorem sub (hu : FitsTriple M w m) (hv : FitsTriple N w m) :
    FitsTriple (M-N) w m := by
  intro i
  simp only [sub_apply,Prod.fst_sub,Prod.snd_sub,hu i,hv i,mul_sub]

theorem scale (hu : FitsTriple M w m) (s : ℝ) : FitsTriple (s • M) w m := by
  intro i
  simp only [smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hu i]
  ring

theorem single (hu : FitsTriple M w m) {i j : Fin 4}
    (h : det (w i) (w j) ≠ 0) (he : (M (w i)).1 = 0) (x : Vec) :
    (M x).2 = m j * (M x).1 := by
  obtain ⟨s,t,rfl⟩ := PlaneBranch.span h x
  simp only [map_add,map_smul,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    smul_eq_mul,hu i,hu j,he]
  ring

theorem vanish (hu : FitsTriple M w m)
    (hw : ∀ i j, i ≠ j → det (w i) (w j) ≠ 0) (hm : ∀ i j, i ≠ j → m i ≠ m j)
    {i : Fin 4} (he : (M (w i)).1 = 0) (x : Vec) : M x = 0 := by
  obtain ⟨j,k,hj,hk,hjk⟩ := PlaneBranch.others i
  exact PlaneBranch.two_lines (hm _ _ hjk)
    (hu.single (hw _ _ hj) he x) (hu.single (hw _ _ hk) he x)

theorem agree (hu : FitsTriple M w m) (hv : FitsTriple N w m)
    (hw : ∀ i j, i ≠ j → det (w i) (w j) ≠ 0) (hm : ∀ i j, i ≠ j → m i ≠ m j)
    {i : Fin 4} (he : (M (w i)).1 = (N (w i)).1) : M = N := by
  apply ContinuousLinearMap.ext
  intro x
  exact sub_eq_zero.mp ((hu.sub hv).vanish hw hm (i := i) (sub_eq_zero.mpr he) x)

theorem bijective (hu : FitsTriple M w m)
    (hm : ∀ i j, i ≠ j → m i ≠ m j)
    (he : ∀ i, (M (w i)).1 ≠ 0) : Function.Bijective M := by
  have hd : det (M (w 0)) (M (w 1)) ≠ 0 := by
    have hh : det (M (w 0)) (M (w 1)) =
        (M (w 0)).1 * (M (w 1)).1 * (m 1 - m 0) := by
      rw [det,hu 0,hu 1]
      ring
    rw [hh]
    exact mul_ne_zero (mul_ne_zero (he 0) (he 1)) (sub_ne_zero.mpr (hm 1 0 (by decide)))
  have hs : Function.Surjective M := by
    intro x
    obtain ⟨s,t,hx⟩ := PlaneBranch.span hd x
    exact ⟨s • w 0 + t • w 1, by rw [map_add,map_smul,map_smul]; exact hx.symm⟩
  exact ⟨(LinearMap.injective_iff_surjective (f := M.toLinearMap)).mpr hs,hs⟩

end FitsTriple

end FourLines.FiniteRank

end
end SourceFiniteAffine

section SourceFiniteScale

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace Rooted

variable {L a δ : ℝ} {S : Patches L a δ} (B : Rooted S)

def dir (D : S.Data) (l : B.Carrier) : Vec := (mesh L a)⁻¹ • B.velocity D l

variable {B} {D : S.Data} {G : Schedule D.tests} {A : Anchor B G}
    {q : ℕ → Index} {T : ℕ → ℕ}

namespace Anchor

theorem projection (A : Anchor B G) (l : B.Carrier) :
    2 ≤ (B.dir D l).1 + B.slope l * (B.dir D l).2 := by
  have hh : sep L a ≤ B.wx D l + B.slope l * B.wy D l :=
    A.route.velocity_projection A.rich.good l
  simp only [dir,velocity,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [mul_left_comm (B.slope l),← mul_add, le_inv_mul_iff₀ (mesh_pos S)]
  unfold mesh
  linarith only [hh]

theorem projection_pos (A : Anchor B G) (i : Fin 4) : 0 < (A.w i).1 + A.m i * (A.w i).2 :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (A.projection (B.atRole A.p i))

def targetNode (A : Anchor B G) (q : Index) (T : ℕ) :=
  B.nearest (indexReal q + (T : ℝ) • A.w 0)

theorem Prepared.target_limit (h : A.Prepared q T) :
    Tendsto (fun n => B.scaled (q n) (T n) (A.targetNode (q n) (T n))) U (𝓝 (A.w 0)) := by
  obtain ⟨Z⟩ := h.sample_at (A.w 0)
  apply tendsto_of_l1
  intro ε hε
  have hh := tendsto_l1 (Z.atTarget.sub_const (A.w 0))
  rw [sub_self,l1_zero] at hh
  filter_upwards [h.positive, (tendsto_order.mp hh).2 ε hε] with n hn hk
  apply le_trans _ hk.le
  let t := (T n : ℝ)
  let y := indexReal (q n) + t • A.w 0
  have he (p : B.Node) : B.scaled (q n) t p - A.w 0 = t⁻¹ • (B.cellPoint p - y) := by
    unfold scaled y
    rw [← sub_sub,smul_sub _ _ (t • _),inv_smul_smul₀ (show t ≠ 0 from hn.ne')]
  rw [he,he,l1_scale,l1_scale]
  exact mul_le_mul_of_nonneg_left (B.nearest_le _ _) (abs_nonneg _)

end Anchor

namespace Drawing

variable (Y : B.Drawing)

theorem linear_view (h : A.Prepared q T) :
    ∃ M : Vec →L[ℝ] Vec, FitsTriple M A.w A.m ∧ (∀ i, 0 < (M (A.w i)).1) ∧
      ∀ {p : ℕ → B.Node} {x : Vec}, Tendsto (fun n => B.scaled (q n) (T n) (p n)) U (𝓝 x) →
        Tendsto (fun n => Y.std (q n) (T n) (p n)) U (𝓝 (M x)) := by
  have hd := Y.plane h
  obtain ⟨M,hm,hM⟩ := hd.linear
  refine ⟨M,hm,?_,?_⟩
  · intro i
    have hn : (M (A.w i)).1 ≠ 0 := by
      intro he
      obtain ⟨x,u,hu,hn⟩ := hd.nonzero
      exact hn ((hM hu).symm.trans (hm.vanish hd.independent hd.distinct he x))
    obtain ⟨u,hu⟩ := hd.full (A.w i)
    have hh := hd.mono hd.origin hu
    rw [← hM hu,sub_zero,sub_zero,dot,hm i,mul_left_comm _ (A.m i),← mul_assoc,← add_mul] at hh
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right hh (A.projection_pos i)) hn.symm
  · intro p x hx
    obtain ⟨u,hu⟩ := Y.std_limit h hx
    rw [hM (show Y.Relation q T x u from ⟨p,hx,hu⟩)]
    exact hu

structure Chart (A : Anchor B G) where
  map : Vec ≃L[ℝ] Vec
  fits : FitsTriple map.toContinuousLinearMap A.w A.m
  unit : (map (A.w 0)).1 = 1

theorem chart (A : Anchor B G) (Y : B.Drawing) : Nonempty (Chart A) := by
  obtain ⟨M,hm,hp,_⟩ := Y.linear_view A.standard
  let s := (M (A.w 0)).1
  let N := s⁻¹ • M
  have hN : FitsTriple N A.w A.m := hm.scale _
  have hs : 0 < s := hp 0
  have hh (i : Fin 4) : (N (A.w i)).1 = s⁻¹ * (M (A.w i)).1 := rfl
  have hne (i : Fin 4) : (N (A.w i)).1 ≠ 0 := by rw [hh]; exact (mul_pos (inv_pos.mpr hs) (hp i)).ne'
  have hb : Function.Bijective N.toLinearMap := hN.bijective (fun _ _ h => A.m_ne h) hne
  let C := (LinearEquiv.ofBijective N.toLinearMap hb).toContinuousLinearEquiv
  exact ⟨C,hN,(hh 0).trans (inv_mul_cancel₀ hs.ne')⟩

variable (C : Chart A)

def scale (Y : B.Drawing) (A : Anchor B G) (q : Index) (T : ℕ) : ℝ :=
  (Y.X (A.targetNode q T) - Y.origin q).1

def actual (Y : B.Drawing) (A : Anchor B G) (q : Index) (T : ℕ) (p : B.Node) : Vec :=
  Y.view q (Y.scale A q T) p

theorem standard_ratio (A : Anchor B G) (q : Index) (T : ℕ) :
    (Y.std q T (A.targetNode q T)).1 = Y.scale A q T / Y.extent q T := by
  rw [std,view,Prod.smul_fst,smul_eq_mul,inv_mul_eq_div]
  rfl

theorem normalized (h : A.Prepared q T) :
    ∃ s : ℝ, 0 < s ∧ Tendsto (fun n => Y.scale A (q n) (T n) /
        Y.extent (q n) (T n)) U (𝓝 s) ∧
      ∀ {p : ℕ → B.Node} {x : Vec}, Tendsto (fun n => B.scaled (q n) (T n) (p n)) U (𝓝 x) →
        Tendsto (fun n => Y.std (q n) (T n) (p n)) U (𝓝 (s • C.map x)) := by
  obtain ⟨M,hm,hp,hM⟩ := Y.linear_view h
  let s := (M (A.w 0)).1
  refine ⟨s,hp 0,?_,?_⟩
  · simpa only [Y.standard_ratio] using (hM h.target_limit).fst_nhds
  · have hh : M = s • C.map.toContinuousLinearMap := by
      apply hm.agree (C.fits.scale s) (fun _ _ h => A.w_det h) (fun _ _ h => A.m_ne h)
        (i := 0)
      change s = s * (C.map (A.w 0)).1
      rw [C.unit,mul_one]
    intro p x hx
    have hu := hM hx
    rw [hh] at hu
    exact hu

theorem scale_pos (h : A.Prepared q T) : ∀ᶠ n in U, 0 < Y.scale A (q n) (T n) := by
  obtain ⟨C⟩ := Y.chart A
  obtain ⟨s,hs,hh,_⟩ := Y.normalized C h
  filter_upwards [Y.positive h,(tendsto_order.mp hh).1 0 hs] with n hn hk
  rwa [lt_div_iff₀ hn,zero_mul] at hk

theorem actual_limit (h : A.Prepared q T) {p : ℕ → B.Node} {x : Vec}
    (hx : Tendsto (fun n => B.scaled (q n) (T n) (p n)) U (𝓝 x)) :
    Tendsto (fun n => Y.actual A (q n) (T n) (p n)) U (𝓝 (C.map x)) := by
  obtain ⟨s,hs,hh,hM⟩ := Y.normalized C h
  have he := (hh.inv₀ hs.ne').smul (hM hx)
  rw [inv_smul_smul₀ hs.ne'] at he
  apply he.congr'
  filter_upwards [Y.positive h] with n hn
  unfold std view actual
  rw [inv_div, smul_smul, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hn.ne', one_mul]
  rfl

end Drawing

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteScale

section SourceFiniteConverse

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

theorem unique_test {a x : Vec} {b : ℝ} (C : Vec ≃L[ℝ] Vec)
    (h : ∀ e : Vec, 0 ≤ dot e (b • (x + C e) - a)) :
    a = b • x := by
  let v := a - b • x
  have hh : 0 ≤ dot v (b • (x + C 0) - a) := by
    have hid : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hl : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
      simpa using hid.smul (tendsto_const_nhds (x := v))
    apply ge_of_tendsto (tendsto_dot (tendsto_const_nhds (x := v))
      (((C.continuous.tendsto 0 |>.comp hl).const_add x |>.const_smul b).sub_const a))
    have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    filter_upwards [ht] with t hp
    have hm := h (t • v)
    rw [dot_left_scale] at hm
    exact nonneg_of_mul_nonneg_right hm hp
  rw [map_zero,add_zero,← neg_sub a (b • x)] at hh
  change 0 ≤ dot v (-v) at hh
  by_contra he
  have hp := dot_self_pos (show v ≠ 0 from sub_ne_zero.mpr he)
  simp only [dot,Prod.fst_neg,Prod.snd_neg,mul_neg] at hh hp
  linarith only [hh,hp]

theorem tested_limit {u : ℕ → Vec} {x : Vec} (C : Vec ≃L[ℝ] Vec)
    (h : ∀ e : Vec, ∃ d f : ℕ → Vec, Tendsto d U (𝓝 e) ∧ Tendsto f U (𝓝 (x + C e)) ∧
      ∀ᶠ n in U, 0 ≤ dot (d n) (f n - u n)) :
    Tendsto u U (𝓝 x) := by
  let c := fun n => (1+l1 (u n))⁻¹
  let v := fun n => c n • u n
  have hc (n) : 0 < c n := inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos (l1_nonneg _))
  have he (n) : l1 (v n) + c n = 1 := by
    unfold v
    rw [l1_scale,abs_of_pos (hc n),add_comm,mul_comm]
    unfold c
    have hh := l1_nonneg (u n)
    field_simp
  have hb : Tendsto c U (𝓝 (limit c)) := by
    apply limit_nonneg (M := 1) (fun n => (hc n).le)
    intro n
    linarith only [he n,l1_nonneg (v n)]
  have ha : Tendsto v U (𝓝 (limit v)) := by
    apply vec_limit (K := 1)
    exact .of_forall fun n => by linarith only [he n,hc n]
  have hx : limit v = limit c • x := by
    apply unique_test C
    intro e
    obtain ⟨d,f,hd,hf,hh⟩ := h e
    apply ge_of_tendsto (tendsto_dot hd ((hb.smul hf).sub ha))
    filter_upwards [hh] with n hn
    unfold v
    rw [← smul_sub,dot_right_scale]
    exact mul_nonneg (hc n).le hn
  have hn : limit c ≠ 0 := by
    have hh : l1 (limit v) + limit c = 1 :=
      tendsto_nhds_unique_of_eventuallyEq ((tendsto_l1 ha).add hb)
        tendsto_const_nhds (.of_forall he)
    intro hz
    rw [hx,hz,zero_smul,l1_zero,add_zero] at hh
    exact zero_ne_one hh
  have hu := (hb.inv₀ hn).smul ha
  rw [hx,inv_smul_smul₀ hn] at hu
  exact hu.congr' (.of_forall fun n => inv_smul_smul₀ (hc n).ne' _)

namespace Rooted.Drawing

variable {L a δ : ℝ} {S : Patches L a δ} {B : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {A : Anchor B G}
    {q : ℕ → Index} {T : ℕ → ℕ} (Y : B.Drawing) (C : Chart A)

def Ordered (Y : B.Drawing) (A : Anchor B G) (q : Index) (T : ℕ) (u x : Vec) : Prop :=
  ∀ p : B.Node, 0 ≤ dot (Y.actual A q T p - x) (B.scaled q T p - u)

theorem ordered_node (A : Anchor B G) (q : Index) {T : ℕ}
    (ht : 0 < (T : ℝ)) (hs : 0 < Y.scale A q T) (p : B.Node) :
    Y.Ordered A q T (B.scaled q T p) (Y.actual A q T p) := by
  intro z
  have hm := Y.view_monotone q ht hs p z
  unfold actual
  simpa only [dot, mul_comm] using hm

theorem converse (h : A.Prepared q T) {u x : ℕ → Vec} {y : Vec}
    (hx : Tendsto x U (𝓝 y))
    (hu : ∀ᶠ n in U, Y.Ordered A (q n) (T n) (u n) (x n)) :
    Tendsto u U (𝓝 (C.map.symm y)) := by
  apply tested_limit C.map.symm
  intro e
  obtain ⟨Z⟩ := h.sample_at (C.map.symm y + C.map.symm e)
  have he := (Y.actual_limit C h Z.atTarget).sub hx
  rw [map_add,ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply,
    (add_sub_cancel_left)] at he
  exact ⟨_,_,he,Z.atTarget,hu.mono fun n hn => hn (Z.node n)⟩

theorem from_actual (h : A.Prepared q T) {p : ℕ → B.Node} {y : Vec}
    (hy : Tendsto (fun n => Y.actual A (q n) (T n) (p n)) U (𝓝 y)) :
    Tendsto (fun n => B.scaled (q n) (T n) (p n)) U (𝓝 (C.map.symm y)) :=
  Y.converse C h hy ((h.positive.and (Y.scale_pos h)).mono fun n hn =>
    Y.ordered_node A (q n) hn.1 hn.2 (p n))

end Rooted.Drawing

end FourLines.FiniteRank

end
end SourceFiniteConverse

section SourceFiniteDilation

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

theorem scale_ratio (h : A.Prepared q T) (t : ℕ) (ht : 0 < t) :
    Tendsto (fun n => Y.scale A (q n) (t*T n) / Y.scale A (q n) (T n)) U (𝓝 (t:ℝ)) := by
  obtain ⟨C⟩ := Y.chart A
  have hh := h.larger (T' := fun n => t * T n)
    (.of_forall fun _ => Nat.le_mul_of_pos_left _ ht)
  let p := fun n => A.targetNode (q n) (t*T n)
  have he : Tendsto (fun n => B.scaled (q n) (T n) (p n)) U (𝓝 ((t : ℝ) • A.w 0)) := by
    apply (hh.target_limit.const_smul (t : ℝ)).congr'
    exact .of_forall fun n => by
      dsimp only [scaled]
      rw [Nat.cast_mul,smul_smul,mul_inv,mul_inv_cancel_left₀ (by positivity : (t:ℝ) ≠ 0)]
  have hl := (Y.actual_limit C h he).fst_nhds
  rw [map_smul,Prod.smul_fst,smul_eq_mul,C.unit,mul_one] at hl
  apply hl.congr'
  exact .of_forall fun n => by
    dsimp only [actual,view,Prod.smul_fst,smul_eq_mul]
    rw [inv_mul_eq_div]
    rfl

theorem linear_scale (A : Anchor B G) (t : ℕ) (ht : 0 < t) :
    Tendsto (fun n => Y.scale A (0,0) (t*n) / Y.scale A (0,0) n) atTop (𝓝 (t:ℝ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  apply A.global (fun q n => dist (Y.scale A q (t*n) / Y.scale A q n) (t:ℝ) < ε)
  exact fun q T h => Metric.tendsto_nhds.mp (Y.scale_ratio h t ht) _ hε

theorem fixed_rank (B : Rooted S) (p : B.Node) :
    Tendsto (fun n : ℕ => B.scaled (0,0) n p) U (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) U (𝓝 0) :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).mono_left U_le).inv_tendsto_atTop
  simpa only [zero_smul,scaled] using hh.smul_const (B.cellPoint p - indexReal (0,0))

theorem inv_scale (A : Anchor B G) :
    Tendsto (fun n => (Y.scale A (0,0) n)⁻¹) U (𝓝 0) := by
  obtain ⟨C⟩ := Y.chart A
  obtain ⟨p,hp⟩ := Y.nonzero
  have hh := tendsto_l1 (Y.actual_limit C A.standard (fixed_rank B p))
  rw [map_zero,l1_zero] at hh
  have hl := hh.div_const (l1 (Y.X p))
  rw [zero_div] at hl
  apply hl.congr'
  filter_upwards [Y.scale_pos A.standard] with n hn
  change 0 < Y.scale A (0,0) n at hn
  change l1 (Y.actual A (0,0) n p) / l1 (Y.X p) = _
  rw [actual,view,Y.origin_zero,sub_zero,l1_scale,abs_of_pos (inv_pos.mpr hn),
    mul_div_cancel_right₀ _ (l1_pos hp).ne']

theorem bounded_zero (A : Anchor B G) {p : ℕ → B.Node} {K : ℝ}
    (h : ∀ᶠ n in U, l1 (Y.X (p n)) ≤ K) :
    Tendsto (fun n => Y.actual A (0,0) n (p n)) U (𝓝 0) := by
  have he := (Y.inv_scale A).abs.mul_const K
  rw [abs_zero,zero_mul] at he
  apply tendsto_of_l1
  intro ε hε
  filter_upwards [h,(tendsto_order.mp he).2 _ hε] with n hn hk
  rw [sub_zero,actual,view,Y.origin_zero,sub_zero,l1_scale]
  exact (mul_le_mul_of_nonneg_left hn (abs_nonneg _)).trans hk.le

include C in
theorem proper (K : ℝ) : {p | l1 (Y.X p) ≤ K}.Finite := by
  by_contra he
  have hh (n : ℕ) : ∃ p, l1 (Y.X p) ≤ K ∧ (n:ℝ) < B.radius (0,0) p := by
    by_contra! h
    exact he ((B.finite_radius (0,0) n).subset fun x hx => h _ hx)
  choose p hp hu using hh
  have hl := tendsto_rad (Y.from_actual C A.standard (p := p) (y := 0)
    (Y.bounded_zero A (.of_forall hp)))
  rw [map_zero,rad_zero] at hl
  obtain ⟨n,hn,hh⟩ := (A.standard.positive.and ((tendsto_order.mp hl).2 _ one_pos)).exists
  change 0 < (n : ℝ) at hn
  change rad (B.scaled (0,0) n (p n)) < 1 at hh
  rw [B.scaled_rad _ hn,div_lt_one hn] at hh
  exact (hu n).not_ge hh.le

include C in
theorem nearest_exists (x : Vec) : ∃ p, ∀ z, rad (Y.X p - x) ≤ rad (Y.X z - x) := by
  let f := fun p => rad (Y.X p - x)
  have hf (t : ℝ) : {p | f p ≤ t}.Finite := by
    apply (Y.proper C (2*t+l1 x)).subset
    intro p hp
    have hh := l1_add (Y.X p - x) x
    rw [sub_add_cancel] at hh
    exact hh.trans (add_le_add_left ((l1_le_rad _).trans (mul_le_mul_of_nonneg_left hp
      (by norm_num : (0:ℝ) ≤ 2))) _)
  obtain ⟨p,_,he⟩ := least_cost f hf (fun _ => True) ⟨B.center,trivial⟩
  exact ⟨p,fun z => he z trivial⟩

end Drawing

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteDilation

section SourceFiniteAssign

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

def scaledPoint (Y : B.Drawing) (A : Anchor B G) (q : Index) (T : ℕ) (u : Vec) : Vec :=
  (Y.scale A q T)⁻¹ • (u - Y.origin q)

def Near (p : B.Node) (u : Vec) : Prop := ∀ z, rad (Y.X p - u) ≤ rad (Y.X z - u)

theorem near_self (p : B.Node) : Y.Near p (Y.X p) := by
  intro z
  rw [sub_self,rad_zero]
  exact rad_nonneg _

def assignPoint (u : Vec) : B.Node := (Y.nearest_exists C u).choose

theorem assigned_near (u : Vec) : Y.Near (Y.assignPoint C u) u :=
  (Y.nearest_exists C u).choose_spec

variable {Y}

theorem Near.normalized {u : Vec} {p : B.Node} (h : Y.Near p u)
    (A : Anchor B G) (q : Index) (T : ℕ) (z : B.Node) :
    rad (Y.actual A q T p - Y.scaledPoint A q T u) ≤
      rad (Y.actual A q T z - Y.scaledPoint A q T u) := by
  simp only [actual,view,scaledPoint,← smul_sub,sub_sub_sub_cancel_right,rad_scale]
  exact mul_le_mul_of_nonneg_left (h z) (abs_nonneg _)

theorem near_dot {x y u : Vec} (h : rad (x-u) ≤ rad (y-u)) :
    0 ≤ dot (y-x) (y-u) := by
  have he : 2*dot (y-x) (y-u) = rad (y-u)^2 - rad (x-u)^2 + dot (y-x) (y-x) := by
    rw [rad_sq,rad_sq]
    simp [dot]
    ring
  nlinarith only [he,h,rad_nonneg (x-u),dot_self_nonneg (y-x)]

variable (Y) {p : ℕ → B.Node} {u : ℕ → Vec} {y : Vec}

theorem near_limit (h : A.Prepared q T) (hu : ∀ᶠ n in U, Y.Near (p n) (u n))
    (hl : Tendsto (fun n => Y.scaledPoint A (q n) (T n) (u n)) U (𝓝 y)) :
    Tendsto (fun n => Y.actual A (q n) (T n) (p n)) U (𝓝 y) := by
  obtain ⟨C⟩ := Y.chart A
  obtain ⟨Z⟩ := h.sample_at (C.map.symm y)
  have he := Y.actual_limit C h Z.atTarget
  rw [ContinuousLinearEquiv.apply_symm_apply] at he
  let V := fun n => Y.scaledPoint A (q n) (T n) (u n)
  let W := fun n => Y.actual A (q n) (T n)
  have hz : Tendsto (fun n => 2 * rad (W n (Z.node n) - V n) + l1 (V n - y)) U (𝓝 0) := by
    simpa only [sub_self,rad_zero,l1_zero,mul_zero,zero_add] using
      ((tendsto_rad (he.sub hl)).const_mul 2).add (tendsto_l1 (hl.sub_const y))
  apply tendsto_of_l1
  intro ε hε
  filter_upwards [hu,(tendsto_order.mp hz).2 _ hε] with n hn hk
  apply le_trans (l1_triangle _ (V n) _) (le_trans _ hk.le)
  exact add_le_add_left ((l1_le_rad _).trans (mul_le_mul_of_nonneg_left
    (hn.normalized A (q n) (T n) (Z.node n)) (by norm_num))) _

theorem from_near (h : A.Prepared q T) (hu : ∀ᶠ n in U, Y.Near (p n) (u n))
    (hl : Tendsto (fun n => Y.actual A (q n) (T n) (p n)) U (𝓝 y)) :
    Tendsto (fun n => Y.scaledPoint A (q n) (T n) (u n)) U (𝓝 y) := by
  obtain ⟨C⟩ := Y.chart A
  apply tested_limit (ContinuousLinearEquiv.refl ℝ Vec)
  intro e
  obtain ⟨Z⟩ := h.sample_at (C.map.symm (y+e))
  have he := Y.actual_limit C h Z.atTarget
  rw [ContinuousLinearEquiv.apply_symm_apply] at he
  have hh := he.sub hl
  rw [add_sub_cancel_left] at hh
  exact ⟨_,_,hh,he,hu.mono fun n hn => near_dot (hn.normalized A (q n) (T n) (Z.node n))⟩

theorem rank_box {K : ℕ} (h : A.Prepared q T)
    (hp : ∀ᶠ n in U, (p n).val ∈ box (q n) (K*T n)) :
    ∃ x, Tendsto (fun n => B.scaled (q n) (T n) (p n)) U (𝓝 x) := by
  refine ⟨_, vec_limit (K := 2*K + 1) ?_⟩
  filter_upwards [h.positive, hp, (tendsto_order.mp h.mesh_small).2 _ one_pos] with n ht hn hk
  let v := (T n : ℝ)⁻¹ • indexReal ((p n).val - q n)
  have he : l1 (B.scaled (q n) (T n) (p n) - v) ≤ 1 :=
    (B.scaled_error _ ht _).trans hk.le
  have hh := l1_add (B.scaled (q n) (T n) (p n) - v) v
  rw [sub_add_cancel,add_comm] at hh
  apply hh.trans (add_le_add _ he)
  unfold v
  rw [l1_scale,abs_of_pos (inv_pos.mpr ht),inv_mul_eq_div,indexReal_sub,div_le_iff₀ ht]
  simpa only [Nat.cast_mul,mul_assoc] using index_bound hn

theorem index_limit (h : A.Prepared q T)
    (hp : Tendsto (fun n => B.scaled (q n) (T n) (p n)) U (𝓝 y)) :
    Tendsto (fun n => (T n : ℝ)⁻¹ • C.map (indexReal ((p n).val-q n))) U (𝓝 (C.map y)) := by
  have he : Tendsto (fun n => B.scaled (q n) (T n) (p n) -
      (T n : ℝ)⁻¹ • indexReal ((p n).val-q n)) U (𝓝 0) := by
    apply tendsto_of_l1
    intro ε hε
    filter_upwards [h.positive,(tendsto_order.mp h.mesh_small).2 _ hε] with n hn ht
    rw [sub_zero]
    exact (B.scaled_error _ hn _).trans ht.le
  have hh := (C.map.continuous.tendsto (y-0)).comp (hp.sub he)
  simpa only [Function.comp_def,sub_sub_cancel,sub_zero,map_smul] using hh

end Drawing

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteAssign

section SourceFiniteAccurate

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

theorem compare (h : A.Prepared q T) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in U, ∀ (p : B.Node) (x : Vec), Y.Near p x →
      p.val ∈ box (q n) (K*T n) ∨ l1 (Y.scaledPoint A (q n) (T n) x) ≤ K →
      l1 (Y.scaledPoint A (q n) (T n) x -
        (T n : ℝ)⁻¹ • C.map (indexReal (p.val-q n))) ≤ ε := by
  by_contra he
  let Z := fun n (z : B.Node × Vec) => Y.Near z.1 z.2 ∧
    (z.1.val ∈ box (q n) (K*T n) ∨ l1 (Y.scaledPoint A (q n) (T n) z.2) ≤ K) ∧
      ¬ l1 (Y.scaledPoint A (q n) (T n) z.2 -
        (T n : ℝ)⁻¹ • C.map (indexReal (z.1.val-q n))) ≤ ε
  let p := fun n => (Classical.epsilon (Z n)).1
  let u := fun n => (Classical.epsilon (Z n)).2
  have hh : ∀ᶠ n in U, Z n (p n,u n) := by
    filter_upwards [Ultrafilter.eventually_not.mpr he] with n hn
    push Not at hn
    obtain ⟨p,x,hp,hx,hz⟩ := hn
    exact Classical.epsilon_spec (p := Z n) ⟨(p,x),hp,hx,hz.not_ge⟩
  have hu : ∀ᶠ n in U, Y.Near (p n) (u n) := hh.mono fun _ hn => hn.1
  have hv : ∃ y,
      Tendsto (fun n => Y.scaledPoint A (q n) (T n) (u n)) U (𝓝 y) ∧
      Tendsto (fun n => B.scaled (q n) (T n) (p n)) U (𝓝 (C.map.symm y)) := by
    rcases Ultrafilter.eventually_or.mp (hh.mono fun _ hn => hn.2.1) with hk | hk
    · obtain ⟨x,hx⟩ := rank_box h (p := p) hk
      refine ⟨_,Y.from_near h hu (Y.actual_limit C h hx),?_⟩
      rwa [ContinuousLinearEquiv.symm_apply_apply]
    · have he := vec_limit (x := fun n => Y.scaledPoint A (q n) (T n) (u n)) hk
      exact ⟨_,he,Y.from_actual C h (Y.near_limit h hu he)⟩
  obtain ⟨y,hy,hv⟩ := hv
  have hs := tendsto_l1 (hy.sub (index_limit C h hv))
  rw [ContinuousLinearEquiv.apply_symm_apply,sub_self,l1_zero] at hs
  obtain ⟨n,hn,hk⟩ := (hh.and ((tendsto_order.mp hs).2 _ hε)).exists
  exact hn.2.2 hk.le

def hit (i j : B.Carrier) : Vec :=
  let x := (Y.offset j - Y.offset i)/(B.slope i - B.slope j)
  (x,B.slope i*x+Y.offset i)

def physical : B.Physical D where
  good := A.rich.good
  A := C.map
  X := Y.X
  offset := Y.offset
  blowup := Y.blowup
  incident := Y.incident
  origin := Y.origin
  scale := Y.scale A
  assign i j := (Y.assignPoint C (Y.hit i j)).val

theorem prepared_accurate (h : A.Prepared q T) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in U, (Y.physical C).Accurate (q n) (T n) K ε := by
  filter_upwards [Y.scale_pos h,Y.compare C h K hε] with n hs he
  exact ⟨hs, fun p => he p _ (Y.near_self p),
    fun i j _ => he _ _ (Y.assigned_near C (Y.hit i j))⟩

theorem global_accurate (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (Y.physical C).Accurate (0,0) n K ε :=
  A.global (fun q n => (Y.physical C).Accurate q n K ε)
    fun _ _ h => Y.prepared_accurate C h K hε

theorem typical_accurate (J K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in typical J, (Y.physical C).Accurate t.2.2 t.1 K ε :=
  A.localCenters (fun q n => (Y.physical C).Accurate q n K ε)
    (fun _ _ h => Y.prepared_accurate C h K hε) J

end Drawing

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteAccurate

section SourceFiniteGeometry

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

theorem route_limit (A : Anchor B G) (l : B.Carrier) :
    Tendsto (fun n : ℕ => B.scaled (0,0) n (A.route.point (B.rep l) n)) U
      (𝓝 (B.dir D l)) := by
  let i := B.rep l
  have hh := (A.route.motionPlus A.rich.good (B.rep l)).mono_left U_le
  rw [B.carrier_rep] at hh
  have hu := (fixed_rank B i.1).add (hh.const_smul (mesh L a)⁻¹)
  rw [zero_add] at hu
  apply hu.congr'
  filter_upwards with n
  ext <;> simp only [scaled,cellPoint,i,Routing.slopeAt,Routing.atStep,Prod.smul_fst,
    Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,smul_eq_mul,Int.cast_natCast]
    <;> ring

include Y in
theorem limit_mono (x : Vec) : 0 ≤ dot x (C.map x) := by
  have h := A.standard
  obtain ⟨Z⟩ := h.sample_at x
  have hs := Y.actual_limit C h Z.atTarget
  have hb := Y.actual_limit C h h.base_limit
  have he := tendsto_dot (Z.atTarget.sub h.base_limit) (hs.sub hb)
  rw [sub_zero,map_zero,sub_zero] at he
  apply ge_of_tendsto he
  filter_upwards [h.positive,Y.scale_pos h] with n hn hn'
  exact Y.view_monotone _ hn hn' _ _

theorem motion_slope (l : B.Carrier) :
    ((Y.physical C).tangent l).2 = B.slope l * ((Y.physical C).tangent l).1 := by
  let i := B.rep l
  have h := A.standard
  have hx := Y.actual_limit C h (route_limit A l)
  have hy := Y.actual_limit C h (fixed_rank B i.1)
  have hh := hx.sub hy
  rw [map_zero,sub_zero] at hh
  apply tendsto_nhds_unique_of_eventuallyEq hh.snd_nhds (hh.fst_nhds.const_mul (B.slope l))
  filter_upwards with n
  have hl := (A.route.point_label i n).symm
  have he := Y.view_incident (0,0) (Y.scale A (0,0) n) (p := i.1)
    (z := A.route.point i n) (i := i.2) (j := i.2) hl
  change B.atRole i.1 i.2 = _ at hl
  have hp : B.atRole i.1 i.2 = l := B.carrier_rep l
  rw [hp] at he
  exact he

theorem speed_pos (l : B.Carrier) : 0 < (Y.physical C).speed l := by
  let u := B.dir D l
  let s := (Y.physical C).speed l
  have hh : (C.map u).2 = B.slope l * s := Y.motion_slope C l
  have hv := Y.limit_mono C u
  rw [dot,hh,show (C.map u).1 = s from rfl,mul_left_comm _ (B.slope l),← mul_assoc,← add_mul] at hv
  have hp : 2 ≤ u.1 + B.slope l * u.2 := A.projection l
  have hs : 0 ≤ s := nonneg_of_mul_nonneg_right hv (by linarith only [hp])
  apply hs.lt_of_ne
  intro he
  have hu : u = 0 := by
    apply C.map.injective
    rw [map_zero]
    exact Prod.ext he.symm (by rw [hh,← he,mul_zero]; rfl)
  rw [hu] at hp
  norm_num at hp

theorem op_bound (F : Vec ≃L[ℝ] Vec) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, l1 (F x) ≤ C*l1 x := by
  let N := ‖F.toContinuousLinearMap‖
  have hn : 0 ≤ N := norm_nonneg _
  refine ⟨2*(N+1),by positivity,fun x => ?_⟩
  apply le_trans (l1_le_norm _)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (F.toContinuousLinearMap.le_opNorm x).trans
    (mul_le_mul (le_add_of_nonneg_right zero_le_one) (norm_le_l1 x) (norm_nonneg _) (by positivity))

theorem speed_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ l, c ≤ (Y.physical C).speed l := by
  obtain ⟨M,hM,hm⟩ := op_bound C.map.symm
  have hL := (S.patch 0).L_pos
  refine ⟨2/((1+L)*(M*(1+L))),by positivity,fun l => ?_⟩
  let u := B.dir D l
  let s := (Y.physical C).speed l
  have hs : 0 < s := Y.speed_pos C l
  have ht : l1 (C.map u) ≤ (1+L)*s := by
    have hh : (C.map u).2 = B.slope l * s := Y.motion_slope C l
    have hx : (C.map u).1 = s := rfl
    rw [l1,hh,hx,abs_mul,abs_of_pos hs,add_mul,one_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (B.slope_bound _) hs.le) _
  have hu : 2 ≤ (1+L)*l1 u := by
    have hp : 2 ≤ dot (1,B.slope l) u := by
      simpa only [dot,one_mul] using A.projection l
    apply le_trans hp ((le_abs_self _).trans ((dot_bound _ _).trans _))
    apply mul_le_mul_of_nonneg_right _ (l1_nonneg _)
    rw [l1,abs_one]
    exact add_le_add_right (B.slope_bound l) _
  have hi := hm (C.map u)
  rw [ContinuousLinearEquiv.symm_apply_apply] at hi
  rw [div_le_iff₀ (by positivity),mul_comm,mul_assoc,mul_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_left
    (hi.trans (mul_le_mul_of_nonneg_left ht hM.le)) (by positivity))

theorem speed_upper :
    ∃ c : ℝ, 0 < c ∧ ∀ l, B.live D l → (Y.physical C).speed l ≤ c := by
  obtain ⟨M,hM,hm⟩ := op_bound C.map
  have he := mesh_pos S
  have hp := S.threshold_pos
  refine ⟨M*((mesh L a)⁻¹ * (1/Patches.threshold L δ)),by positivity,fun l hl => ?_⟩
  apply le_trans (le_abs_self _) ((l1_x (C.map (B.dir D l))).trans ((hm _).trans _))
  apply mul_le_mul_of_nonneg_left _ hM.le
  rw [dir,l1_scale,abs_of_pos (inv_pos.mpr he)]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr he).le
  change |B.wx D l| + |B.wy D l| ≤ _
  linarith only [A.rich.good.live_bound hl]

theorem geometry : (Y.physical C).Geometry :=
  ⟨Y.origin_zero,Y.speed_pos C,fun l => Prod.ext rfl (Y.motion_slope C l),
    Y.speed_lower C,Y.speed_upper C,Y.linear_scale A,fun K _ hε => Y.global_accurate C K hε⟩

end Drawing

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteGeometry

section SourceFiniteFence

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

def Fence (Y : B.Drawing) (A : Anchor B G) (q : Index) (T : ℕ) : Prop :=
  ∀ p : B.Node, p.val = q → ∀ (u : Vec) (b : ℝ), l1 u = 1 → |b| ≤ 1 →
    ¬ ∀ z : B.Node, 0 ≤ dot (Y.actual A q T z - Y.actual A q T p) (b • B.scaled q T z - u)

theorem at_center (h : A.Prepared q T) {p : ℕ → B.Node}
    (hp : ∀ᶠ n in U, (p n).val = q n) :
    Tendsto (fun n => B.scaled (q n) (T n) (p n)) U (𝓝 0) := by
  apply tendsto_of_l1
  intro ε hε
  filter_upwards [h.positive,hp,(tendsto_order.mp h.mesh_small).2 _ hε] with n ht hn hk
  rw [sub_zero,scaled,← hn,l1_scale,abs_of_pos (inv_pos.mpr ht),inv_mul_eq_div]
  exact (div_le_div_of_nonneg_right (B.cell_error _) ht.le).trans hk.le

theorem prepared_fence (h : A.Prepared q T) : ∀ᶠ n in U, Y.Fence A (q n) (T n) := by
  obtain ⟨C⟩ := Y.chart A
  by_contra he
  let E := fun n (v : B.Node × Vec × ℝ) => v.1.val = q n ∧ l1 v.2.1 = 1 ∧ |v.2.2| ≤ 1 ∧
    ∀ z : B.Node, 0 ≤ dot (Y.actual A (q n) (T n) z - Y.actual A (q n) (T n) v.1)
      (v.2.2 • B.scaled (q n) (T n) z - v.2.1)
  let v := fun n => Classical.epsilon (E n)
  let p := fun n => (v n).1
  let u := fun n => (v n).2.1
  let b := fun n => (v n).2.2
  have hh : ∀ᶠ n in U, E n (v n) := by
    filter_upwards [Ultrafilter.eventually_not.mpr he] with n hn
    unfold Fence at hn
    push Not at hn
    obtain ⟨p,hp,u,b,hu,hb,hv⟩ := hn
    exact Classical.epsilon_spec (p := E n) ⟨(p,u,b),hp,hu,hb,hv⟩
  have hp := Y.actual_limit C h (at_center (p := p) h (hh.mono fun _ hn => hn.1))
  rw [map_zero] at hp
  have hu := vec_limit (x := u) (hh.mono fun _ hn => hn.2.1.le)
  have hb := limit_bounded (f := b) (hh.mono fun _ hn => hn.2.2.1)
  have hz : limit u = limit b • (0 : Vec) := by
    apply unique_test C.map.symm
    intro e
    rw [zero_add]
    obtain ⟨Z⟩ := h.sample_at (C.map.symm e)
    have he := (Y.actual_limit C h Z.atTarget).sub hp
    rw [ContinuousLinearEquiv.apply_symm_apply,sub_zero] at he
    apply ge_of_tendsto (tendsto_dot he ((hb.smul Z.atTarget).sub hu))
    exact hh.mono fun n hn => hn.2.2.2 (Z.node n)
  have hu' : l1 (limit u) = 1 := tendsto_nhds_unique_of_eventuallyEq
    (tendsto_l1 hu) tendsto_const_nhds (hh.mono fun _ hn => hn.2.1)
  rw [hz,smul_zero,l1_zero] at hu'
  exact zero_ne_one hu'

theorem typical_fence (A : Anchor B G) (K : ℕ) :
    ∀ᶠ t in typical K, (0:ℝ) < t.1 ∧ 0 < Y.scale A t.2.2 t.1 ∧ Y.Fence A t.2.2 t.1 :=
  A.localCenters (fun q T => (0:ℝ) < T ∧ 0 < Y.scale A q T ∧ Y.Fence A q T)
    (fun _ _ h => h.positive.and ((Y.scale_pos h).and (Y.prepared_fence h))) K

end Drawing

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteFence

section SourceFiniteTracePoint

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace Rooted

variable {L a δ : ℝ} {S : Patches L a δ} (B : Rooted S)

def evalPoint (l : B.Carrier) (p : B.Node) (n : ℕ) : Vec :=
  (S.patch n).site (B.labelSeq l n) (B.raw p n).1

def evalView (s : ℕ → ℝ) (l : B.Carrier) (p : B.Node) (n : ℕ) : Vec :=
  magnify (B.raw B.center n) (s n) (B.evalPoint l p n)

def evalRank (l : B.Carrier) (p : B.Node) (n : ℕ) : Vec :=
  (S.patch n).rank (B.evalPoint l p n)

theorem eval_scaled (s : ℕ → ℝ) (l : B.Carrier) (p : B.Node) (n : ℕ) :
    B.evalView s l p n = (s n)⁻¹ • (B.evalPoint l p n - B.raw B.center n) := by
  ext <;> simp [evalView,magnify,inv_mul_eq_div]

theorem eval_mono {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (l : B.Carrier) (p z : B.Node) (n : ℕ) :
    0 ≤ dot (B.rawView s z n - B.evalView s l p n) (B.rank z n - B.evalRank l p n) := by
  rw [raw_scaled,eval_scaled,← smul_sub,sub_sub_sub_cancel_right,dot_left_scale]
  apply mul_nonneg (inv_pos.mpr (hs n)).le
  rw [show ∀ x y, dot x y = dot y x from fun x y => by simp only [dot, mul_comm]]
  exact le_trans (mul_nonneg (S.patch n).n_nonneg
    (add_nonneg (sq_nonneg _) (sq_nonneg _))) ((S.patch n).strong (B.evalPoint l p n) _
    ((S.patch n).horiz _ (B.z_mem p n)) ((S.patch n).horiz _ (B.z_mem z n)))

namespace Drawing

variable {B} (Y : B.Drawing)

theorem eval_limit {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (ht : Tendsto s U (𝓝 0))
    (hX : ∀ p, Tendsto (B.rawView s p) U (𝓝 (Y.X p)))
    {p : B.Node} {l : B.Carrier} (h : (Y.X p).2 = B.slope l * (Y.X p).1 + Y.offset l) :
    Tendsto (B.evalView s l p) U (𝓝 (Y.X p)) := by
  let z := (B.rep l).1
  let m := fun n => (S.patch n).slope (B.labelSeq l n) (B.raw z n).1
  have hm : Tendsto m U (𝓝 (B.slope l)) := by
    have hh := B.label_slope (B.rep l).1 (B.rep l).2
    have he : B.atRole (B.rep l).1 (B.rep l).2 = l := B.carrier_rep l
    rw [he] at hh
    exact hh
  let dx := fun n => ((B.raw p n).1 - (B.raw z n).1)/s n
  let dy := fun n => ((B.evalPoint l p n).2 - (B.raw z n).2)/s n
  have hx : Tendsto dx U (𝓝 ((Y.X p).1 - (Y.X z).1)) := by
    simpa only [rawView,magnify,← sub_div,sub_sub_sub_cancel_right] using
      (hX p).fst_nhds.sub (hX z).fst_nhds
  have hb := (ht.const_mul L).mul (hx.pow 2)
  rw [mul_zero,zero_mul] at hb
  have hy : Tendsto dy U (𝓝 (B.slope l * ((Y.X p).1 - (Y.X z).1))) := by
    apply Anchor.close_real (hm.mul hx) hb
    filter_upwards [B.finite_incident (B.incident_rep l)] with n hn
    have hh := (S.patch n).taylor _ (B.label_mem l n)
      (B.raw z n).1 (B.raw p n).1 ((S.patch n).horiz _ (B.z_mem z n))
      ((S.patch n).horiz _ (B.z_mem p n))
    change (S.patch n).graph (B.labelSeq l n) (B.raw z n).1 = (B.raw z n).2 at hn
    rw [hn] at hh
    dsimp only [dy,dx,m,evalPoint,GraphPatch.site]
    rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos (hs n)]
    exact (div_le_div_of_nonneg_right hh (hs n).le).trans (le_of_eq (by
      have hh := hs n
      field_simp))
  have hv := hy.add (hX z).snd_nhds
  have he : B.slope l * ((Y.X p).1 - (Y.X z).1) + (Y.X z).2 = (Y.X p).2 := by
    rw [h,offset]
    unfold z
    ring
  rw [he] at hv
  have hk : Tendsto (fun n => (B.evalView s l p n).2) U (𝓝 (Y.X p).2) := by
    simpa only [dy,rawView,magnify,← add_div,sub_add_sub_cancel,evalView] using hv
  exact (hX p).fst_nhds.prodMk_nhds hk

end Drawing

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteTracePoint
