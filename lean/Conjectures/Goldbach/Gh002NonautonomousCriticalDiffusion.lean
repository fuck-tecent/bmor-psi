import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Ultrafilter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset Filter Topology
noncomputable section

namespace GhDiff

variable {d : ℕ}
abbrev V (d : ℕ) := Fin d → ℝ
def act (A : Fin d → V d) (x : V d) (i : Fin d) := ∑ j, A i j * x j
def dot (x y : V d) := ∑ i, x i * y i
def sq (x : V d) := ∑ i, (x i)^2
def form (A : Fin d → V d) (x : V d) := ∑ i, ∑ j, A i j * x i * x j

structure Graph (A : Fin d → V d) : Prop where
  pos : ∀ i j, 0 ≤ A i j
  sym : ∀ i j, A i j = A j i
  row : ∀ i, (∑ j, A i j) ≤ 4
  conn : ∀ S : Finset (Fin d), S.Nonempty → S ≠ univ →
        ∃ i ∈ S, ∃ j ∉ S, 0 < A i j

structure TopVec (A : Fin d → V d) (r : ℝ) (v : V d) : Prop extends Graph A where
  vp : ∀ i, 0 < v i
  eig : ∀ i, act A v i = r * v i
  unit : sq v = 1
  bound : ∀ w, form A w ≤ r * sq w
  rp : 0 ≤ r
  ru : r ≤ 4

variable {A : Fin d → V d} {r : ℝ} {v : V d}

theorem swap (g : Graph A) (x y : V d) : dot x (act A y) = dot y (act A x) := by
  unfold dot act
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [g.sym j i]; ring

theorem form_dot (A : Fin d → V d) (x : V d) : form A x = dot x (act A x) := by
  unfold form dot act
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem expand (g : Graph A) (x y : V d) (t : ℝ) :
    form A (fun i => x i + t*y i) =
      form A x + t*(2 * dot y (act A x)) + t^2*form A y := by
  simp only [form_dot]
  have h : ∀ i, act A (fun j => x j + t*y j) i = act A x i + t * act A y i := by
    intro i
    unfold act
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [show 2 * dot y (act A x) = dot y (act A x) + dot x (act A y) by
    rw [swap g x y]; ring]
  unfold dot
  simp only [h, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem eig_of_max (g : Graph A) (h : ∀ w, form A w ≤ r * sq w)
    (hv : form A v = r * sq v) (i : Fin d) : act A v i = r*v i := by
  let y : V d := fun j => if i = j then 1 else 0
  have aux : ∀ t : ℝ, 0 ≤ (r*sq y - form A y)*(t*t) +
      (2*(r * dot y v - dot y (act A v)))*t + 0 := by
    intro t
    have ht := h (fun j => v j + t*y j)
    rw [expand g, hv, show sq (fun j => v j + t*y j) =
      sq v + t*(2*dot y v) + t^2*sq y by
        unfold sq dot
        simp only [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by ring] at ht
    linarith
  have hd := discrim_le_zero aux
  simp [discrim, dot, y] at hd
  nlinarith [sq_nonneg (r*v i - act A v i)]

theorem rayleigh (h : ∀ w, sq w = 1 → form A w ≤ r) (w : V d) :
    form A w ≤ r * sq w := by
  by_cases hz : ∀ i, w i = 0
  · simp [form, sq, hz]
  push Not at hz
  obtain ⟨i,hi⟩ := hz
  have hp : 0 < sq w := sum_pos' (fun j _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩
  have hs := Real.sq_sqrt hp.le
  have hn : Real.sqrt (sq w) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have hw : sq (fun j => w j / Real.sqrt (sq w)) = 1 := by
    simp only [sq, div_pow, ← sum_div]
    change sq w / Real.sqrt (sq w)^2 = 1
    rw [hs, div_self hp.ne']
  have he : form A (fun j => w j / Real.sqrt (sq w)) = form A w / sq w := by
    conv => rhs; arg 2; rw [← hs]
    unfold form
    simp only [sum_div]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by field_simp
  exact (div_le_iff₀ hp).mp (he ▸ h _ hw : form A w / sq w ≤ r)

theorem propagate (g : Graph A) (x : V d) (hx : ∀ i, 0 ≤ x i)
    (he : ∀ i, act A x i = r*x i) (k : Fin d) (hk : x k = 0) : ∀ i, x i = 0 := by
  let S := univ.filter fun i => x i = 0
  have hm : ∀ i, i ∈ S ↔ x i = 0 := by simp [S]
  by_contra! hn
  obtain ⟨l,hl⟩ := hn
  obtain ⟨i,hi,j,hj,ha⟩ := g.conn S ⟨k,(hm k).2 hk⟩ (fun h => hl ((hm l).1 (h ▸ mem_univ l)))
  have hp : 0 < act A x i := sum_pos' (fun t _ => mul_nonneg (g.pos i t) (hx t))
    ⟨j, mem_univ _, mul_pos ha (lt_of_le_of_ne (hx j) (Ne.symm (mt (hm j).2 hj)))⟩
  rw [he, (hm i).1 hi, mul_zero] at hp
  exact lt_irrefl _ hp

theorem spectral [Nonempty (Fin d)] (g : Graph A) : ∃ r v, TopVec A r v := by
  let K := {x : V d | sq x = 1}
  have hc : IsCompact K := by
    refine (isCompact_Icc (a := fun _ : Fin d => (-1 : ℝ)) (b := fun _ => 1)).of_isClosed_subset
      (isClosed_eq (by unfold sq; fun_prop) continuous_const) ?_
    intro x hx
    change sq x = 1 at hx
    have hb (i : Fin d) : (x i)^2 ≤ 1 := (single_le_sum (f := fun j => x j ^ 2)
      (fun j _ => sq_nonneg _) (mem_univ i)).trans_eq hx
    exact ⟨fun i => by dsimp; nlinarith [hb i], fun i => by dsimp; nlinarith [hb i]⟩
  obtain ⟨k⟩ := (inferInstance : Nonempty (Fin d))
  have hn : K.Nonempty := ⟨fun i => if i = k then 1 else 0, by simp [K,sq]⟩
  obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn hn (f := form A) (by unfold form; fun_prop)
  let v := fun i => |x i|
  have hv : sq v = 1 := by simpa [sq,v] using (show sq x = 1 from hx)
  have he : form A x ≤ form A v := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    simpa [abs_mul, abs_of_nonneg (g.pos i j),v] using le_abs_self (A i j * x i * x j)
  let r := form A x
  have hb : ∀ w, form A w ≤ r * sq w := rayleigh fun w hw => hm hw
  have hE := eig_of_max g hb (v := v) (by rw [hv,mul_one]; exact le_antisymm (hm hv) he)
  have hp (i) : 0 < v i := by
    refine (abs_nonneg _).lt_of_ne fun hi => ?_
    have hz := propagate g v (fun _ => abs_nonneg _) hE i hi.symm
    simp [sq,hz] at hv
  obtain ⟨i,_,hi⟩ := exists_max_image univ v univ_nonempty
  refine ⟨r,v,⟨g,hp,hE,hv,hb,?_,?_⟩⟩
  · apply nonneg_of_mul_nonneg_left _ (hp i)
    rw [← hE]
    exact sum_nonneg fun j _ => mul_nonneg (g.pos i j) (hp j).le
  · apply le_of_mul_le_mul_right _ (hp i)
    rw [← hE]
    exact (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hi j hj) (g.pos i j)).trans
      (by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (g.row i) (hp i).le)

end GhDiff

namespace GhDiff
variable {d : ℕ} {A : Fin d → V d} {r : ℝ} {v : V d}

theorem sq_zero {x : V d} (hx : sq x ≤ 0) : ∀ i, x i = 0 := by
  intro i
  have h : (x i)^2 ≤ sq x := single_le_sum (f := fun j => x j ^ 2)
    (fun j _ => sq_nonneg _) (mem_univ i)
  nlinarith

theorem unique_eig [Nonempty (Fin d)] (g : TopVec A r v) (x : V d)
    (he : ∀ i, act A x i = r*x i) (hm : dot v x = 1) : x = v := by
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun i => x i / v i) univ_nonempty
  let a := x k / v k
  let y := fun i => a*v i - x i
  have hy (i) : 0 ≤ y i := sub_nonneg.mpr ((div_le_iff₀ (g.vp i)).mp (hk i (mem_univ _)))
  have he' (i) : act A y i = r*y i := by
    have h : act A y i = a*act A v i - act A x i := by
      unfold act
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by dsimp [y]; ring
    rw [h, he, g.eig]
    dsimp [y]
    ring
  have hz := propagate g.toGraph y hy he' k (sub_eq_zero.mpr (div_mul_cancel₀ _ (g.vp k).ne'))
  have hh (i) : a*v i = x i := sub_eq_zero.mp (hz i)
  have h : a * sq v = dot v x := by
    unfold sq dot
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [← hh]; ring
  rw [hm,g.unit,mul_one] at h
  funext i
  rw [← hh,h,one_mul]

theorem sq_sub (x y : V d) :
    sq (fun i => x i - y i) = sq x - 2*dot y x + sq y := by
  unfold sq dot
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem min_sq (g : TopVec A r v) (x : V d) (hm : dot v x = 1)
    (hl : sq x ≤ sq v) : x = v := by
  have h : sq (fun i => x i - v i) ≤ 0 := by rw [sq_sub,hm]; linarith [g.unit]
  exact funext fun i => sub_eq_zero.mp (sq_zero h i)

theorem lower_form (g : TopVec A r v) (x : V d) : -form A x ≤ r * sq x := by
  have h : -form A x ≤ form A (fun i => |x i|) := by
    unfold form
    simp only [← sum_neg_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    simpa [abs_mul, abs_of_nonneg (g.pos i j)] using neg_le_abs (A i j * x i * x j)
  exact h.trans (by simpa [sq] using g.bound (fun i => |x i|))

theorem rigid [Nonempty (Fin d)] (g : TopVec A r v) (x y : V d)
    (hm : dot v x = 1) (he : ∀ i, y i = x i + (act A x i - r*x i)/32)
    (hl : sq x ≤ sq y) : y = v := by
  have ht : 32*sq y = (32-r)*dot y x + dot y (act A x) := by
    unfold sq dot
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by linarith only [congrArg (fun t => t * y i) (he i)]
  let z := fun i => x i - y i
  have hf : form A z = form A x - 2 * dot y (act A x) + form A y := by
    simpa [z,sub_eq_add_neg] using expand g.toGraph x y (-1)
  have hs : sq z = sq x - 2 * dot y x + sq y := sq_sub x y
  have hp : (32-r)*sq z + form A z ≤ 0 := by
    rw [hs,hf]
    linarith only [ht,hl,g.bound x,g.bound y]
  have hz : sq z ≤ 0 := by
    have hn : 0 ≤ sq z := sum_nonneg fun _ _ => sq_nonneg _
    nlinarith only [hp,lower_form g z,mul_le_mul_of_nonneg_right g.ru hn]
  have hxy : x = y := funext fun i => sub_eq_zero.mp (sq_zero hz i)
  subst y
  exact unique_eig g x (fun i => by linarith [he i]) hm

end GhDiff

namespace GhDiff

abbrev Idx := ℕ × ℕ
def late : Filter Idx := comap Prod.snd atTop ⊓ 𝓟 {p : Idx | p.2 ≤ p.1}
def steps : Filter Idx := late ⊓ 𝓟 {p : Idx | p.2 < p.1}
def prev (p : Idx) : Idx := (p.1,p.2-1)
def nxt (p : Idx) : Idx := (p.1,p.2+1)
def timeAt (p : Idx) : ℝ := (p.2 : ℝ) / p.1

theorem late_iff {P : Idx → Prop} :
    (∀ᶠ p in late, P p) ↔ ∃ N : ℕ, ∀ n j : ℕ, N ≤ j → j ≤ n → P (n,j) := by
  rw [late,eventually_inf_principal,eventually_comap,eventually_atTop]
  exact ⟨fun ⟨N,h⟩ => ⟨N,fun n j hj hn => h j hj (n,j) rfl hn⟩,
    fun ⟨N,h⟩ => ⟨N,fun _ hj p he hn => h p.1 p.2 (he.symm ▸ hj) hn⟩⟩

theorem steps_iff {P : Idx → Prop} :
    (∀ᶠ p in steps, P p) ↔ ∃ N : ℕ, ∀ n j : ℕ, N ≤ j → j < n → P (n,j) := by
  rw [steps,eventually_inf_principal,late_iff]
  exact ⟨fun ⟨N,h⟩ => ⟨N,fun n j hj hn => h n j hj hn.le hn⟩,
    fun ⟨N,h⟩ => ⟨N,fun n j hj _ hn => h n j hj hn⟩⟩

theorem late_ok : ∀ᶠ p in late, 0 < p.1 ∧ 0 < p.2 ∧ p.2 ≤ p.1 :=
  late_iff.mpr ⟨1,fun _ _ hj hn => ⟨lt_of_lt_of_le hj hn,hj,hn⟩⟩

theorem steps_ok : ∀ᶠ p in steps, p.2 < p.1 := steps_iff.mpr ⟨0,fun _ _ _ h => h⟩

theorem prev_steps : Tendsto prev late steps := by
  apply tendsto_def.mpr
  intro s hs
  obtain ⟨N,h⟩ := steps_iff.mp (show ∀ᶠ p in steps, p ∈ s from hs)
  apply (late_iff (P := fun p => prev p ∈ s)).mpr
  exact ⟨N+1,fun n j hj hn => h n (j-1) (by omega) (by omega)⟩

theorem steps_le : steps ≤ late := inf_le_left

theorem late_n : Tendsto Prod.fst late atTop := by
  exact tendsto_atTop.2 fun N => late_iff.mpr ⟨N,fun n j hj hn => hj.trans hn⟩

theorem diag : Tendsto (fun n : ℕ => (n,n)) atTop late := by
  apply tendsto_def.mpr
  intro s hs
  obtain ⟨N,h⟩ := late_iff.mp (show ∀ᶠ p in late, p ∈ s from hs)
  exact eventually_atTop.mpr ⟨N,fun n hn => h n n hn le_rfl⟩

theorem prev_next : ∀ᶠ p in late, nxt (prev p) = p := by
  filter_upwards [late_ok] with p hp
  exact Prod.ext rfl (Nat.sub_add_cancel hp.2.1)

theorem compact_limit {α X : Type} [TopologicalSpace X] {K : Set X}
    (hc : IsCompact K) {f : α → X} {U : Ultrafilter α}
    (hf : ∀ᶠ a in (U : Filter α), f a ∈ K) :
    ∃ x ∈ K, Tendsto f (U : Filter α) (𝓝 x) := by
  have h : (U.map f : Filter X) ≤ 𝓟 K := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    exact hf
  simpa only [Ultrafilter.coe_map,Tendsto] using hc.ultrafilter_le_nhds _ h

theorem collapse {X : Type} [TopologicalSpace X] [T2Space X] {K : Set X}
    (hc : IsCompact K) (f : Idx → X) (hb : ∀ᶠ p in late, f p ∈ K)
    (L : X → ℝ) (hL : Continuous L) (a : X)
    (hmin : ∀ z ∈ K, L z ≤ L a → z = a)
    (hstep : ∀ (F : Filter Idx) [F.NeBot], F ≤ steps →
      ∀ x ∈ K, ∀ y ∈ K, Tendsto f F (𝓝 x) → Tendsto (fun p => f (nxt p)) F (𝓝 y) →
        L x ≤ L y → y = a) : Tendsto f late (𝓝 a) := by
  apply hc.tendsto_nhds_of_unique_mapClusterPt hb
  intro z hz hz'
  let C := K ∩ {x | ClusterPt x (map f late)}
  have cc : IsCompact C := hc.inter_right isClosed_setOfPred_clusterPt
  have zm : z ∈ C := ⟨hz,hz'⟩
  obtain ⟨y,⟨hy,hy'⟩,hmax⟩ := cc.exists_isMaxOn ⟨z,zm⟩ hL.continuousOn
  obtain ⟨U,hU,hu⟩ := mapClusterPt_iff_ultrafilter.mp (show MapClusterPt y late f from hy')
  let F := map prev (U : Filter Idx)
  have hF : F ≤ steps := prev_steps.mono_left hU
  have hf := hb.filter_mono (hF.trans steps_le)
  obtain ⟨x,hx,hx'⟩ := compact_limit (U := U.map prev) hc (f := f) (by
    rw [Ultrafilter.coe_map]; exact hf)
  rw [Ultrafilter.coe_map] at hx'
  have xm : x ∈ C := ⟨hx,hx'.mapClusterPt.mono (hF.trans steps_le)⟩
  have hyF : Tendsto (fun p => f (nxt p)) F (𝓝 y) := by
    rw [show F = map prev (U : Filter Idx) from rfl, tendsto_map'_iff]
    apply hu.congr'
    filter_upwards [prev_next.filter_mono hU] with p hp
    simp only [Function.comp_apply,hp]
  have he := hstep F hF x hx y hy hx' hyF (hmax xm)
  exact hmin z hz ((hmax zm).trans_eq (congrArg L he))

end GhDiff

namespace GhDiff
variable {d : ℕ} {A : Fin d → V d} {r : ℝ} {v : V d}
variable {b : ℝ → ℝ} {X : Idx → V d}

def drift (b : ℝ → ℝ) (p : Idx) := b (timeAt p) / p.1
def cost (v x : V d) := ∑ i, v i * (x i)^2
def mass (v : V d) (X : Idx → V d) (p : Idx) := dot v (X p)
def shape (v : V d) (X : Idx → V d) (p : Idx) (i : Fin d) := X p i / mass v X p
def update (A : Fin d → V d) (r c : ℝ) (x : V d) (i : Fin d) :=
  x i + (act A x i - (r-c)*x i - (x i)^2)/32

structure Flow (A : Fin d → V d) (r : ℝ) (v : V d) (b : ℝ → ℝ) (X : Idx → V d)
    : Prop extends TopVec A r v where
  bb : ∀ t ∈ Set.Icc (0:ℝ) 1, |b t| ≤ 1
  init : ∀ n : ℕ, 0 < n → X (n,0) ∈ Set.Icc 0 (fun _ => 5) ∧ 0 < mass v X (n,0)
  recu : ∀ p : Idx, p.2 < p.1 → X (nxt p) = update A r (drift b p) (X p)

theorem time_mem {p : Idx} (hn : 0 < p.1) (hj : p.2 ≤ p.1) :
    timeAt p ∈ Set.Icc (0:ℝ) 1 := by
  unfold timeAt
  exact ⟨by positivity, (div_le_one (by positivity : 0 < (p.1:ℝ))).mpr (by exact_mod_cast hj)⟩

theorem drift_abs (h : ∀ t ∈ Set.Icc (0:ℝ) 1, |b t| ≤ 1)
    {p : Idx} (hn : 0 < p.1) (hj : p.2 ≤ p.1) : |drift b p| ≤ 1 / (p.1 : ℝ) := by
  rw [drift,abs_div,show |(p.1:ℝ)| = (p.1:ℝ) from abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (h _ (time_mem hn hj)) (by positivity)

theorem drift_small (h : ∀ t ∈ Set.Icc (0:ℝ) 1, |b t| ≤ 1)
    {p : Idx} (hj : p.2 < p.1) : |drift b p| ≤ 1 := by
  have hn : 0 < p.1 := Nat.zero_lt_of_lt hj
  exact (drift_abs h hn hj.le).trans ((div_le_one (by positivity : 0 < (p.1:ℝ))).mpr
    (by exact_mod_cast hn))

theorem drift_zero (h : ∀ t ∈ Set.Icc (0:ℝ) 1, |b t| ≤ 1) :
    Tendsto (drift b) late (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (f := fun p => |drift b p|) (g := fun p => 1 / (p.1:ℝ))
    (Eventually.of_forall fun _ => abs_nonneg _) _ (tendsto_one_div_atTop_nhds_zero_nat.comp late_n)
  filter_upwards [late_ok] with p hp using drift_abs h hp.1 hp.2.2

theorem box_step (g : TopVec A r v) {x : V d} {c : ℝ} (hc : |c| ≤ 1)
    (hx : x ∈ Set.Icc 0 (fun _ => 5)) (i : Fin d) :
    x i / 2 ≤ update A r c x i ∧ update A r c x i ≤ 5 := by
  have hi : 0 ≤ x i := hx.1 i
  have hu : x i ≤ 5 := hx.2 i
  have ha : 0 ≤ act A x i := sum_nonneg fun j _ => mul_nonneg (g.pos i j) (hx.1 j)
  have hb : act A x i ≤ 4*5 :=
    (sum_le_sum (f := fun j => A i j * x j) (g := fun j => A i j * 5)
      fun j _ => mul_le_mul_of_nonneg_left (hx.2 j) (g.pos i j)).trans
        (by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (g.row i) (by norm_num))
  obtain ⟨hl,hh⟩ := abs_le.mp hc
  unfold update
  constructor
  · nlinarith [g.ru]
  · nlinarith [g.rp,sq_nonneg (5-x i)]

theorem projected (g : TopVec A r v) (x : V d) (c : ℝ) :
    dot v (update A r c x) = dot v x + (c*dot v x - cost v x)/32 := by
  have h : dot v (act A x) = r * dot v x := by
    rw [swap g.toGraph]
    unfold dot
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [g.eig]; ring
  calc
    _ = dot v x + (dot v (act A x) - (r-c)*dot v x - cost v x)/32 := by
      unfold dot cost update
      simp only [mul_sum,← sum_sub_distrib,sum_div,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by rw [h]; ring

namespace Flow

variable (g : Flow A r v b X)
include g

theorem bounds {n : ℕ} (hn : 0 < n) (j : ℕ) (hj : j ≤ n) :
    X (n,j) ∈ Set.Icc 0 (fun _ => 5) ∧
    mass v X (n,0) / (2:ℝ)^j ≤ mass v X (n,j) := by
  induction j with
  | zero => exact ⟨(g.init n hn).1, by simp⟩
  | succ j ih =>
    obtain ⟨hx,hm⟩ := ih (by omega)
    have he := g.recu (n,j) hj
    have hb (i : Fin d) : X (n,j) i / 2 ≤ X (n,j+1) i ∧ X (n,j+1) i ≤ 5 := by
      change _ ≤ X (nxt (n,j)) i ∧ X (nxt (n,j)) i ≤ 5
      rw [he]
      exact box_step g.toTopVec (drift_small (p := (n,j)) g.bb hj) hx i
    refine ⟨⟨fun i => (div_nonneg (hx.1 i) (by norm_num : (0:ℝ) ≤ 2)).trans (hb i).1,fun i => (hb i).2⟩,?_⟩
    rw [pow_succ, ← div_div]
    apply (div_le_div_of_nonneg_right hm (by norm_num : (0:ℝ) ≤ 2)).trans
    unfold mass dot
    rw [sum_div]
    exact sum_le_sum fun i _ => by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hb i).1 (g.vp i).le

theorem state {p : Idx} (hn : 0 < p.1) (hj : p.2 ≤ p.1) :
    X p ∈ Set.Icc 0 (fun _ => 5) ∧ 0 < mass v X p := by
  obtain ⟨hx,hm⟩ := g.bounds hn p.2 hj
  exact ⟨hx,lt_of_lt_of_le (div_pos (g.init _ hn).2 (by positivity)) hm⟩

theorem mstep (p : Idx) (hj : p.2 < p.1) :
    mass v X (nxt p) = mass v X p + (drift b p * mass v X p - cost v (X p))/32 := by
  unfold mass
  rw [g.recu p hj,projected g.toTopVec]

theorem normed {p : Idx} (hn : 0 < p.1) (hj : p.2 ≤ p.1) :
    dot v (shape v X p) = 1 := by
  unfold shape dot
  simp only [← mul_div_assoc, ← sum_div]
  exact div_self (g.state hn hj).2.ne'

theorem split {p : Idx} (hn : 0 < p.1) (hj : p.2 ≤ p.1) (i : Fin d) :
    X p i = mass v X p * shape v X p i :=
  (mul_div_cancel₀ _ (g.state hn hj).2.ne').symm

theorem cost_split {p : Idx} (hn : 0 < p.1) (hj : p.2 ≤ p.1) :
    cost v (X p) = (mass v X p)^2 * cost v (shape v X p) := by
  unfold cost
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by rw [g.split hn hj i]; ring

end Flow
end GhDiff

namespace GhDiff
variable {d : ℕ} {A : Fin d → V d} {r : ℝ} {v : V d}
variable {b : ℝ → ℝ} {X : Idx → V d}

def factor (v : V d) (X : Idx → V d) (b : ℝ → ℝ) (p : Idx) :=
  32 + drift b p - mass v X p * cost v (shape v X p)

theorem cont_dot (v : V d) : Continuous (dot v) := by unfold dot; fun_prop
theorem cont_cost (v : V d) : Continuous (cost v) := by unfold cost; fun_prop
theorem cont_act (A : Fin d → V d) (i : Fin d) : Continuous (fun x => act A x i) := by
  unfold act
  fun_prop

namespace Flow
variable (g : Flow A r v b X)
include g

theorem zero_mass {x : V d} (hx : x ∈ Set.Icc 0 (fun _ => 5)) (hl : dot v x ≤ 0) :
    x = 0 := by
  have hn (i : Fin d) (_ : i ∈ univ) := mul_nonneg (g.vp i).le (show 0 ≤ x i from hx.1 i)
  have hz : dot v x = 0 := le_antisymm hl (sum_nonneg hn)
  funext i
  exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hn).mp hz i (mem_univ _))).resolve_left
    (g.vp i).ne'

theorem extinct : Tendsto X late (𝓝 0) := by
  refine collapse (isCompact_Icc (a := (0 : V d)) (b := fun _ => 5)) X ?_
    (dot v) (cont_dot v) 0 ?_ ?_
  · filter_upwards [late_ok] with p hp using (g.state hp.1 hp.2.2).1
  · intro x hx hl
    exact g.zero_mass hx (by simpa [dot] using hl)
  · intro F hF hle x _ y hy hX hY hl
    have hm : Tendsto (mass v X) F (𝓝 (dot v x)) := ((cont_dot v).tendsto _).comp hX
    have hm' : Tendsto (fun p => mass v X (nxt p)) F (𝓝 (dot v y)) :=
      ((cont_dot v).tendsto _).comp hY
    have hc : Tendsto (fun p => cost v (X p)) F (𝓝 (cost v x)) :=
      ((cont_cost v).tendsto _).comp hX
    have hd := (drift_zero g.bb).mono_left (hle.trans steps_le)
    have hh := hm.add (((hd.mul hm).sub hc).div_const 32)
    have he : dot v y = dot v x + (0 * dot v x - cost v x)/32 := by
      apply tendsto_nhds_unique hm'
      apply hh.congr'
      filter_upwards [steps_ok.filter_mono hle] with p hp using (g.mstep p hp).symm
    have hn (i : Fin d) (_ : i ∈ univ) := mul_nonneg (g.vp i).le (sq_nonneg (x i))
    have hz : cost v x = 0 := le_antisymm (by linarith) (sum_nonneg hn)
    have xx (i) : x i = 0 := by
      have hh' := (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hn).mp hz i (mem_univ _))).resolve_left
        (g.vp i).ne'
      nlinarith
    exact g.zero_mass hy (by rw [he,hz]; simp [dot,xx])

theorem mass_lim : Tendsto (mass v X) late (𝓝 0) := by
  have h : Tendsto (mass v X) late (𝓝 (dot v 0)) := ((cont_dot v).tendsto _).comp g.extinct
  simpa [show dot v 0 = 0 by simp [dot]] using h

theorem mass_factor {p : Idx} (hj : p.2 < p.1) :
    32 * mass v X (nxt p) = mass v X p * factor v X b p := by
  rw [g.mstep p hj,g.cost_split (Nat.zero_lt_of_lt hj) hj.le,factor]
  ring

theorem shape_step {p : Idx} (hj : p.2 < p.1) (i : Fin d) :
    factor v X b p * shape v X (nxt p) i =
    32 * shape v X p i + act A (shape v X p) i - (r - drift b p) * shape v X p i -
      mass v X p * (shape v X p i)^2 := by
  have hn := Nat.zero_lt_of_lt hj
  have ha : act A (X p) i = mass v X p * act A (shape v X p) i := by
    unfold act
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [g.split hn hj.le j]; ring
  have he : X (nxt p) i = update A r (drift b p) (X p) i := congrFun (g.recu p hj) i
  rw [g.split (p := nxt p) hn hj i,update,ha,g.split hn hj.le i] at he
  apply mul_left_cancel₀ (g.state hn hj.le).2.ne'
  rw [← mul_assoc,← g.mass_factor hj]
  linarith only [he]

theorem shape_bound {p : Idx} (hn : 0 < p.1) (hj : p.2 ≤ p.1) :
    shape v X p ∈ Set.Icc 0 (fun i => 1 / v i) := by
  obtain ⟨hx,hm⟩ := g.state hn hj
  have hy (i) : 0 ≤ shape v X p i := div_nonneg (hx.1 i) hm.le
  refine ⟨hy, fun i => (le_div_iff₀ (g.vp i)).mpr ?_⟩
  rw [mul_comm]
  exact (single_le_sum (f := fun j => v j * shape v X p j)
    (fun j _ => mul_nonneg (g.vp j).le (hy j)) (mem_univ i)).trans_eq (g.normed hn hj)

theorem factor_lim {F : Filter Idx} (hle : F ≤ late) {x : V d}
    (hx : Tendsto (shape v X) F (𝓝 x)) :
    Tendsto (factor v X b) F (𝓝 32) := by
  have hh := ((cont_cost v).tendsto _).comp hx
  have ht := (tendsto_const_nhds (x := (32:ℝ)) |>.add ((drift_zero g.bb).mono_left hle)).sub
    ((g.mass_lim.mono_left hle).mul hh)
  simp only [add_zero,zero_mul,sub_zero] at ht
  exact ht

theorem step_lim {F : Filter Idx} [F.NeBot] (hle : F ≤ steps) {x y : V d}
    (hx : Tendsto (shape v X) F (𝓝 x))
    (hy : Tendsto (fun p => shape v X (nxt p)) F (𝓝 y)) (i : Fin d) :
    y i = x i + (act A x i - r*x i)/32 := by
  have h := hle.trans steps_le
  have hxi := tendsto_pi_nhds.mp hx i
  have hyi := tendsto_pi_nhds.mp hy i
  have ha : Tendsto (fun p => act A (shape v X p) i) F (𝓝 (act A x i)) :=
    ((cont_act A i).tendsto _).comp hx
  have hl := (g.factor_lim h hx).mul hyi
  have hr := (((hxi.const_mul 32).add ha).sub
    (((tendsto_const_nhds (x := r)).sub ((drift_zero g.bb).mono_left h)).mul hxi)).sub
      ((g.mass_lim.mono_left h).mul (hxi.pow 2))
  have he : 32 * y i = 32 * x i + act A x i - (r-0)*x i - 0 * (x i)^2 := by
    apply tendsto_nhds_unique hl
    apply hr.congr'
    filter_upwards [steps_ok.filter_mono hle] with p hp using (g.shape_step hp i).symm
  linarith only [he]

theorem direction [Nonempty (Fin d)] : Tendsto (shape v X) late (𝓝 v) := by
  let K := Set.Icc (0 : V d) (fun i => 1/v i) ∩ {x | dot v x = 1}
  have hc : IsCompact K := isCompact_Icc.inter_right (isClosed_eq (cont_dot v) continuous_const)
  refine collapse hc (shape v X) ?_ sq (by unfold sq; fun_prop) v ?_ ?_
  · filter_upwards [late_ok] with p hp using
      ⟨g.shape_bound hp.1 hp.2.2,g.normed hp.1 hp.2.2⟩
  · exact fun x hx => min_sq g.toTopVec x hx.2
  · intro F hF hle x hx y _ hX hY
    exact rigid g.toTopVec x y hx.2 (g.step_lim hle hX hY)

end Flow
end GhDiff

namespace GhDiff

def weight (b : ℝ → ℝ) (s : ℝ) := Real.exp (-(∫ t in s..(1:ℝ), b t)/32)
def duration (b : ℝ → ℝ) := ∫ s in (0:ℝ)..1, weight b s

theorem weight_deriv {b : ℝ → ℝ} (hb : Continuous b) (s : ℝ) :
    HasDerivAt (weight b) (weight b s * (b s / 32)) s := by
  have h := intervalIntegral.integral_hasDerivAt_left (hb.intervalIntegrable s 1)
    (hb.stronglyMeasurableAtFilter _ _) hb.continuousAt
  have he := (h.neg.div_const 32).exp
  rw [neg_neg] at he
  exact he

theorem profile_global {b : ℝ → ℝ} (hb : Continuous b) (c : ℝ) :
    0 < duration b ∧ ∃ H : ℝ → ℝ, Continuous H ∧ H 0 = 0 ∧ H 1 = c * duration b / 32 ∧
      ∀ s, HasDerivAt H ((c - b s * H s)/32) s := by
  have hw : Continuous (weight b) := continuous_iff_continuousAt.mpr fun s =>
    (weight_deriv hb s).continuousAt
  have hp (s : ℝ) : 0 < weight b s := Real.exp_pos _
  have hd : 0 < duration b := intervalIntegral.integral_pos zero_lt_one hw.continuousOn
    (fun s _ => (hp s).le) ⟨0,⟨le_rfl,zero_le_one⟩,hp 0⟩
  let F := fun s : ℝ => ∫ x in (0:ℝ)..s, weight b x
  let H := fun s : ℝ => (c * F s / 32) / weight b s
  have hder (s : ℝ) : HasDerivAt H ((c - b s * H s)/32) s := by
    have hf : HasDerivAt F (weight b s) s :=
      intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable 0 s)
        (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt
    have he := ((hf.const_mul c).div_const 32).div (weight_deriv hb s) (hp s).ne'
    have hn := (hp s).ne'
    convert he using 1
    dsimp [H]
    field_simp
  refine ⟨hd,H,continuous_iff_continuousAt.mpr (fun s => (hder s).continuousAt),?_,?_,hder⟩
  · simp [H,F]
  · have h : weight b 1 = 1 := by simp [weight]
    simp only [H,h,div_one]
    rfl

theorem profile {b : ℝ → ℝ} (hb : ContinuousOn b (Set.Icc 0 1)) (c : ℝ) :
    0 < duration b ∧ ∃ H : ℝ → ℝ, Continuous H ∧ H 0 = 0 ∧ H 1 = c * duration b / 32 ∧
      ∀ s ∈ Set.Icc (0:ℝ) 1, HasDerivAt H ((c - b s * H s)/32) s := by
  let B := Set.IccExtend (zero_le_one : (0:ℝ) ≤ 1) (fun x => b x)
  have hB : Continuous B := hb.domRestrict.comp continuous_projIcc
  have he (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : B x = b x :=
    Set.IccExtend_of_mem _ _ hx
  have hd : duration B = duration b := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le zero_le_one]
    intro s hs
    have hi : (∫ x in s..(1:ℝ), B x) = ∫ x in s..(1:ℝ), b x := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hs.2]
      exact fun x hx => he x ⟨hs.1.trans hx.1,hx.2⟩
    unfold weight
    rw [hi]
  obtain ⟨hp,H,hc,hz,ho,hh⟩ := profile_global hB c
  rw [← hd]
  exact ⟨hp,H,hc,hz,ho,fun s hs => by rw [← he s hs]; exact hh s⟩

def residual (b : ℝ → ℝ) (R : Idx → ℝ) (p : Idx) :=
  R (nxt p) - R p + drift b p / 32 * R (nxt p)

def sample (H : ℝ → ℝ) (p : Idx) := (p.1 : ℝ) * H (timeAt p)

theorem time_step {p : Idx} (_hp : p.2 < p.1) :
    timeAt (nxt p) = timeAt p + 1/(p.1:ℝ) := by
  simp [timeAt,nxt,add_div]

theorem mid_time (b H : ℝ → ℝ) (c : ℝ) (hc : Continuous H)
    (hh : ∀ s ∈ Set.Icc (0:ℝ) 1, HasDerivAt H ((c - b s * H s)/32) s)
    (p : Idx) (hp : p.2 < p.1) :
    ∃ s ∈ Set.Ioo (timeAt p) (timeAt (nxt p)),
      residual b (sample H) p =
        (c - b s * H s)/32 + b (timeAt p) / 32 * H (timeAt (nxt p)) := by
  have hn : 0 < p.1 := Nat.zero_lt_of_lt hp
  have hm := time_mem hn hp.le
  have hm' := time_mem (p := nxt p) hn hp
  have ht : timeAt p < timeAt (nxt p) := by rw [time_step hp]; exact lt_add_of_pos_right _ (by positivity)
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope H (fun s => (c-b s*H s)/32)
    ht hc.continuousOn (fun x hx => hh x ⟨hm.1.trans hx.1.le,hx.2.le.trans hm'.2⟩)
  refine ⟨s,hs,?_⟩
  have hd : timeAt (nxt p) - timeAt p = 1/(p.1:ℝ) := by rw [time_step hp]; ring
  rw [hd] at he
  rw [he]
  unfold residual sample drift
  rw [show (nxt p).1 = p.1 from rfl]
  field_simp

theorem sample_lim {b H : ℝ → ℝ} {c : ℝ} (hb : ContinuousOn b (Set.Icc 0 1))
    (hc : Continuous H) (hh : ∀ s ∈ Set.Icc (0:ℝ) 1, HasDerivAt H ((c - b s * H s)/32) s) :
    Tendsto (residual b (sample H)) steps (𝓝 (c/32)) := by
  have hm : ∀ᶠ p in steps, timeAt p ∈ Set.Icc (0:ℝ) 1 := by
    filter_upwards [steps_ok] with p hp using time_mem (Nat.zero_lt_of_lt hp) hp.le
  have he (p : Idx) : ∃ s : ℝ, p.2 < p.1 →
      s ∈ Set.Ioo (timeAt p) (timeAt (nxt p)) ∧
      residual b (sample H) p = (c - b s * H s)/32 + b (timeAt p) / 32 * H (timeAt (nxt p)) := by
    by_cases hp : p.2 < p.1
    · obtain ⟨s,hs,he⟩ := mid_time b H c hc hh p hp
      exact ⟨s,fun _ => ⟨hs,he⟩⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose s hs using he
  rw [tendsto_iff_ultrafilter]
  intro U hu
  obtain ⟨t,ht,hT⟩ := compact_limit isCompact_Icc (U := U) (f := timeAt) (hm.filter_mono hu)
  have ok := steps_ok.filter_mono hu
  have hn := late_n.mono_left (hu.trans steps_le)
  have ht' : Tendsto (fun p => timeAt (nxt p)) (U : Filter Idx) (𝓝 t) := by
    have h0 : Tendsto (fun p => 1/(p.1:ℝ)) (U : Filter Idx) (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp hn
    have h := hT.add h0
    rw [add_zero] at h
    exact h.congr' (ok.mono fun p hp => (time_step hp).symm)
  have hS : Tendsto s (U : Filter Idx) (𝓝 t) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hT ht'
      (ok.mono fun p hp => (hs p hp).1.1.le) (ok.mono fun p hp => (hs p hp).1.2.le)
  have hSm : ∀ᶠ p in (U : Filter Idx), s p ∈ Set.Icc (0:ℝ) 1 := by
    filter_upwards [ok,hm.filter_mono hu] with p hp hm'
    exact ⟨hm'.1.trans (hs p hp).1.1.le, (hs p hp).1.2.le.trans
      (time_mem (p := nxt p) (Nat.zero_lt_of_lt hp) hp).2⟩
  have hbS := (hb t ht).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hS,hSm⟩)
  have hbT := (hb t ht).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hT,hm.filter_mono hu⟩)
  have h := (((tendsto_const_nhds (x := c)).sub (hbS.mul ((hc.tendsto _).comp hS))).div_const 32).add
    ((hbT.div_const 32).mul ((hc.tendsto _).comp ht'))
  rw [show (c - b t * H t)/32 + b t/32 * H t = c/32 by ring] at h
  exact h.congr' (ok.mono fun p hp => (hs p hp).2.symm)

end GhDiff

namespace GhDiff

theorem barrier_step {x y n j e a : ℝ}
    (he : 0 < e) (hn : 0 < n) (hj : 0 ≤ j) (hjn : j+1 ≤ n)
    (ha : -1 / n ≤ a) (hx : |x| ≤ (n+2*j)*e) (hy : |y-x+a/32*y| ≤ e) :
    |y| ≤ (n+2*(j+1))*e := by
  have hu : (1+a/32)*(n+2*(j+1)) ≥ (n+2*j)+1 := by
    have hm := mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ n+2*(j+1))
    have hl : -3 ≤ -1/n * (n+2*(j+1)) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hn]
      linarith
    linarith
  have hp : 0 < 1+a/32 := by
    have : (-1 : ℝ) ≤ -1/n := (le_div_iff₀ hn).mpr (by linarith)
    linarith
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp, ← abs_mul]
  rw [show (1+a/32)*y = x + (y-x+a/32*y) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_of_pos hp]
  linarith only [hx,hy,mul_le_mul_of_nonneg_right hu he.le]

theorem stable {b : ℝ → ℝ} (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, |b t| ≤ 1)
    (R : Idx → ℝ) (hR : Tendsto (residual b R) steps (𝓝 0))
    (h0 : ∀ j : ℕ, Tendsto (fun n : ℕ => R (n,j)/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => R (n,n)/(n:ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let e := ε / 4
  have he : 0 < e := by unfold e; positivity
  obtain ⟨N,hN⟩ := steps_iff.mp (Metric.tendsto_nhds.mp hR e he)
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0,
    Metric.tendsto_nhds.mp (h0 N) e he] with n hn hn' hinit
  have hnR : (0:ℝ) < n := by exact_mod_cast hn'
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hnR,div_lt_iff₀ hnR] at hinit ⊢
  have hh (j : ℕ) (hj : N ≤ j) (hj' : j ≤ n) :
      |R (n,j)| ≤ ((n:ℝ)+2*j)*e := by
    induction j, hj using Nat.le_induction with
    | base => nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) he.le]
    | succ j hj ih =>
      have h := hN n j hj hj'
      rw [Real.dist_eq,sub_zero] at h
      rw [Nat.cast_succ]
      have ha := (abs_le.mp (drift_abs (p := (n,j)) hb hn' (by exact Nat.le_of_succ_le hj'))).1
      rw [← neg_div] at ha
      exact barrier_step he hnR (Nat.cast_nonneg _) (by exact_mod_cast hj') ha
        (ih (Nat.le_of_succ_le hj')) h.le
  have h := hh n hn le_rfl
  unfold e at h
  nlinarith [mul_pos hε hnR]

theorem compare_profile {b H : ℝ → ℝ} {c : ℝ} (hb : ContinuousOn b (Set.Icc 0 1))
    (hbb : ∀ t ∈ Set.Icc (0:ℝ) 1, |b t| ≤ 1)
    (hc : Continuous H) (hz : H 0 = 0)
    (hh : ∀ s ∈ Set.Icc (0:ℝ) 1, HasDerivAt H ((c - b s * H s)/32) s)
    (R : Idx → ℝ) (hR : Tendsto (residual b R) steps (𝓝 (c/32)))
    (h0 : ∀ j : ℕ, Tendsto (fun n : ℕ => R (n,j)/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => R (n,n)/(n:ℝ)) atTop (𝓝 (H 1)) := by
  let E := fun p => R p - sample H p
  have he : Tendsto (residual b E) steps (𝓝 0) := by
    have h := hR.sub (sample_lim hb hc hh)
    rw [sub_self] at h
    apply h.congr'
    exact Eventually.of_forall fun p => by unfold residual E; ring
  have hinit (j : ℕ) : Tendsto (fun n : ℕ => E (n,j)/(n:ℝ)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (j:ℝ)/n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h := (h0 j).sub ((hc.tendsto _).comp ht)
    rw [hz,sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    change R (n,j) / n - H ((j:ℝ)/n) = (R (n,j) - (n:ℝ)*H ((j:ℝ)/n))/n
    field_simp
  have h := (stable hbb E he hinit).add_const (H 1)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hne : (n:ℝ) ≠ 0 := by positivity
  change (R (n,n) - (n:ℝ)*H ((n:ℝ)/n))/n + H 1 = R (n,n)/n
  rw [div_self hne]
  field_simp
  ring

end GhDiff

namespace GhDiff

theorem reciprocal_calc {x y a c f : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hf : f = 32 + a - x*c) (he : 32*y = x*f) :
    1/y - 1/x + a/32*(1/y) = c/f := by
  have hp : 0 < f := pos_of_mul_pos_right (he ▸ (show 0 < 32*y by positivity) : 0 < x*f) hx.le
  apply mul_right_cancel₀ hp.ne'
  rw [div_mul_cancel₀ _ hp.ne']
  have hh : f = 32*y/x := (eq_div_iff hx.ne').mpr (by rw [he,mul_comm])
  calc
    _ = (32+a-f)/x := by rw [hh]; field_simp; ring
    _ = c := by rw [hf]; field_simp; ring

variable {d : ℕ} {A : Fin d → V d} {r : ℝ} {v : V d}
variable {b : ℝ → ℝ} {X : Idx → V d}

def recip (v : V d) (X : Idx → V d) (p : Idx) := 1 / mass v X p

namespace Flow
variable (g : Flow A r v b X)
include g

theorem reciprocal_lim [Nonempty (Fin d)] :
    Tendsto (residual b (recip v X)) steps (𝓝 (cost v v / 32)) := by
  have hc : Tendsto (fun p => cost v (shape v X p)) late (𝓝 (cost v v)) :=
    ((cont_cost v).tendsto v).comp g.direction
  apply ((hc.div (g.factor_lim le_rfl g.direction) (by norm_num)).mono_left steps_le).congr'
  filter_upwards [steps_ok] with p hp
  have hn := Nat.zero_lt_of_lt hp
  exact (reciprocal_calc (g.state hn hp.le).2 (g.state (p := nxt p) hn hp).2
    (a := drift b p) (c := cost v (shape v X p)) rfl (g.mass_factor hp)).symm

theorem early (m : ℝ) (hm : ∀ n : ℕ, 0 < n → mass v X (n,0) = m) (j : ℕ) :
    Tendsto (fun n : ℕ => recip v X (n,j)/(n:ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (1/(m/(2:ℝ)^j))/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop j] with n hn hj
    exact div_nonneg (one_div_nonneg.mpr (g.state (p := (n,j)) hn hj).2.le) (by positivity)
  · filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop j] with n hn hj
    rw [← hm n hn]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact one_div_le_one_div_of_le (div_pos (g.init n hn).2 (by positivity)) (g.bounds hn j hj).2

theorem finish [Nonempty (Fin d)] (hb : ContinuousOn b (Set.Icc 0 1))
    (m : ℝ) (hm : ∀ n : ℕ, 0 < n → mass v X (n,0) = m) (i : Fin d) :
    Tendsto (fun n : ℕ => (n:ℝ)*X (n,n) i) atTop
      (𝓝 (32*v i/((∑ l, (v l)^3)*duration b))) := by
  obtain ⟨hd,H,hc,hz,ho,hh⟩ := profile hb (cost v v)
  have h := compare_profile hb g.bb hc hz hh _ g.reciprocal_lim (g.early m hm)
  have hp : 0 < cost v v := sum_pos (fun l _ => mul_pos (g.vp l) (pow_pos (g.vp l) 2)) univ_nonempty
  have hh' : 0 < H 1 := by rw [ho]; positivity
  have ht := (tendsto_pi_nhds.mp (g.direction.comp diag) i).div h hh'.ne'
  have he : v i / H 1 = 32*v i/((∑ l, (v l)^3)*duration b) := by
    have he' : (∑ l, (v l)^3) = cost v v :=
      sum_congr rfl fun l _ => by ring
    rw [ho,he']
    field_simp
  rw [he] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hm' := (g.state (p := (n,n)) hn le_rfl).2
  change X (n,n) i / mass v X (n,n) / (1 / mass v X (n,n) / n) = _
  field_simp

end Flow
end GhDiff

end

open GhDiff Finset

theorem Conjectures.Goldbach.Gh002NonautonomousCriticalDiffusion : (by
  classical
  exact
    ∀ d : ℕ, 0 < d → ∀ A : Fin d → Fin d → ℝ,
      (∀ i j, 0 ≤ A i j ∧ A i j = A j i) →
      (∀ i, (∑ j, A i j) ≤ 4) →
      (∀ S : Finset (Fin d), S.Nonempty → S ≠ Finset.univ →
        ∃ i ∈ S, ∃ j ∉ S, 0 < A i j) →
      ∃ ρ : ℝ, ∃ v : Fin d → ℝ,
        (∀ i, 0 < v i ∧ (∑ j, A i j * v j) = ρ * v i) ∧
        (∑ i, (v i)^2) = 1 ∧
        (∀ w : Fin d → ℝ, (∑ i, ∑ j, A i j*w i*w j) ≤ ρ*(∑ i, (w i)^2)) ∧
        ∀ b : ℝ → ℝ, ContinuousOn b (Set.Icc 0 1) →
        (∀ t ∈ Set.Icc (0:ℝ) 1, |b t| ≤ 1) →
        ∀ u : Fin d → ℝ, (∀ i, u i ∈ Set.Icc (0:ℝ) 5) → (∃ i, 0 < u i) →
        let T := fun (n j : ℕ) (x : Fin d → ℝ) (i : Fin d) =>
          x i + ((∑ l, A i l*x l) - (ρ-b ((j:ℝ)/n)/n)*x i - (x i)^2)/32
        let D := ∫ s in (0:ℝ)..1, Real.exp (-(∫ t in s..(1:ℝ), b t)/32)
        ∀ U : ℕ → ℕ → Fin d → ℝ,
          (∀ n : ℕ, 0 < n → U n 0 = u ∧ ∀ j < n, U n (j+1) = T n j (U n j)) →
          ∀ i : Fin d, Filter.Tendsto (fun n : ℕ => (n:ℝ)*U n n i)
            Filter.atTop (nhds (32*v i/((∑ l, (v l)^3)*D)))) := by
  classical
  intro d hd A ha hr hconn
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hg : Graph A := ⟨fun i j => (ha i j).1,fun i j => (ha i j).2,hr,hconn⟩
  obtain ⟨r,v,g⟩ := spectral hg
  refine ⟨r,v,fun i => ⟨g.vp i,g.eig i⟩,g.unit,g.bound,?_⟩
  intro b hb hbb u hu hu' T D U hU i
  let X : Idx → V d := fun p => U p.1 p.2
  have h0 (n : ℕ) (hn : 0 < n) : X (n,0) = u := (hU n hn).1
  have hm (n : ℕ) (hn : 0 < n) : mass v X (n,0) = dot v u := by
    unfold mass
    rw [h0 n hn]
  have hf : Flow A r v b X := by
    refine ⟨g,hbb,?_,?_⟩
    · intro n hn
      rw [hm n hn,h0 n hn]
      obtain ⟨k,hk⟩ := hu'
      exact ⟨⟨fun j => (hu j).1,fun j => (hu j).2⟩,
        sum_pos' (fun j _ => mul_nonneg (g.vp j).le (hu j).1)
          ⟨k,mem_univ _,mul_pos (g.vp k) hk⟩⟩
    · intro p hp
      exact (hU p.1 (Nat.zero_lt_of_lt hp)).2 p.2 hp
  exact hf.finish hb (dot v u) hm i
