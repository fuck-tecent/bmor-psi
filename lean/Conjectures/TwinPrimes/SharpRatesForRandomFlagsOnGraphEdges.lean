import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace Flags
open Finset Real
open scoped Classical

def edge (z x y : ℝ) := x ∈ Set.Ioc (0:ℝ) 1 ∧ z*x ≤ 1 ∧ x+y-z*x*y ≤ 1

def H (z c d : ℝ) := sInf {r : ℝ | ∃ s : ℝ, 0 < s ∧
  r=c*s+d*Real.log ((1-z*Real.exp (-s))/(1-Real.exp (-s)))}

variable {n : ℕ}

def valid (G : Fin n → Fin n → Prop) (θ x : Fin n → Fin n → ℝ) :=
  ∀ i j, G i j → edge (θ i j) (x i j) (x j i)

def optimum (G : Fin n → Fin n → Prop) (a : Fin n → ℝ) (θ : Fin n → Fin n → ℝ)
    (t : ℝ) (x : Fin n → Fin n → ℝ) (p : Fin n → ℝ) :=
  0 < t ∧ valid G θ x ∧
  ∀ i, p i ∈ Set.Ioc (0:ℝ) 1 ∧ p i*(∏ j ∈ univ.filter (G i), x i j)=t*a i

def levels (G : Fin n → Fin n → Prop) (a : Fin n → ℝ) (θ : Fin n → Fin n → ℝ) :=
  {t | ∃ x p, optimum G a θ t x p}

def loss (G : Fin n → Fin n → Prop) (a : Fin n → ℝ) (x : Fin n → Fin n → ℝ)
    (i : Fin n) := Real.log (a i) + ∑ j ∈ univ.filter (G i), -Real.log (x i j)

def simplex (α : Fin n → ℝ) := (∀ i, 0 ≤ α i) ∧ (∑ i, α i) = 1

def b (G : Fin n → Fin n → Prop) (a : Fin n → ℝ) (θ : Fin n → Fin n → ℝ)
    (i : Fin n) := Real.log (a i)+∑ j ∈ univ.filter (fun j => G i j ∧ 1 ≤ θ i j), Real.log (θ i j)

def F (G : Fin n → Fin n → Prop) (a : Fin n → ℝ) (θ : Fin n → Fin n → ℝ)
    (α : Fin n → ℝ) := (∑ i, α i*b G a θ i) +
    ∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ G i j ∧ θ i j < 1), H (θ i j) (α i) (α j)

variable {G : Fin n → Fin n → Prop} {a : Fin n → ℝ} {θ x : Fin n → Fin n → ℝ}

theorem edge_lt_one {z x y : ℝ} (hz : z < 1) (hx : edge z x y) (hy : edge z y x) :
    x < 1 := by
  have hzx : z*x < 1 := (mul_lt_of_lt_one_left hx.1.1 hz).trans_le hx.1.2
  linarith only [hx.2.2, mul_pos (sub_pos.mpr hzx) hy.1.1]

theorem edge_log_le {z x y : ℝ} (hz : z < 1) (hx : edge z x y) (hy : edge z y x) :
    log (1-z) + log x + log y ≤ log (1-x) + log (1-y) := by
  have h₀ := sub_pos.mpr hz
  have h₁ := sub_pos.mpr (edge_lt_one hz hx hy)
  have h₂ := sub_pos.mpr (edge_lt_one hz hy hx)
  rw [← log_mul h₀.ne' hx.1.1.ne', ← log_mul (mul_pos h₀ hx.1.1).ne' hy.1.1.ne',
      ← log_mul h₁.ne' h₂.ne']
  exact log_le_log (mul_pos (mul_pos h₀ hx.1.1) hy.1.1) (by linarith only [hx.2.2])

theorem edge_mean_le {x u c d : ℝ} (hx : 0 < x) (hu : 0 < u) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hs : c+d=1) : exp (c*log x+d*log u) ≤ c*x+d*u := by
  simpa only [smul_eq_mul, exp_log hx, exp_log hu] using
    convexOn_exp.2 (Set.mem_univ (log x)) (Set.mem_univ (log u)) hc hd hs

theorem edge_compl_le {x u c d : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1)
    (hu : u ∈ Set.Ioo (0:ℝ) 1) (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : c+d=1) :
    exp (c*log (1-x) + d*log (1-u)) ≤ 1 - exp (c*log x+d*log u) := by
  linarith only [hs, edge_mean_le hx.1 hu.1 hc hd hs,
      edge_mean_le (sub_pos.mpr hx.2) (sub_pos.mpr hu.2) hc hd hs]

theorem edge_mix {z x y u v c d : ℝ} (hz : 0 ≤ z)
    (hx : edge z x y) (hy : edge z y x) (hu : edge z u v) (hv : edge z v u)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : c+d=1) :
    edge z (exp (c*log x+d*log u)) (exp (c*log y+d*log v)) := by
  let X := exp (c*log x+d*log u)
  let Y := exp (c*log y+d*log v)
  have hx' : X ≤ c*x+d*u := edge_mean_le hx.1.1 hu.1.1 hc hd hs
  have hy' : Y ≤ c*y+d*v := edge_mean_le hy.1.1 hv.1.1 hc hd hs
  have hX : X ≤ 1 := by
    linarith only [hs, hx', mul_le_of_le_one_right hc hx.1.2, mul_le_of_le_one_right hd hu.1.2]
  have hY : Y ≤ 1 := by
    linarith only [hs, hy', mul_le_of_le_one_right hc hy.1.2, mul_le_of_le_one_right hd hv.1.2]
  have hzX : z*X ≤ 1 := by
    linarith only [hs, mul_le_mul_of_nonneg_left hx' hz,
      mul_le_of_le_one_right hc hx.2.1, mul_le_of_le_one_right hd hu.2.1]
  refine ⟨⟨exp_pos _, hX⟩, hzX, ?_⟩
  change X+Y-z*X*Y ≤ 1
  rcases lt_or_ge z 1 with h | h
  · have hx1 := edge_lt_one h hx hy
    have hy1 := edge_lt_one h hy hx
    have hu1 := edge_lt_one h hu hv
    have hv1 := edge_lt_one h hv hu
    have hlog : log (1-z) + (c*log x+d*log u) + (c*log y+d*log v) ≤
        (c*log (1-x)+d*log (1-u)) + (c*log (1-y)+d*log (1-v)) := by
      linarith only [mul_le_mul_of_nonneg_left (edge_log_le h hx hy) hc,
        mul_le_mul_of_nonneg_left (edge_log_le h hu hv) hd,
        congrArg (fun a : ℝ => a * log (1-z)) hs]
    have hp : (1-z)*X*Y ≤ (1-X)*(1-Y) := by
      have hex := exp_le_exp.mpr hlog
      rw [exp_add, exp_add, exp_log (sub_pos.mpr h), exp_add (c*log (1-x)+d*log (1-u))] at hex
      exact hex.trans (mul_le_mul
        (edge_compl_le ⟨hx.1.1,hx1⟩ ⟨hu.1.1,hu1⟩ hc hd hs)
        (edge_compl_le ⟨hy.1.1,hy1⟩ ⟨hv.1.1,hv1⟩ hc hd hs)
        (exp_pos _).le (sub_nonneg.mpr hX))
    linarith only [hp]
  · have hX0 : 0 ≤ X := (exp_pos _).le
    linarith only [mul_nonneg (sub_nonneg.mpr hzX) (sub_nonneg.mpr hY),
      mul_le_mul_of_nonneg_right h hX0]

theorem edge_big {z : ℝ} (hz : 1 ≤ z) : edge z (1/z) (1/z) := by
  have hz0 := zero_lt_one.trans_le hz
  have h : z*(1/z) = 1 := by field_simp
  have hle : 1/z ≤ 1 := (div_le_one₀ hz0).mpr hz
  exact ⟨⟨one_div_pos.mpr hz0, hle⟩, h.le, by rw [h, one_mul, add_sub_cancel_right]; exact hle⟩

theorem H_lower {z x y c d : ℝ} (hz : 0 ≤ z) (hz' : z < 1)
    (hx : edge z x y) (hy : edge z y x) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    H z c d ≤ -c*log x-d*log y := by
  have h₁ := edge_lt_one hz' hx hy
  have h₂ : 0 < 1-z*x := sub_pos.mpr ((mul_le_of_le_one_right hz hx.1.2).trans_lt hz')
  have h₃ : (1-z*x)/(1-x) ≤ 1/y := by
    rw [div_le_div_iff₀ (sub_pos.mpr h₁) hy.1.1]
    linarith only [hx.2.2]
  have hlog := log_le_log (div_pos h₂ (sub_pos.mpr h₁)) h₃
  rw [one_div, log_inv] at hlog
  unfold H
  refine le_trans (b := c*(-log x)+d*log ((1-z*x)/(1-x))) (csInf_le ?_ ?_) ?_
  · refine ⟨0, ?_⟩
    rintro r ⟨s, hs, rfl⟩
    have he := exp_lt_one_iff.mpr (neg_neg_of_pos hs)
    have hratio : 1 ≤ (1-z*exp (-s))/(1-exp (-s)) :=
      (one_le_div₀ (sub_pos.mpr he)).mpr
        (sub_le_sub le_rfl (mul_lt_of_lt_one_left (exp_pos _) hz').le)
    exact add_nonneg (mul_nonneg hc hs.le) (mul_nonneg hd (log_nonneg hratio))
  · refine ⟨-log x, neg_pos.mpr (log_neg hx.1.1 h₁), ?_⟩
    rw [neg_neg, exp_log hx.1.1]
  · linarith only [mul_le_mul_of_nonneg_left hlog hd]

theorem le_H {z c d t : ℝ} (hz : 0 ≤ z) (hz' : z < 1)
    (ht : ∀ x y, edge z x y → edge z y x → t ≤ -c*log x-d*log y) : t ≤ H z c d := by
  unfold H
  refine le_csInf ⟨_, 1, zero_lt_one, rfl⟩ ?_
  rintro r ⟨s, hs, rfl⟩
  let x := exp (-s)
  let y := (1-x)/(1-z*x)
  have hx : 0 < x := exp_pos _
  have hx1 : x < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hs)
  have hzx := (mul_le_of_le_one_right hz hx1.le).trans_lt hz'
  have h₁ := sub_pos.mpr hx1
  have h₂ := sub_pos.mpr hzx
  have hy : 0 < y := div_pos h₁ h₂
  have hy1 : y ≤ 1 := (div_le_one₀ h₂).mpr
    (sub_le_sub le_rfl (mul_lt_of_lt_one_left hx hz').le)
  have hzy := (mul_le_of_le_one_right hz hy1).trans hz'.le
  have he : y*(1-z*x) = 1-x := div_mul_cancel₀ _ h₂.ne'
  have hxy : edge z x y := ⟨⟨hx, hx1.le⟩, hzx.le, by linarith only [he]⟩
  have hyx : edge z y x := ⟨⟨hy, hy1⟩, hzy, by linarith only [he]⟩
  have h := ht x y hxy hyx
  have hlog : log x = -s := log_exp _
  change t ≤ c*s+d*log ((1-z*x)/(1-x))
  rw [log_div h₂.ne' h₁.ne']
  rw [hlog, show log y = log (1-x)-log (1-z*x) from log_div h₁.ne' h₂.ne'] at h
  linarith only [h]

theorem row_positive (hx : valid G θ x) (i : Fin n) :
    0 < ∏ j ∈ univ.filter (G i), x i j :=
  Finset.prod_pos fun j hj => (hx i j (mem_filter.mp hj).2).1.1

theorem loss_row (hx : valid G θ x) (a : Fin n → ℝ) (i : Fin n) :
    loss G a x i = Real.log (a i) - Real.log (∏ j ∈ univ.filter (G i), x i j) := by
  have hz : ∀ j ∈ univ.filter (G i), x i j ≠ 0 :=
    fun j hj => (hx i j (mem_filter.mp hj).2).1.1.ne'
  rw [loss, Real.log_prod hz, Finset.sum_neg_distrib, sub_eq_add_neg]

theorem mem_of_rows (ha : ∀ i, 0 < a i ∧ ¬ G i i) (hx : valid G θ x)
    {t : ℝ} (ht : 0 < t)
    (hb : ∀ i, t * a i ≤ ∏ j ∈ univ.filter (G i), x i j) : t ∈ levels G a θ := by
  refine ⟨x, fun i => t * a i / (∏ j ∈ univ.filter (G i), x i j), ht, hx, ?_⟩
  intro i
  have h := row_positive hx i
  exact ⟨⟨div_pos (mul_pos ht (ha i).1) h, (div_le_one h).mpr (hb i)⟩, div_mul_cancel₀ _ h.ne'⟩

theorem loss_mem (ha : ∀ i, 0 < a i ∧ ¬ G i i) (hx : valid G θ x)
    {B : ℝ} (hb : ∀ i, loss G a x i ≤ B) : Real.exp (-B) ∈ levels G a θ := by
  apply mem_of_rows ha hx (Real.exp_pos _)
  intro i
  rw [← Real.log_le_log_iff (mul_pos (Real.exp_pos (-B)) (ha i).1) (row_positive hx i),
    Real.log_mul (Real.exp_pos _).ne' (ha i).1.ne', Real.log_exp]
  have h := hb i
  rw [loss_row hx a i] at h
  linarith only [h]

theorem loss_eq (ha : ∀ i, 0 < a i ∧ ¬ G i i) {B : ℝ} {p : Fin n → ℝ}
    (ho : optimum G a θ (Real.exp (-B)) x p) (i : Fin n) :
    loss G a x i = B + Real.log (p i) := by
  have h := congrArg Real.log (ho.2.2 i).2
  rw [Real.log_mul (ho.2.2 i).1.1.ne' (row_positive ho.2.1 i).ne',
    Real.log_mul ho.1.ne' (ha i).1.ne', Real.log_exp] at h
  rw [loss_row ho.2.1 a i]
  linarith only [h]

theorem valid_seed (hg : ∀ i j, G i j → G j i ∧ 0 ≤ θ i j ∧ θ i j = θ j i) :
    valid G θ (fun i j => 1 / (2 + θ i j)) := by
  intro i j hij
  have h := (hg i j hij).2.1
  simp only [← (hg i j hij).2.2]
  have hd : 0 < 2 + θ i j := by linarith
  have hpos : 0 < 1 / (2 + θ i j) := one_div_pos.mpr hd
  have hhalf : 1 / (2 + θ i j) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨⟨hpos, by linarith⟩, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ hd]
    linarith
  · linarith only [hhalf, mul_nonneg (mul_nonneg h hpos.le) hpos.le]

theorem primal (hn : 0 < n) (ha : ∀ i, 0 < a i ∧ ¬ G i i)
    (hg : ∀ i j, G i j → G j i ∧ 0 ≤ θ i j ∧ θ i j = θ j i) :
    ∃ B : ℝ, IsGreatest (levels G a θ) (Real.exp (-B)) := by
  let X := Fin n → Fin n → ℝ
  let C : Set X := Set.univ.pi (fun _ => Set.univ.pi (fun _ => Set.Icc (0:ℝ) 1))
  let D : Set X := {y | ∀ i j, G i j → θ i j * y i j ≤ 1 ∧
    y i j + y j i - θ i j * y i j * y j i ≤ 1}
  have hc : IsCompact C :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
  have hd : IsClosed D := by
    unfold D
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro j
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro _
    have h1 : Continuous (fun y : X => θ i j * y i j) := by fun_prop
    have h2 : Continuous (fun y : X => y i j + y j i - θ i j * y i j * y j i) := by fun_prop
    exact IsClosed.inter (isClosed_le h1 continuous_const) (isClosed_le h2 continuous_const)
  let z := fun (y : X) i j => if G i j then y i j else 0
  have hz (y : X) (hy : valid G θ y) : z y ∈ C ∩ D := by
    constructor
    · intro i _ j _
      by_cases h : G i j
      · simpa [z,h] using show y i j ∈ Set.Icc (0:ℝ) 1 from
          ⟨(hy i j h).1.1.le, (hy i j h).1.2⟩
      · simp [z,h]
    · intro i j hij
      simpa [z,hij,(hg i j hij).1] using (hy i j hij).2
  have hzrow (y : X) (i : Fin n) :
      (∏ j ∈ univ.filter (G i), z y i j) = (∏ j ∈ univ.filter (G i), y i j) := by
    refine prod_congr rfl ?_
    intro j hj
    exact ite_eq_left (mem_filter.mp hj).2
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  let R := fun (i : Fin n) (y : X) => (∏ j ∈ univ.filter (G i), y i j) / a i
  let T : X → ℝ := fun y => univ.inf' hne (fun i => R i y)
  have ht : Continuous T := by
    apply Continuous.finset_inf'_apply (f := R) hne
    intro i _
    exact (continuous_finsetProd _ (fun j _ => by fun_prop)).div_const _
  let y₀ : X := fun i j => 1 / (2 + θ i j)
  have hv : valid G θ y₀ := valid_seed hg
  obtain ⟨y, hy, hmax⟩ := (hc.inter_right hd).exists_isMaxOn
    ⟨z y₀, hz y₀ hv⟩ ht.continuousOn
  have hpos : 0 < T y := by
    apply lt_of_lt_of_le _ (hmax (hz y₀ hv))
    apply (Finset.lt_inf'_iff hne).mpr
    intro i _
    dsimp [R]
    rw [hzrow]
    exact div_pos (row_positive hv i) (ha i).1
  have hrow (i : Fin n) : T y * a i ≤ ∏ j ∈ univ.filter (G i), y i j :=
    (le_div_iff₀ (ha i).1).mp (Finset.inf'_le (fun j => R j y) (mem_univ i))
  have hvalid : valid G θ y := by
    intro i j hij
    have hij' : y i j ∈ Set.Icc (0:ℝ) 1 := hy.1 i (Set.mem_univ i) j (Set.mem_univ j)
    refine ⟨⟨lt_of_le_of_ne hij'.1 ?_, hij'.2⟩, hy.2 i j hij⟩
    intro heq
    have hp := lt_of_lt_of_le (mul_pos hpos (ha i).1) (hrow i)
    exact hp.ne' (Finset.prod_eq_zero (mem_filter.mpr ⟨mem_univ j,hij⟩) heq.symm)
  refine ⟨-Real.log (T y), ?_⟩
  rw [neg_neg, Real.exp_log hpos]
  refine ⟨mem_of_rows ha hvalid hpos hrow, ?_⟩
  rintro t ⟨y',p,ho⟩
  apply le_trans _ (hmax (hz y' ho.2.1))
  apply Finset.le_inf' hne
  intro i _
  dsimp [R]
  rw [hzrow, le_div_iff₀ (ha i).1, ← (ho.2.2 i).2]
  exact mul_le_of_le_one_left (row_positive ho.2.1 i).le (ho.2.2 i).1.2

theorem separate {S : Set (Fin n → ℝ)} {B : ℝ} (hn : 0 < n)
    (hs : Convex ℝ S) (hd : ∀ y ∈ S, ¬ ∀ i, y i < B) :
    ∃ α : Fin n → ℝ, simplex α ∧ ∀ y ∈ S, B ≤ ∑ i, α i * y i := by
  let e : Fin n → Fin n → ℝ := fun i j => if i = j then 1 else 0
  have he (i j : Fin n) : 0 ≤ e i j := by
    unfold e
    split <;> norm_num
  rcases S.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨e ⟨0, hn⟩, ⟨he _, by simp [e]⟩, by simp⟩
  let T : Set (Fin n → ℝ) := {z | ∀ i, z i < B}
  have hc : Convex ℝ T := by
    intro z hz w hw a b' ha hb hab i
    exact (convex_Iio B) (hz i) (hw i) ha hb hab
  have ho : IsOpen T := by
    have hT : T = ⋂ i : Fin n, {z : Fin n → ℝ | z i < B} := by
      ext z
      simp [T]
    rw [hT]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const
  obtain ⟨f, u, hlt, hle⟩ := geometric_hahn_banach_open hc ho hs
    (Set.disjoint_left.mpr fun y hy hy' => hd y hy' hy)
  let z : Fin n → ℝ := fun _ => B-1
  have hz : f z < u := hlt z (fun _ => sub_lt_self _ zero_lt_one)
  let w : Fin n → ℝ := fun i => f (e i)
  have hw (i : Fin n) : 0 ≤ w i := by
    by_contra! hi
    let c := (u - f z) / (-w i)
    have hc' : 0 < c := div_pos (sub_pos.mpr hz) (neg_pos.mpr hi)
    have hzc : z - c • e i ∈ T := by
      intro j
      exact lt_of_le_of_lt (sub_le_self (z j) (mul_nonneg hc'.le (he i j)))
        (sub_lt_self _ zero_lt_one)
    have h := hlt _ hzc
    rw [map_sub, map_smul, smul_eq_mul] at h
    have hce : c * (-w i) = u - f z := div_mul_cancel₀ _ (neg_pos.mpr hi).ne'
    change c * (-f (e i)) = u - f z at hce
    linarith only [h, hce]
  have hf (y : Fin n → ℝ) : f y = ∑ i, w i * y i := by
    have h : (∑ i, y i • e i) = y := by
      ext j
      simp [Finset.sum_apply, e]
    calc
      f y = f (∑ i, y i • e i) := congrArg f h.symm
      _ = _ := by
        rw [map_sum]
        exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  let M := ∑ i, w i
  have hM : 0 < M := by
    by_contra! hm
    have hw0 (i : Fin n) : w i = 0 :=
      le_antisymm ((single_le_sum (f := w) (fun j _ => hw j) (mem_univ i)).trans hm) (hw i)
    have h := hz.trans_le (hle _ hy₀)
    simp [hf, hw0] at h
  have hB : B*M ≤ u := by
    by_contra! h
    have h' := hlt (fun _ => u/M) (fun _ => (div_lt_iff₀ hM).mpr h)
    rw [hf, ← sum_mul] at h'
    change M * (u/M) < u at h'
    rw [mul_div_cancel₀ _ hM.ne'] at h'
    exact lt_irrefl _ h'
  refine ⟨fun i => w i / M, ⟨fun i => div_nonneg (hw i) hM.le, ?_⟩, ?_⟩
  · simp_rw [div_eq_mul_inv]
    rw [← sum_mul, ← div_eq_mul_inv]
    exact div_self hM.ne'
  · intro y hy
    simp_rw [div_mul_eq_mul_div, div_eq_mul_inv]
    rw [← sum_mul, ← div_eq_mul_inv, ← hf, le_div_iff₀ hM]
    exact hB.trans (hle _ hy)

private theorem tri_row {p u v t : ℝ} (ht : 1/4 < t) (hp : p ≤ 1)
    (hu : 0 < u) (hv : 0 < v) (he : p*(u*v) = t) : 1 < u+v := by
  have hprod : 1/4 < u*v := by
    rw [← he] at ht
    exact ht.trans_le (mul_le_of_le_one_left (mul_pos hu hv).le hp)
  by_contra! h
  nlinarith only [hprod, sq_nonneg (u-v),
    mul_nonneg (add_pos hu hv).le (sub_nonneg.mpr h)]

theorem triangle :
    let G := fun i j : Fin 3 => i ≠ j
    IsGreatest (levels G (fun _ => 1) (fun _ _ => 0)) (1/4) ∧
    ∃ f : Fin 3 → Fin 3 → ℝ, (∀ i j, f i j=0 ∨ f i j=1) ∧
    (∀ i, (∑ j, f i j)/3=1/3) ∧ (∀ i j, G i j → (∑ k, f i k*f j k)=0) := by
  intro G
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine ⟨fun _ _ => 1/2, fun _ => 1, by norm_num, ?_, ?_⟩
    · intro i j _
      norm_num [edge]
    · intro i
      rw [Finset.prod_filter]
      fin_cases i <;> norm_num [G, Fin.prod_univ_succ]
  · rintro t ⟨x, p, _, hx, hp⟩
    by_contra! ht
    have he (i j : Fin 3) (h : i ≠ j) : x i j + x j i ≤ 1 := by
      simpa only [zero_mul, sub_zero] using (hx i j h).2.2
    have hpos (i j : Fin 3) (h : i ≠ j) : 0 < x i j := (hx i j h).1.1
    have h0 := (hp 0).2
    have h1 := (hp 1).2
    have h2 := (hp 2).2
    norm_num [G, Finset.prod_filter, Fin.prod_univ_succ] at h0 h1 h2
    have h0' := tri_row ht (hp 0).1.2 (hpos 0 1 (by decide)) (hpos 0 2 (by decide)) h0
    have h1' := tri_row ht (hp 1).1.2 (hpos 1 0 (by decide)) (hpos 1 2 (by decide)) h1
    have h2' := tri_row ht (hp 2).1.2 (hpos 2 0 (by decide)) (hpos 2 1 (by decide)) h2
    linarith only [h0', h1', h2', he 0 1 (by decide), he 0 2 (by decide), he 1 2 (by decide)]
  · refine ⟨fun i j => if i = j then 1 else 0, ?_, ?_, ?_⟩
    · intro i j
      by_cases h : i = j <;> simp [h]
    · intro i
      simp
    · intro i j h
      change i ≠ j at h
      simp [h]

def score (G : Fin n → Fin n → Prop) (a α : Fin n → ℝ) (x : Fin n → Fin n → ℝ) :=
  ∑ i, α i * loss G a x i

def charge (α : Fin n → ℝ) (x : Fin n → Fin n → ℝ) (i j : Fin n) :=
  -α i * log (x i j)

variable {α : Fin n → ℝ}

theorem score_split (G : Fin n → Fin n → Prop) (a α : Fin n → ℝ) (x : Fin n → Fin n → ℝ) :
    score G a α x = (∑ i, α i * log (a i)) +
      ∑ i, ∑ j ∈ univ.filter (G i), charge α x i j := by
  simp only [score, loss, charge, mul_add, mul_sum, mul_neg, neg_mul, sum_add_distrib]

theorem group_edges (ha : ∀ i : Fin n, ¬ G i i)
    (hg : ∀ i j, G i j → G j i ∧ 0 ≤ θ i j ∧ θ i j=θ j i)
    (f : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j ∈ univ.filter (G i), f i j) =
    (∑ i, ∑ j ∈ univ.filter (fun j => G i j ∧ 1 ≤ θ i j), f i j) +
    (∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ G i j ∧ θ i j < 1), (f i j + f j i)) := by
  let L := fun i j => if i < j ∧ G i j ∧ θ i j < 1 then f i j else 0
  let R := fun i j => if i < j ∧ G i j ∧ θ i j < 1 then f j i else 0
  have h (i j : Fin n) : (if G i j then f i j else 0) =
      (if G i j ∧ 1 ≤ θ i j then f i j else 0) + (L i j + R j i) := by
    by_cases g : G i j
    · have hij : i ≠ j := by rintro rfl; exact ha _ g
      obtain ⟨g', _, he⟩ := hg i j g
      rcases hij.lt_or_gt with h|h <;> rcases lt_or_ge (θ j i) 1 with t|t <;>
        simp [L,R,g,g',he,h,not_lt_of_ge h.le,t,not_lt_of_ge, not_le]
    · have g' : ¬ G j i := fun e => g (hg j i e).1
      simp [L,R,g,g']
  have hr : (∑ i, ∑ j, R j i) = ∑ i, ∑ j, R i j := sum_comm
  simp only [sum_filter, h, sum_add_distrib, hr, L, R]

theorem score_group (ha : ∀ i, 0 < a i ∧ ¬ G i i)
    (hg : ∀ i j, G i j → G j i ∧ 0 ≤ θ i j ∧ θ i j=θ j i)
    (α : Fin n → ℝ) (x : Fin n → Fin n → ℝ) :
    score G a α x =
      ((∑ i, α i * log (a i)) +
      ∑ i, ∑ j ∈ univ.filter (fun j => G i j ∧ 1 ≤ θ i j), charge α x i j) +
      ∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ G i j ∧ θ i j < 1),
        (charge α x i j + charge α x j i) := by
  rw [score_split, group_edges (fun i => (ha i).2) hg, add_assoc]

theorem F_split (G : Fin n → Fin n → Prop) (a : Fin n → ℝ) (θ : Fin n → Fin n → ℝ)
    (α : Fin n → ℝ) :
    F G a θ α =
      ((∑ i, α i * log (a i)) +
      ∑ i, ∑ j ∈ univ.filter (fun j => G i j ∧ 1 ≤ θ i j), α i * log (θ i j)) +
      ∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ G i j ∧ θ i j < 1), H (θ i j) (α i) (α j) := by
  simp only [F, b, mul_add, mul_sum, sum_add_distrib]

theorem big_le {z u c : ℝ} (hz : 1 ≤ z) (hu : 0 < u) (hzu : z*u ≤ 1) (hc : 0 ≤ c) :
    c * log z ≤ -c * log u := by
  have hz' := lt_of_lt_of_le zero_lt_one hz
  have hh := log_nonpos (mul_nonneg hz'.le hu.le) hzu
  rw [log_mul hz'.ne' hu.ne'] at hh
  rw [neg_mul, ← mul_neg]
  exact mul_le_mul_of_nonneg_left (by linarith) hc

theorem local_min (hg : ∀ i j, G i j → G j i ∧ 0 ≤ θ i j ∧ θ i j=θ j i)
    (hx : valid G θ x) (hm : ∀ y, valid G θ y → score G a α x ≤ score G a α y)
    (i j : Fin n) (hij : i ≠ j) (g : G i j) (u v : ℝ)
    (hu : edge (θ i j) u v) (hv : edge (θ i j) v u) :
    charge α x i j + charge α x j i ≤ -α i * log u - α j * log v := by
  obtain ⟨g',_,hθ⟩ := hg i j g
  let y := fun r s => if r = i ∧ s = j then u else if r = j ∧ s = i then v else x r s
  have hy : valid G θ y := by
    intro r s gr
    by_cases h : r = i ∧ s = j
    · rcases h with ⟨rfl,rfl⟩
      simpa [y,hij,hij.symm] using hu
    by_cases k : r = j ∧ s = i
    · rcases k with ⟨rfl,rfl⟩
      simpa [y,hij,hij.symm, hθ] using hv
    have h' : ¬ (s = j ∧ r = i) := fun e => h e.symm
    have k' : ¬ (s = i ∧ r = j) := fun e => k e.symm
    simpa only [y, ite_eq_right h, ite_eq_right k, ite_eq_right h', ite_eq_right k'] using hx r s gr
  let A := -α i * log u - charge α x i j
  let D := -α j * log v - charge α x j i
  have diff (r s : Fin n) : charge α y r s - charge α x r s =
      (if r = i then if s = j then A else 0 else 0) +
      (if r = j then if s = i then D else 0 else 0) := by
    by_cases ri : r = i
    · subst r
      by_cases sj : s = j <;> simp [A, charge, y, hij, sj]
    by_cases rj : r = j
    · subst r
      by_cases si : s = i <;> simp [D, charge, y, hij.symm, si]
    simp [charge,y,ri,rj]
  have row (r : Fin n) : (∑ s ∈ univ.filter (G r), (charge α y r s - charge α x r s)) =
      (if r = i then A else 0) + (if r = j then D else 0) := by
    simp only [diff, sum_add_distrib]
    congr 1
    · by_cases h : r = i
      · subst r; simp [g]
      · simp [h]
    · by_cases h : r = j
      · subst r; simp [g']
      · simp [h]
  have hh := hm y hy
  rw [score_split, score_split, add_le_add_iff_left, ← sub_nonneg, ← sum_sub_distrib] at hh
  simp only [← sum_sub_distrib, row, sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at hh
  unfold A D at hh
  linarith only [hh]

theorem pair_bound (hg : ∀ i j, G i j → G j i ∧ 0 ≤ θ i j ∧ θ i j=θ j i)
    (hx : valid G θ x) (hα : simplex α) (i j : Fin n) (g : G i j) (hz : θ i j < 1) :
    H (θ i j) (α i) (α j) ≤ charge α x i j + charge α x j i := by
  obtain ⟨g', hn, he⟩ := hg i j g
  have hr := hx j i g'
  rw [← he] at hr
  simpa only [charge, neg_mul, sub_eq_add_neg] using
    H_lower hn hz (hx i j g) hr (hα.1 i) (hα.1 j)

theorem weak (ha : ∀ i, 0 < a i ∧ ¬ G i i)
    (hg : ∀ i j, G i j → G j i ∧ 0 ≤ θ i j ∧ θ i j=θ j i)
    (hα : simplex α) (hx : valid G θ x) :
    F G a θ α ≤ score G a α x := by
  rw [F_split, score_group ha hg]
  refine add_le_add (add_le_add le_rfl (sum_le_sum ?_)) (sum_le_sum ?_)
  · intro i _
    apply sum_le_sum
    intro j hj
    obtain ⟨g,hz⟩ := (mem_filter.mp hj).2
    exact big_le hz (hx i j g).1.1 (hx i j g).2.1 (hα.1 i)
  · intro i _
    apply sum_le_sum
    intro j hj
    obtain ⟨_,g,hz⟩ := (mem_filter.mp hj).2
    exact pair_bound hg hx hα i j g hz

theorem minimum_cases (ha : ∀ i, 0 < a i ∧ ¬ G i i)
    (hg : ∀ i j, G i j → G j i ∧ 0 ≤ θ i j ∧ θ i j=θ j i)
    (hα : simplex α) (hx : valid G θ x)
    (hm : ∀ y, valid G θ y → score G a α x ≤ score G a α y) :
    (∀ i j, G i j → 1 ≤ θ i j → charge α x i j = α i * log (θ i j)) ∧
    (∀ i j, G i j → θ i j < 1 → charge α x i j + charge α x j i = H (θ i j) (α i) (α j)) := by
  have ne (i j : Fin n) (g : G i j) : i ≠ j := by rintro rfl; exact (ha i).2 g
  constructor
  · intro i j g hz
    obtain ⟨g',_,he⟩ := hg i j g
    have bound := local_min hg hx hm i j (ne i j g) g _ _ (edge_big hz) (edge_big hz)
    rw [one_div,log_inv] at bound
    have hi := big_le hz (hx i j g).1.1 (hx i j g).2.1 (hα.1 i)
    have hj := big_le (show 1 ≤ θ j i by rwa [← he]) (hx j i g').1.1 (hx j i g').2.1 (hα.1 j)
    rw [← he] at hj
    unfold charge at bound ⊢
    linarith only [hi,hj,bound]
  · intro i j g hz
    exact le_antisymm (le_H (hg i j g).2.1 hz (local_min hg hx hm i j (ne i j g) g))
      (pair_bound hg hx hα i j g hz)

theorem minimum_eq (ha : ∀ i, 0 < a i ∧ ¬ G i i)
    (hg : ∀ i j, G i j → G j i ∧ 0 ≤ θ i j ∧ θ i j=θ j i)
    (hα : simplex α) (hx : valid G θ x)
    (hm : ∀ y, valid G θ y → score G a α x ≤ score G a α y) :
    F G a θ α = score G a α x := by
  obtain ⟨hh,hl⟩ := minimum_cases ha hg hα hx hm
  rw [F_split, score_group ha hg]
  symm
  refine congrArg₂ (· + ·) (congrArg (_ + ·) (sum_congr rfl ?_)) (sum_congr rfl ?_)
  · intro i _
    apply sum_congr rfl
    intro j hj
    exact hh i j (mem_filter.mp hj).2.1 (mem_filter.mp hj).2.2
  · intro i _
    apply sum_congr rfl
    intro j hj
    exact hl i j (mem_filter.mp hj).2.2.1 (mem_filter.mp hj).2.2.2

theorem loss_convex (a : Fin n → ℝ)
    (hg : ∀ i j, G i j → G j i ∧ 0 ≤ θ i j ∧ θ i j=θ j i) :
    Convex ℝ {w | ∃ x, valid G θ x ∧ loss G a x = w} := by
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ c d hc hd he
  let x := fun i j => exp (c * log (u i j) + d * log (v i j))
  refine ⟨x, ?_, ?_⟩
  · intro i j g
    obtain ⟨g',h,e⟩ := hg i j g
    have h₁ := hu j i g'
    have h₂ := hv j i g'
    rw [← e] at h₁ h₂
    exact edge_mix h (hu i j g) h₁ (hv i j g) h₂ hc hd he
  · funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, loss, x, log_exp, sum_neg_distrib,
      sum_add_distrib, ← mul_sum]
    linarith only [congrArg (fun z => z * log (a i)) he]

theorem support (hn : 0 < n) (ha : ∀ i, 0 < a i ∧ ¬ G i i)
    (hg : ∀ i j, G i j → G j i ∧ 0 ≤ θ i j ∧ θ i j=θ j i)
    {B : ℝ} (ht : IsGreatest (levels G a θ) (exp (-B))) :
    ∃ α, simplex α ∧ ∀ y, valid G θ y → B ≤ score G a α y := by
  have hd : ∀ w ∈ {w | ∃ x, valid G θ x ∧ loss G a x = w}, ¬ ∀ i, w i < B := by
    rintro _ ⟨x,hx,rfl⟩ h
    have ne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩,mem_univ _⟩
    obtain ⟨i,_,hi⟩ := exists_max_image univ (loss G a x) ne
    have hmem := loss_mem ha hx (B := loss G a x i) (fun j => hi j (mem_univ j))
    exact (exp_lt_exp.mpr (neg_lt_neg (h i))).not_ge (ht.2 hmem)
  obtain ⟨α,hα,h⟩ := separate hn (loss_convex a hg) hd
  exact ⟨α,hα,fun y hy => h _ ⟨y,hy,rfl⟩⟩

theorem score_bound (ha : ∀ i, 0 < a i ∧ ¬ G i i)
    {B : ℝ} {p : Fin n → ℝ} (ho : optimum G a θ (exp (-B)) x p) (hα : simplex α) :
    score G a α x ≤ B ∧ (B ≤ score G a α x → ∀ i, 0 < α i → p i = 1) := by
  have hh (i : Fin n) (_ : i ∈ univ) : α i * loss G a x i ≤ α i * B := by
    apply mul_le_mul_of_nonneg_left _ (hα.1 i)
    rw [loss_eq ha ho]
    exact add_le_of_nonpos_right (log_nonpos (ho.2.2 i).1.1.le (ho.2.2 i).1.2)
  have eq : (∑ i, α i * B) = B := by rw [← sum_mul, hα.2, one_mul]
  have hs : score G a α x ≤ B := (sum_le_sum hh).trans_eq eq
  refine ⟨hs, ?_⟩
  intro hb i hi
  have e := (sum_eq_sum_iff_of_le hh).mp ((hs.antisymm hb).trans eq.symm) i (mem_univ _)
  have he := mul_left_cancel₀ hi.ne' e
  rw [loss_eq ha ho] at he
  have hlog : log (p i) = log 1 := by rw [log_one]; linarith
  exact log_injOn_pos (ho.2.2 i).1.1 (show (0:ℝ) < 1 from zero_lt_one) hlog

theorem finish (hn : 0 < n) (ha : ∀ i, 0 < a i ∧ ¬ G i i)
    (hg : ∀ i j, G i j → G j i ∧ 0 ≤ θ i j ∧ θ i j=θ j i) :
    ∃ B, IsGreatest {v | ∃ α, simplex α ∧ v=F G a θ α} B ∧
      IsGreatest (levels G a θ) (exp (-B)) ∧
      ∀ α, simplex α → F G a θ α=B →
      ∀ x p, optimum G a θ (exp (-B)) x p →
      (∀ i, 0 < α i → p i=1 ∧ ∀ j, G i j → 1 ≤ θ i j → x i j=1/θ i j) ∧
      (∀ i j, G i j → θ i j < 1 →
        -α i*log (x i j)-α j*log (x j i)=H (θ i j) (α i) (α j)) := by
  obtain ⟨B,ht⟩ := primal hn ha hg
  obtain ⟨x,p,ho⟩ := ht.1
  refine ⟨B, ⟨?_,?_⟩, ht, ?_⟩
  · obtain ⟨α,hα,h⟩ := support hn ha hg ht
    have hs := (score_bound ha ho hα).1
    have hm := fun y hy => hs.trans (h y hy)
    exact ⟨α,hα,(hs.antisymm (h x ho.2.1)).symm.trans
      (minimum_eq ha hg hα ho.2.1 hm).symm⟩
  · rintro _ ⟨β,hβ,rfl⟩
    exact (weak ha hg hβ ho.2.1).trans (score_bound ha ho hβ).1
  · intro α hα he y r hy
    obtain ⟨hb,hp⟩ := score_bound ha hy hα
    have hlow (z) (hz : valid G θ z) : B ≤ score G a α z :=
      he.symm.le.trans (weak ha hg hα hz)
    have hm := fun z hz => hb.trans (hlow z hz)
    obtain ⟨hh,hl⟩ := minimum_cases ha hg hα hy.2.1 hm
    constructor
    · intro i hi
      refine ⟨hp (hlow y hy.2.1) i hi, ?_⟩
      intro j g hz
      have h := hh i j g hz
      unfold charge at h
      rw [neg_mul, ← mul_neg] at h
      have heq := mul_left_cancel₀ hi.ne' h
      have hlog : log (y i j) = log (1/θ i j) := by rw [one_div,log_inv, ← heq, neg_neg]
      exact log_injOn_pos (hy.2.1 i j g).1.1 (one_div_pos.mpr (zero_lt_one.trans_le hz)) hlog
    · intro i j g hz
      simpa only [charge, neg_mul, sub_eq_add_neg] using hl i j g hz

end Flags
end

theorem Conjectures.TwinPrimes.SharpRatesForRandomFlagsOnGraphEdges : (by
  classical
  exact
    let optimum := fun {n : ℕ} (G : Fin n → Fin n → Prop) (a : Fin n → ℝ) (θ : Fin n → Fin n → ℝ)
     (t : ℝ) (x : Fin n → Fin n → ℝ) (p : Fin n → ℝ) =>
     0 < t ∧ (∀ i j, G i j → x i j ∈ Set.Ioc (0:ℝ) 1 ∧ θ i j*x i j ≤ 1 ∧ x i j+x j i-θ i j*x i j*x j i ≤ 1) ∧
     ∀ i, p i ∈ Set.Ioc (0:ℝ) 1 ∧ p i*(∏ j ∈ Finset.univ.filter (G i), x i j)=t*a i
    let levels := fun {n : ℕ} G (a : Fin n → ℝ) θ => {t | ∃ x p, optimum G a θ t x p}
    (∀ (n : ℕ) (G : Fin n → Fin n → Prop) (a : Fin n → ℝ) (θ : Fin n → Fin n → ℝ),
     0 < n → (∀ i, 0 < a i ∧ ¬ G i i) → (∀ i j, G i j → G j i ∧ 0 ≤ θ i j ∧ θ i j=θ j i) →
     let H := fun z c d : ℝ => sInf {r : ℝ | ∃ s : ℝ, 0 < s ∧ r=c*s+d*Real.log ((1-z*Real.exp (-s))/(1-Real.exp (-s)))}
     let b := fun i => Real.log (a i)+∑ j ∈ Finset.univ.filter (fun j => G i j ∧ 1 ≤ θ i j), Real.log (θ i j)
     let simplex := fun α : Fin n → ℝ => (∀ i, 0 ≤ α i) ∧ (∑ i, α i)=1
     let F := fun α : Fin n → ℝ => (∑ i, α i*b i)+
      (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j ∧ G i j ∧ θ i j < 1), H (θ i j) (α i) (α j))
     ∃ B, IsGreatest {v | ∃ α, simplex α ∧ v=F α} B ∧
     let t := Real.exp (-B)
     IsGreatest (levels G a θ) t ∧ ∀ α, simplex α → F α=B →
     ∀ x p, optimum G a θ t x p →
     (∀ i, 0 < α i → p i=1 ∧ ∀ j, G i j → 1 ≤ θ i j → x i j=1/θ i j) ∧
     (∀ i j, G i j → θ i j < 1 → -α i*Real.log (x i j)-α j*Real.log (x j i)=H (θ i j) (α i) (α j))) ∧
    let G := fun i j : Fin 3 => i ≠ j
    IsGreatest (levels G (fun _ => 1) (fun _ _ => 0)) (1/4) ∧
    ∃ f : Fin 3 → Fin 3 → ℝ, (∀ i j, f i j=0 ∨ f i j=1) ∧
    (∀ i, (∑ j, f i j)/3=1/3) ∧ (∀ i j, G i j → (∑ k, f i k*f j k)=0)) := by
  classical
  intro optimum levels
  constructor
  · intro n G a θ hn ha hg
    exact Flags.finish (G := G) (a := a) (θ := θ) hn ha hg
  · exact Flags.triangle
