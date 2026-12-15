import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C047Mellin
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C053Direct

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.MarkedArithmetic.Collisions
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open OAI.Erdos3
open scoped BigOperators

variable {s D : ℕ} [NeZero D]

abbrev Vertex (s : ℕ) := Fin s → Bool

@[simp] lemma card_vertex (s : ℕ) : Fintype.card (Vertex s) = 2^s := by
  simp [Vertex]

lemma cube_add {G : Type} [AddCommGroup G] (h k : Fin s → G) (ω : Vertex s) :
    cubeShift (h+k) ω = cubeShift h ω + cubeShift k ω := by
  unfold cubeShift
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.add_apply]
  split <;> simp

lemma cube_one {G : Type} [AddCommGroup G] (i : Fin s) (t : G) (ω : Vertex s) :
    cubeShift (Pi.single i t) ω = if ω i then t else 0 := by
  unfold cubeShift
  rw [sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

def clash (ω η : Vertex s) (h : Fin s → ZMod D) : ℝ :=
  if ω ≠ η ∧ cubeShift h ω = cubeShift h η then 1 else 0

lemma shift_clash {ω η : Vertex s} {i : Fin s} (hi : ω i ≠ η i) (h : Fin s → ZMod D) :
    (𝔼 t : ZMod D, clash ω η (h + Pi.single i t)) = (D:ℝ)⁻¹ := by
  have hn : ω ≠ η := fun he => hi (congrFun he i)
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  simp only [clash,hn,ne_eq,not_false_eq_true,true_and,cube_add,cube_one]
  cases hω : ω i <;> cases hη : η i
  · exact (hi (hω.trans hη.symm)).elim
  · simp only [Bool.false_eq_true,↓reduceIte,add_zero,← sub_eq_iff_eq_add']
    simp [one_div]
  · simp only [Bool.false_eq_true,↓reduceIte,add_zero,← eq_sub_iff_add_eq']
    simp [one_div]
  · exact (hi (hω.trans hη.symm)).elim

lemma mean_translate {G B : Type} [AddCommGroup G] [Fintype G] [Fintype B] [Nonempty B]
    (f : G → ℝ) (v : B → G) (c : ℝ) (h : ∀ x, (𝔼 b, f (x + v b)) = c) :
    (𝔼 x, f x) = c := by
  have he (b : B) : (𝔼 x, f (x+v b)) = 𝔼 x, f x :=
    Fintype.expect_equiv (Equiv.addRight (v b)) (fun x => f (x+v b)) f (fun _ => rfl)
  have he' : (𝔼 b, 𝔼 x, f (x+v b)) = c := by
    rw [expect_comm]
    simp only [h,Fintype.expect_const]
  simpa only [he,Fintype.expect_const] using he'

lemma expect_clash (ω η : Vertex s) :
    (𝔼 h : Fin s → ZMod D, clash ω η h) ≤ (D:ℝ)⁻¹ := by
  by_cases he : ω = η
  · subst η
    simp [clash]
  · obtain ⟨i,hi⟩ : ∃ i, ω i ≠ η i := by
      by_contra! h
      exact he (funext h)
    exact (mean_translate (fun h : Fin s → ZMod D => clash ω η h)
      (fun t : ZMod D => Pi.single i t) _ (shift_clash hi)).le

def collisions (h : Fin s → ZMod D) : ℝ :=
  ∑ ω : Vertex s, ∑ η : Vertex s, clash ω η h

omit [NeZero D] in
lemma collisions_nonneg (h : Fin s → ZMod D) : 0 ≤ collisions h :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold clash; split <;> simp

omit [NeZero D] in
lemma collision_one {h : Fin s → ZMod D} (hbad : ¬ Function.Injective (cubeShift h)) :
    1 ≤ collisions h := by
  unfold Function.Injective at hbad
  push Not at hbad
  obtain ⟨ω,η,he,hn⟩ := hbad
  have hc (ω η : Vertex s) : 0 ≤ clash ω η h := by unfold clash; split <;> simp
  exact (show 1 ≤ clash ω η h by simp [clash,hn,he]).trans
    ((single_le_sum (fun η _ => hc ω η) (mem_univ η)).trans
      (single_le_sum (fun ω _ => sum_nonneg fun η _ => hc ω η) (mem_univ ω)))

lemma expect_collisions (s D : ℕ) [NeZero D] :
    (𝔼 h : Fin s → ZMod D, collisions h) ≤ (2:ℝ)^s * (2^s * (D:ℝ)⁻¹) := by
  unfold collisions
  simp only [expect_sum_comm]
  apply (sum_le_sum (fun ω _ => sum_le_sum (fun η _ => expect_clash (D:=D) ω η))).trans
  simp

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Cube
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open OAI.Erdos3
open scoped BigOperators
variable {s D M : ℕ} [NeZero D]

lemma conj_real (j : ℕ) (x : ℝ) : conjugationPower j x = (x:ℂ) := by
  induction j with
  | zero => rfl
  | succ j ih => simp [conjugationPower,ih]

lemma gowers_real (s : ℕ) (f : ZMod D → ℝ) :
    gowersNorm (s+1) (fun x => (f x:ℂ)) ^ (2^(s+1)) =
      𝔼 h : Fin (s+1) → ZMod D, 𝔼 x, ∏ ω : Vertex (s+1), f (x + cubeShift h ω) := by
  rw [gowersNorm_pow,← mixedGowersMoment_const,mixedGowersMoment_eq_expect_cube]
  simp only [mixedCubeProduct,conj_real,← Complex.ofReal_prod,expect_re,Complex.ofReal_re]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}
variable {P U H N L : ℝ}

def v (A : ι → Finset ℕ) (a : ℤ) (x : ℤ) : ℂ := centered A (a+x)

def pad (A : ι → Finset ℕ) (M : ℕ) (a : ℤ) (x : ZMod D) : ℝ :=
  if x.val < M then centered A (a+x.val) else 0

lemma padded_v (A : ι → Finset ℕ) (M : ℕ) (a : ℤ) :
    Direct.padded D M (v A a) = (fun x : ZMod D => (pad A M a x:ℂ)) := by
  funext x
  unfold Direct.padded pad v
  split <;> simp

def cubeCost (s K n : ℕ) (U H N L d : ℝ) :=
  2^(2^s) * budget (2^s) K n U H N L d

omit [Fintype ι] [DecidableEq ι] in
lemma Data.cube_nonneg (h : Data A P U H N) (s K n : ℕ) (hL : 0 ≤ L)
    {d : ℝ} (hd : 0 ≤ d) : 0 ≤ cubeCost s K n U H N L d :=
  mul_nonneg (by positivity) (h.budget_nonneg _ _ _ hL hd)

omit [NeZero D] in
lemma val_diff (x y : ZMod D) (M : ℕ) (hx : x.val < M) (hy : y.val < M)
    (hM : (M:ℝ) ≤ Real.exp L) :
    (((x.val:ℤ)-y.val).natAbs:ℝ) ≤ Real.exp L :=
  le_trans (Nat.cast_le.mpr (show ((x.val:ℤ)-y.val).natAbs ≤ M by omega)) hM

lemma Data.cube_sum (h : Data A P U H N) {K : ℕ} (hK : 2^s*Fintype.card ι ≤ K) (hL : 0 ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (a : ℤ) (n : ℕ) (g : Fin s → ZMod D) (x : ZMod D) :
    (∑ t ∈ range n, ∏ ω : Vertex s, pad A M (a+t) (x + cubeShift g ω)) ≤
      cubeCost s K n U H N L P⁻¹ + collisions g * cubeCost s K n U H N L 1 := by
  have h0 := h.cube_nonneg s K n hL zero_le_one
  have h1 := h.cube_nonneg s K n hL (inv_nonneg.mpr (zero_le_one.trans h.ppos))
  have h2 := mul_nonneg (collisions_nonneg g) h0
  by_cases hall : ∀ ω : Vertex s, (x + cubeShift g ω).val < M
  · let z (ω : Vertex s) : ℤ := (x + cubeShift g ω).val
    have he : (∑ t ∈ range n, ∏ ω : Vertex s, pad A M (a+t) (x + cubeShift g ω)) =
        centeredSum A z a n := by simp only [pad,hall,↓reduceIte,centeredSum,z]
    rw [he]
    apply (le_abs_self _).trans
    have hK' : Fintype.card (Vertex s × ι) ≤ K := by simpa using hK
    by_cases hi : Function.Injective (cubeShift g)
    · have hz : Function.Injective z := by
        intro i j hij
        apply hi
        apply add_left_cancel (a:=x)
        exact ZMod.val_injective _ (Int.ofNat_inj.mp hij)
      have hu := h.centered_distinct (card_vertex s).le hK' hL z hz
        (fun i j => val_diff _ _ M (hall i) (hall j) hM) a n
      rw [card_vertex] at hu
      exact hu.trans (le_add_of_nonneg_right h2)
    · have hu := h.centered_upper (R:=2^s) hK' hL z a n
      rw [card_vertex] at hu
      exact hu.trans ((le_mul_of_one_le_left h0 (collision_one hi)).trans
        (le_add_of_nonneg_left h1))
  · push Not at hall
    obtain ⟨ω,hω⟩ := hall
    have he (t : ℕ) : (∏ i : Vertex s, pad A M (a+t) (x + cubeShift g i)) = 0 :=
      prod_eq_zero (mem_univ ω) (ite_eq_right (not_lt.mpr hω))
    simp only [he,sum_const_zero]
    exact add_nonneg h1 h2

/-- Expected power on a cyclic group. The exceptional term costs at most
the number of ordered vertex pairs divided by the group size. -/
def powerCost (s K n D : ℕ) (P U H N L : ℝ) :=
  cubeCost s K n U H N L P⁻¹ +
    ((2:ℝ)^s * (2^s * (D:ℝ)⁻¹)) * cubeCost s K n U H N L 1

theorem Data.gowers_sum (h : Data A P U H N) {K : ℕ}
    (hK : 2^(s+1)*Fintype.card ι ≤ K) (hL : 0 ≤ L) (hM : (M:ℝ) ≤ Real.exp L)
    (a : ℤ) (n D : ℕ) [NeZero D] :
    (∑ t ∈ range n, gowersNorm (s+1) (Direct.padded D M (v A (a+t))) ^ (2^(s+1))) ≤
      powerCost (s+1) K n D P U H N L := by
  simp only [padded_v,gowers_real,← expect_sum_comm]
  let F (g : Fin (s+1) → ZMod D) := cubeCost (s+1) K n U H N L P⁻¹ +
    collisions g * cubeCost (s+1) K n U H N L 1
  apply le_trans (b:=𝔼 g : Fin (s+1) → ZMod D, F g)
  · apply expect_le_expect
    intro g _
    apply expect_le univ_nonempty
    intro x _
    exact h.cube_sum hK hL hM a n g x
  · unfold F powerCost
    rw [expect_add_distrib,Fintype.expect_const,← expect_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (expect_collisions _ _) (h.cube_nonneg _ _ _ hL zero_le_one))

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Sliding
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open OAI.Erdos3
open scoped BigOperators

/-- Local moment on one translated test interval. -/
def power (M k : ℕ) (v : ℤ → ℂ) : ℝ :=
  𝔼 x ∈ Ico 0 (M:ℤ), ‖v x‖^k

def corr (M : ℕ) (v f : ℤ → ℂ) : ℝ :=
  ‖finiteCorrelation (Ico 0 (M:ℤ)) v f‖

lemma corr_le {M : ℕ} [NeZero M] (v f : ℤ → ℂ)
    (hf : ∀ x ∈ Ico 0 (M:ℤ), ‖f x‖ ≤ 1) {θ : ℝ} (hθ : 0 < θ) :
    corr M v f ≤ θ * power M 2 v + θ⁻¹ := by
  have hs : (Ico 0 (M:ℤ)).Nonempty :=
    ⟨0,mem_Ico.mpr ⟨le_rfl,by exact_mod_cast NeZero.pos M⟩⟩
  unfold corr power finiteCorrelation
  rw [mul_expect,← expect_const hs θ⁻¹,← expect_add_distrib]
  refine (RCLike.norm_expect_le (K:=ℂ)).trans ?_
  apply expect_le_expect
  intro x hx
  rw [norm_mul,norm_star]
  refine (mul_le_of_le_one_right (norm_nonneg _) (hf x hx)).trans ?_
  apply le_of_mul_le_mul_left _ hθ
  rw [mul_add,mul_inv_cancel₀ hθ.ne']
  nlinarith only [sq_nonneg (θ*‖v x‖-1/2)]

lemma scalar_markov {x b y z θ t r w : ℝ} (k : ℕ)
    (hb : 0 ≤ b) (ht : 0 < t) (hr : 0 < r) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hw : 0 ≤ w) (hθ : 0 < θ) (h : x ≤ θ*w+θ⁻¹)
    (hdet : y ≤ t → b ≤ x → r ≤ z) :
    x ≤ b + θ*w + θ⁻¹ * (t⁻¹*y + (r^k)⁻¹*z^k) := by
  have ht' : 0 ≤ t⁻¹*y := by positivity
  have hr' : 0 ≤ (r^k)⁻¹*z^k := by positivity
  by_cases hbx : x ≤ b
  · exact hbx.trans ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity)))
  have hone : 1 ≤ t⁻¹*y + (r^k)⁻¹*z^k := by
    by_cases hyt : y ≤ t
    · apply le_add_of_nonneg_of_le ht'
      rw [le_inv_mul_iff₀ (by positivity),mul_one]
      exact pow_le_pow_left₀ hr.le (hdet hyt (not_le.mp hbx).le) _
    · apply le_add_of_le_of_nonneg _ hr'
      rw [le_inv_mul_iff₀ ht,mul_one]
      exact (not_le.mp hyt).le
  exact h.trans (add_le_add (le_add_of_nonneg_left hb)
    (le_mul_of_one_le_right (by positivity) hone))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}
variable {P U H N L : ℝ} {M D s K n k : ℕ}

lemma power_nonneg (M k : ℕ) (f : ℤ → ℂ) : 0 ≤ power M k f :=
  expect_nonneg (fun _ _ => by positivity)

def inputCost (i n k : ℕ) (U H N : ℝ) :=
  budget k (k*i) n U H N 0 1 + n

lemma Data.power_sum (h : Data A P U H N) (M : ℕ) [NeZero M]
    (k n : ℕ) (a : ℤ) :
    (∑ t ∈ range n, power M k (v A (a+t))) ≤ inputCost (Fintype.card ι) n k U H N := by
  unfold power
  rw [← expect_sum_comm]
  apply expect_le ⟨0,mem_Ico.mpr ⟨le_rfl,by exact_mod_cast NeZero.pos M⟩⟩
  intro x hx
  simp only [v,Complex.norm_real,Real.norm_eq_abs,add_right_comm a _ x]
  exact h.centered_pow k n (a+x)

/-- Detector implication required at one sliding interval. -/
def Detected (s D M k : ℕ) [NeZero D] (b t r : ℝ) (w f : ℤ → ℂ) : Prop :=
  (∀ x ∈ Ico 0 (M:ℤ), ‖f x‖ ≤ 1) ∧
    (power M k w ≤ t → b ≤ corr M w f → r ≤ gowersNorm (s+1) (Direct.padded D M w))

def slideCost (s K i n D k : ℕ) (P U H N L b t r θ : ℝ) : ℝ :=
  n*b + θ*inputCost i n 2 U H N +
    θ⁻¹ * (t⁻¹*inputCost i n k U H N +
      (r^(2^(s+1)))⁻¹ * powerCost (s+1) K n D P U H N L)

variable [NeZero D] [NeZero M] {b t r θ : ℝ}

theorem Data.sliding (h : Data A P U H N) (hK : 2^(s+1)*Fintype.card ι ≤ K)
    (hL : 0 ≤ L) (hM : (M:ℝ) ≤ Real.exp L) (hb : 0 ≤ b) (ht : 0 < t)
    (hr : 0 < r) (hθ : 0 < θ) (a : ℤ) (f : ℕ → ℤ → ℂ)
    (hf : ∀ j ∈ range n, Detected s D M k b t r (v A (a+j)) (f j)) :
    (∑ j ∈ range n, corr M (v A (a+j)) (f j)) ≤
      slideCost s K (Fintype.card ι) n D k P U H N L b t r θ := by
  have hv (j : ℕ) (hj : j ∈ range n) := scalar_markov (2^(s+1)) hb ht hr
    (power_nonneg M k (v A (a+j))) (gowersNorm_nonneg s (Direct.padded D M (v A (a+j))))
    (power_nonneg M 2 (v A (a+j))) hθ (corr_le _ _ (hf j hj).1 hθ) (hf j hj).2
  apply (sum_le_sum hv).trans
  simp only [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (h.power_sum M 2 n a) hθ.le))
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (h.power_sum M k n a) (by positivity))
        (mul_le_mul_of_nonneg_left (h.gowers_sum hK hL hM a n D) (by positivity)))
      (by positivity))

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Detector
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open OAI.Erdos3
open scoped BigOperators

def Allowed (d c M : ℕ) (p B : ℝ) (f : ℤ → ℂ) : Prop :=
  ∃ u : ℤ → ℂ, Direct.CyclicWitness d c p u ∧ (∀ x, ‖u x‖ ≤ 1) ∧
  ∃ q : ℕ, ∃ _h : NeZero q, ∃ w : ZMod q → ℂ,
    (∀ j, ‖w j‖ ≤ 1) ∧ (∑ j, ‖w j‖) ≤ Real.exp B ∧
    ∃ a b : ℕ, a ≤ b ∧ b ≤ M ∧
      f = fun x => u x * finiteIndicator (Ico (a:ℤ) (b:ℤ)) x * w (x:ZMod q)

lemma detector (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p B : ℝ, 0 ≤ p →
      ∀ D M : ℕ, ∀ [NeZero D] [NeZero M], 2*M ≤ D →
      ∀ A ε : ℝ, 1 ≤ A → 0 ≤ ε → ∀ k : ℕ,
      ∀ v f : ℤ → ℂ, Allowed d c M p B f →
      Detected d D M (2^(d+1)+k) (A * Real.exp (-p) + ε^(2^(d+1)))
        (ε^(2^(d+1)) * A^k) ((M:ℝ)/D*(A * Real.exp (-((p+C)^C+B))-2*ε)) v f := by
  obtain ⟨C,hC,hdet⟩ := Direct.exists_weighted_cyclic_transfer d hd c
  refine ⟨C,hC,?_⟩
  intro p B hp D M _ _ hMD A ε hA hε k v f hf
  obtain ⟨u,hu,hu',q,hq,w,hw,hw',a,b,hab,hb,rfl⟩ := hf
  refine ⟨?_,hdet p hp u hu hu' q w B hw hw' D M a b hMD hab hb v A ε k hA hε⟩
  intro x _
  rw [norm_mul,norm_mul]
  exact (mul_le_of_le_one_right (by positivity) (hw _)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (finiteIndicator_norm_le_one _ x)).trans (hu' x))

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Direct
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open OAI.Erdos3 Real
open scoped BigOperators

/-- All quantitative assumptions in one finite, readily checked predicate.
The truncation cap is exp(p/2); the higher moment index k may grow. -/
structure Feasible (d C i K M D n k : ℕ) (p B P U H N L : ℝ) : Prop where
  dimension : 2^(d+1)*i ≤ K
  length : 2*M ≤ D
  width : 0 ≤ L
  span : (M:ℝ) ≤ exp L
  sizes : Scales M D (2^(d+1)) k p ((p+C)^C+B)
  second : inputCost i n 2 U H N ≤ n*exp (p/16)
  high : inputCost i n (2^(d+1)+k) U H N ≤ n*exp (p*k/8)
  cube : powerCost (d+1) K n D P U H N L ≤ n*exp (-4*(↑(2^(d+1):ℕ):ℝ)*((p+C)^C+B))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}
variable {P U H N : ℝ}

theorem Data.direct (h : Data A P U H N) (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {K M D n k : ℕ} [NeZero M] [NeZero D] {p B L : ℝ},
      Feasible d C (Fintype.card ι) K M D n k p B P U H N L →
      ∀ (a : ℤ) (f : ℕ → ℤ → ℂ), (∀ j ∈ range n, Allowed d c M p B (f j)) →
      (∑ j ∈ range n, corr M (v A (a+j)) (f j)) ≤ 5*n*exp (-p/16) := by
  obtain ⟨C,hC,hdet⟩ := detector d hd c
  refine ⟨C,hC,?_⟩
  intro K M D n k _ _ p B L Hf a f hf
  let q := (p+C)^C+B
  have hp := Hf.sizes.p_pos
  have hA : 1 ≤ exp (p/2) := one_le_exp_iff.mpr (by positivity)
  have hc (j : ℕ) (hj : j ∈ range n) :=
    hdet p B hp.le D M Hf.length _ (exp (-q)) hA (exp_pos _).le k
      (v A (a+j)) (f j) (hf j hj)
  apply (h.sliding Hf.dimension Hf.width Hf.span
    (by positivity) (by positivity) Hf.sizes.rpos (exp_pos (-p/8)) a f hc).trans
  exact Hf.sizes.recombine (Nat.cast_nonneg n) Hf.second Hf.high Hf.cube

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Translate
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open OAI.Erdos3 Real Chowla.Levels
open scoped BigOperators

def AllowedOn (d c M : ℕ) (p B : ℝ) (x : ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ g, Allowed d c M p B g ∧ ∀ i ∈ range M, g i = star (f (x+i))

lemma allowed_zero (d c M : ℕ) {p B : ℝ} (_hp : 0 ≤ p) (_hB : 0 ≤ B) (x : ℕ) :
    AllowedOn d c M p B x (fun _ => 0) := by
  refine ⟨fun _ => 0,⟨fun _ => 0,?_,fun _ => by simp,1,inferInstance,fun _ => 0,
    fun _ => by simp, ?_,0,0,le_rfl,Nat.zero_le _,?_⟩,fun _ _ => by simp⟩
  · intro N _ f hf hl
    simp [finiteCorrelation] at hl
    exact ((exp_pos _).not_ge hl).elim
  · simp
    positivity
  · simp

lemma allowed_one (M : ℕ) {p : ℝ} (_hp : 0 ≤ p) (x : ℕ) :
    AllowedOn 1 1 M p 0 x (fun _ => 1) := by
  refine ⟨finiteIndicator (Ico 0 (M:ℤ)),⟨fun _ => 1,?_,fun _ => by simp,1,inferInstance,
    fun _ => 1,fun _ => by simp,?_,0,M,Nat.zero_le _,le_rfl,?_⟩,?_⟩
  · intro N _ f hf hl
    have hh : exp (-((p+8+(↑(1:ℕ):ℝ))^1)) ≤ exp (-(p+8)) := by
      rw [exp_le_exp,pow_one,Nat.cast_one]
      linarith
    simp only [finiteCorrelation,star_one,mul_one] at hl
    exact hh.trans (hl.trans (norm_expect_le_gowersNorm _ _))
  · simp
  · simp
  · intro i hi
    have hi' : (i:ℤ) ∈ Ico 0 (M:ℤ) :=
      mem_Ico.mpr ⟨by omega,by exact_mod_cast mem_range.mp hi⟩
    simp [finiteIndicator,hi']

lemma sum_Ico_nat (M : ℕ) (w : ℤ → ℂ) :
    (∑ x ∈ Ico 0 (M:ℤ), w x) = ∑ i ∈ range M, w i := by
  symm
  apply sum_bij (fun (i : ℕ) _ => (i:ℤ))
  · intro i hi
    exact mem_Ico.mpr ⟨by omega,by exact_mod_cast mem_range.mp hi⟩
  · intro i _ j _ e
    exact_mod_cast e
  · intro x hx
    obtain ⟨hx₁,hx₂⟩ := mem_Ico.mp hx
    exact ⟨x.toNat,mem_range.mpr (by omega),by omega⟩
  · exact fun _ _ => rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}

lemma corr_eq (A : ι → Finset ℕ) (x M : ℕ) (f : ℕ → ℂ) (g : ℤ → ℂ)
    (he : ∀ i ∈ range M, g i = star (f (x+i))) :
    (M:ℝ)*corr M (v A x) g =
      ‖∑ i ∈ range M, ((ρ A (↑(x+i):ℤ)-1:ℝ):ℂ)*f (x+i)‖ := by
  have hsize : #(Ico 0 (M:ℤ)) = M := by simp
  unfold corr finiteCorrelation
  rw [← show ‖(M:ℂ)‖ = M by simp,← norm_mul,
    ← show (↑(#(Ico 0 (M:ℤ))):ℂ) = M by rw [hsize], card_mul_expect,sum_Ico_nat]
  apply congrArg norm
  apply sum_congr rfl
  intro i hi
  simp only [he i hi,star_star,v,centered,Nat.cast_add]

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Criteria
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real

variable {T i n M k d C : ℕ} {P U H N L p B : ℝ}

/-- Arithmetic bounds suffice with the short cyclic group of size 2*M. -/
theorem Envelope.feasible (e : Envelope T i n P U H N L p)
    (hc : 2 ≤ C) (hb : 0 ≤ B)
    (hM : P ≤ M) (hm : (M:ℝ) ≤ exp L)
    (hP : exp (5*(↑(2^(d+1):ℕ):ℝ)*((p+C)^C+B)) ≤ P)
    (hT : 2^(d+1)+k ≤ T) (hk : 4*(↑(2^(d+1):ℕ):ℝ)*((p+C)^C+B) ≤ p*k) :
    Feasible d C i (2^(d+1)*i) M (2*M) n k p B P U H N L := by
  let q := (p+C)^C+B
  let R : ℕ := 2^(d+1)
  have hq : p ≤ q := by
    have hp : 1 ≤ p+C := by linarith only [e.big, Nat.cast_nonneg C (α:=ℝ)]
    exact ((le_add_of_nonneg_right (Nat.cast_nonneg C)).trans
      (le_self_pow₀ hp (by omega : C ≠ 0))).trans (le_add_of_nonneg_right hb)
  have hpp : 8 ≤ p := by linarith only [e.big]
  have hR : 2 ≤ R := by
    unfold R
    rw [pow_succ]
    have : 1 ≤ 2^d := Nat.one_le_two_pow
    omega
  have hk' : R ≤ k := by
    have he : (R:ℝ)*p ≤ R*q := mul_le_mul_of_nonneg_left hq (by positivity)
    have hz : 0 ≤ (R:ℝ)*p := mul_nonneg (by positivity) (by linarith)
    have hk0 : 4*(R:ℝ)*q ≤ p*k := hk
    have hrk : (R:ℝ) ≤ k := le_of_mul_le_mul_left
      (by linarith only [he,hz,hk0]) (by linarith only [hpp] : 0 < p)
    exact_mod_cast hrk
  have h1 : 1 ≤ M := by exact_mod_cast e.PP.trans hM
  have h2 : (2:ℝ) ≤ exp q := by linarith only [hpp,hq,add_one_le_exp q]
  have hs : Scales M (2*M) R k p q :=
    ⟨hpp,hq,by omega,hk,by omega,by
      push_cast
      linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg M)]⟩
  refine ⟨le_rfl,le_rfl,e.LL,hm,hs,e.second (by omega), e.high hT hR hk',?_⟩
  have hv := e.cube (show R ≤ T by omega) (show 1 ≤ R by omega) hq hP
    (hM.trans (Nat.cast_le.mpr (show M ≤ 2*M by omega)))
  rw [show (R:ℝ) = (2:ℝ)^(d+1) by simp [R]] at hv
  simpa only [R,q,powerCost,cubeCost,Nat.cast_pow,Nat.cast_ofNat] using! hv

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Windows
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open OAI.Erdos3 Real Chowla.Levels

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}
variable {P U H N Y Z : ℝ} {S T : Finset ℕ}

theorem Data.windows (h : Data A P U H N) (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {K M D n k : ℕ} [NeZero M] [NeZero D] {p B L : ℝ},
      Feasible d C (Fintype.card ι) K M D n k p B P U H N L →
      ∀ (a : ℕ) (f : ℕ → ℕ → ℂ), (∀ x ∈ Ico a (a+n), AllowedOn d c M p B x (f x)) →
      (∑ x ∈ Ico a (a+n), ‖∑ i ∈ range M, ((ρ A (↑(x+i):ℤ)-1:ℝ):ℂ)*f x (x+i)‖)
        ≤ 5*n*M*exp (-p/16) := by
  obtain ⟨C,hC,hdet⟩ := h.direct d hd c
  refine ⟨C,hC,?_⟩
  intro K M D n k _ _ p B L hF a f hf
  have hs (j : ℕ) (hj : j ∈ range n) := hf (a+j)
    (mem_Ico.mpr ⟨by omega, Nat.add_lt_add_left (mem_range.mp hj) _⟩)
  unfold AllowedOn at hs
  choose! g hg he using hs
  have hsum := hdet hF a g hg
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  calc
    _ = (M:ℝ) * ∑ j ∈ range n, corr M (v A (a+j)) (g j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [← Int.natCast_add]
      exact (corr_eq _ _ _ _ _ (he j hj)).symm
    _ ≤ M * (5*n*exp (-p/16)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

theorem BandBounds.window_nu (h : BandBounds S P Y H) (j d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {K M D n k : ℕ} [NeZero M] [NeZero D] {p B L : ℝ},
      Feasible d C j K M D n k p B P 2 H (2*Y) L →
      ∀ (a : ℕ) (f : ℕ → ℕ → ℂ), (∀ x ∈ Ico a (a+n), AllowedOn d c M p B x (f x)) →
      (∑ x ∈ Ico a (a+n), ‖∑ i ∈ range M, ((Band.ν S j (x+i)-1:ℝ):ℂ)*f x (x+i)‖)
        ≤ 5*n*M*exp (-p/16) := by
  simpa only [Fintype.card_fin,ρ_repeat] using! (h.repeat j).windows d hd c

theorem BandBounds.window_joint (h : BandBounds S P Y H)
    (hT : BandBounds T P Z H) (hyz : Y ≤ Z) (hd : Disjoint S T) (j : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {K M D n k : ℕ} [NeZero M] [NeZero D] {p L : ℝ},
      Feasible 1 C (j+1) K M D n k p 0 P 2 H (2*Z) L →
      ∀ a : ℕ, (∑ x ∈ Ico a (a+n),
        |∑ i ∈ range M, (Band.ν S j (x+i)*Band.mark T (x+i)-1)|)
        ≤ 5*n*M*exp (-p/16) := by
  obtain ⟨C,hC,hdet⟩ := (h.pair hT hyz j 1).windows 1 le_rfl 1
  refine ⟨C,hC,?_⟩
  intro K M D n k _ _ p L hF a
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at hdet
  have hh := hdet hF a (fun _ _ => 1) (fun x _ => allowed_one M hF.sizes.p_pos.le x)
  simpa only [ρ_joint h.prime hT.prime hd,mul_one,← Complex.ofReal_sum,
    Complex.norm_real,Real.norm_eq_abs] using! hh

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Application
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real Chowla.Levels

variable {i n M d C : ℕ} {P U H N L r p B : ℝ}

/-- In the original range the caller may use D=2*M and this automatic
choice of higher moment. -/
theorem Range.feasible (w : Range i n P U H N L r)
    (ht : Tests (2^(d+1)) C p B r)
    (hP : exp (exp r/r) ≤ P) (hpM : P ≤ M) (hm : (M:ℝ) ≤ exp L) :
    Feasible d C i (2^(d+1)*i) M (2*M) n (highOrder (2^(d+1)) C p B) p B P U H N L := by
  exact (w.test_envelope ht).feasible ht.exponent ht.period hpM hm
    ((exp_le_exp.mpr ht.power_bound).trans hP) le_rfl ht.high

variable {S T : Finset ℕ} {Y Z : ℝ}

theorem BandBounds.slide_nu (h : BandBounds S P Y H) (j d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {M n : ℕ} {p B L r : ℝ},
      Range j n P 2 H (2*Y) L r → Tests (2^(d+1)) C p B r →
      exp (exp r/r) ≤ P → P ≤ M → (M:ℝ) ≤ exp L →
      ∀ (a : ℕ) (f : ℕ → ℕ → ℂ), (∀ x ∈ Ico a (a+n), AllowedOn d c M p B x (f x)) →
      (∑ x ∈ Ico a (a+n), ‖∑ i ∈ range M, ((Band.ν S j (x+i)-1:ℝ):ℂ)*f x (x+i)‖)
        ≤ 5*n*M*exp (-p/16) := by
  obtain ⟨C,hC,hdet⟩ := h.window_nu j d hd c
  refine ⟨C,hC,?_⟩
  intro M n p B L r w ht hP hpM hm a f hf
  have hM : 0 < M := Nat.cast_pos.mp (zero_lt_one.trans_le (w.pmin.trans hpM))
  let _ : NeZero M := ⟨hM.ne'⟩
  exact hdet (w.feasible ht hP hpM hm) a f hf

theorem BandBounds.slide_joint (h : BandBounds S P Y H)
    (hT : BandBounds T P Z H) (hyz : Y ≤ Z) (hd : Disjoint S T) (j : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {M n : ℕ} {p L r : ℝ},
      Range (j+1) n P 2 H (2*Z) L r → Tests 4 C p 0 r →
      exp (exp r/r) ≤ P → P ≤ M → (M:ℝ) ≤ exp L →
      ∀ a : ℕ, (∑ x ∈ Ico a (a+n), |∑ i ∈ range M,
        (Band.ν S j (x+i)*Band.mark T (x+i)-1)|)
        ≤ 5*n*M*exp (-p/16) := by
  obtain ⟨C,hC,hdet⟩ := h.window_joint hT hyz hd j
  refine ⟨C,hC,?_⟩
  intro M n p L r w ht hP hpM hm a
  have hM : 0 < M := Nat.cast_pos.mp (zero_lt_one.trans_le (w.pmin.trans hpM))
  let _ : NeZero M := ⟨hM.ne'⟩
  exact hdet (w.feasible (d:=1) ht hP hpM hm) a

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}

theorem Data.slide (h : Data A P U H N) (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {M n : ℕ} {p B L r : ℝ},
      Range (Fintype.card ι) n P U H N L r → Tests (2^(d+1)) C p B r →
      exp (exp r/r) ≤ P → P ≤ M → (M:ℝ) ≤ exp L →
      ∀ (a : ℤ) (f : ℕ → ℤ → ℂ), (∀ j ∈ range n, Allowed d c M p B (f j)) →
      (∑ j ∈ range n, corr M (v A (a+j)) (f j)) ≤ 5*n*exp (-p/16) := by
  obtain ⟨C,hC,hdet⟩ := h.direct d hd c
  refine ⟨C,hC,?_⟩
  intro M n p B L r w ht hP hpM hm a f hf
  have hM : 0 < M := Nat.cast_pos.mp (zero_lt_one.trans_le (w.pmin.trans hpM))
  let _ : NeZero M := ⟨hM.ne'⟩
  exact hdet (w.feasible ht hP hpM hm) a f hf

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Uniform
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real Chowla.Levels

/-- The constant can be chosen before the bands, the number of marks,
the window lengths, or the integer shifts. -/
theorem uniform_direct (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}
      {P U H N : ℝ}, Data A P U H N →
      ∀ {M n : ℕ} {p B L r : ℝ},
      Range (Fintype.card ι) n P U H N L r → Tests (2^(d+1)) C p B r →
      exp (exp r/r) ≤ P → P ≤ M → (M:ℝ) ≤ exp L →
      ∀ (a : ℤ) (f : ℕ → ℤ → ℂ), (∀ j ∈ range n, Allowed d c M p B (f j)) →
      (∑ j ∈ range n, corr M (v A (a+j)) (f j)) ≤ 5*n*exp (-p/16) := by
  obtain ⟨C,hC,hdet⟩ := detector d hd c
  refine ⟨C,hC,?_⟩
  intro ι _ _ A P U H N h M n p B L r w ht hP hpM hm a f hf
  have Hf := w.feasible ht hP hpM hm
  have hM : 0 < M := Nat.cast_pos.mp (zero_lt_one.trans_le (w.pmin.trans hpM))
  let _ : NeZero M := ⟨hM.ne'⟩
  let q := (p+C)^C+B
  have hp := Hf.sizes.p_pos
  have hA : 1 ≤ exp (p/2) := one_le_exp_iff.mpr (by positivity)
  have hc (j : ℕ) (hj : j ∈ range n) :=
    hdet p B hp.le (2*M) M Hf.length _ (exp (-q)) hA (exp_pos _).le
      (highOrder (2^(d+1)) C p B) (v A (a+j)) (f j) (hf j hj)
  apply (h.sliding Hf.dimension Hf.width Hf.span
    (by positivity) (by positivity) Hf.sizes.rpos (exp_pos (-p/8)) a f hc).trans
  exact Hf.sizes.recombine (Nat.cast_nonneg n) Hf.second Hf.high Hf.cube

theorem uniform_windows (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}
      {P U H N : ℝ}, Data A P U H N →
      ∀ {M n : ℕ} {p B L r : ℝ},
      Range (Fintype.card ι) n P U H N L r → Tests (2^(d+1)) C p B r →
      exp (exp r/r) ≤ P → P ≤ M → (M:ℝ) ≤ exp L →
      ∀ (a : ℕ) (f : ℕ → ℕ → ℂ), (∀ x ∈ Ico a (a+n), AllowedOn d c M p B x (f x)) →
      (∑ x ∈ Ico a (a+n), ‖∑ i ∈ range M, ((ρ A (↑(x+i):ℤ)-1:ℝ):ℂ)*f x (x+i)‖)
        ≤ 5*n*M*exp (-p/16) := by
  obtain ⟨C,hC,hdet⟩ := uniform_direct d hd c
  refine ⟨C,hC,?_⟩
  intro ι _ _ A P U H N h M n p B L r w ht hP hpM hm a f hf
  have hs (j : ℕ) (hj : j ∈ range n) := hf (a+j)
    (mem_Ico.mpr ⟨by omega, Nat.add_lt_add_left (mem_range.mp hj) _⟩)
  unfold AllowedOn at hs
  choose! g hg he using hs
  have hsum := hdet h w ht hP hpM hm a g hg
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  calc
    _ = (M:ℝ) * ∑ j ∈ range n, corr M (v A (a+j)) (g j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [← Int.natCast_add]
      exact (corr_eq _ _ _ _ _ (he j hj)).symm
    _ ≤ M * (5*n*exp (-p/16)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

theorem uniform_nu (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {S : Finset ℕ} {P Y H : ℝ}, BandBounds S P Y H →
      ∀ (j : ℕ) {M n : ℕ} {p B L r : ℝ},
      Range j n P 2 H (2*Y) L r → Tests (2^(d+1)) C p B r →
      exp (exp r/r) ≤ P → P ≤ M → (M:ℝ) ≤ exp L →
      ∀ (a : ℕ) (f : ℕ → ℕ → ℂ), (∀ x ∈ Ico a (a+n), AllowedOn d c M p B x (f x)) →
      (∑ x ∈ Ico a (a+n), ‖∑ i ∈ range M, ((Band.ν S j (x+i)-1:ℝ):ℂ)*f x (x+i)‖)
        ≤ 5*n*M*exp (-p/16) := by
  obtain ⟨C,hC,hdet⟩ := uniform_windows d hd c
  refine ⟨C,hC,?_⟩
  intro S P Y H h j M n p B L r
  simpa only [Fintype.card_fin,ρ_repeat] using! hdet (h.repeat j) (M:=M) (n:=n) (p:=p) (B:=B) (L:=L) (r:=r)

theorem uniform_joint :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {S T : Finset ℕ} {P Y Z H : ℝ},
      BandBounds S P Y H → BandBounds T P Z H → Y ≤ Z → Disjoint S T →
      ∀ (j : ℕ) {M n : ℕ} {p L r : ℝ},
      Range (j+1) n P 2 H (2*Z) L r → Tests 4 C p 0 r →
      exp (exp r/r) ≤ P → P ≤ M → (M:ℝ) ≤ exp L →
      ∀ a : ℕ, (∑ x ∈ Ico a (a+n), |∑ i ∈ range M,
        (Band.ν S j (x+i)*Band.mark T (x+i)-1)|)
        ≤ 5*n*M*exp (-p/16) := by
  obtain ⟨C,hC,hdet⟩ := uniform_windows 1 le_rfl 1
  refine ⟨C,hC,?_⟩
  intro S T P Y Z H h hT hyz hd j M n p L r w ht hP hpM hm a
  have H' := hdet (h.pair hT hyz j 1) (M:=M) (n:=n) (p:=p) (B:=0) (L:=L) (r:=r)
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at H'
  have hh := H' w ht hP hpM hm a (fun _ _ => 1) (fun x _ => allowed_one M
    (by linarith only [ht.p_lower]) x)
  simpa only [ρ_joint h.prime hT.prime hd,mul_one,← Complex.ofReal_sum,
    Complex.norm_real,Real.norm_eq_abs] using! hh

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Scene
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real Filter
open Chowla.Terminal Chowla.Ladder Chowla.MarkedGraph Chowla.Levels

variable {a b B C : ℝ} {D : Scene} {j : ℕ}

lemma massAt_sub (D : Scene) (u : ℕ) :
    D.massAt u - D.h = ∑ i ∈ range D.h,
      (Band.ν D.S D.j (u+i)*Band.mark D.U (u+i)-1) := by
  rw [Scene.massAt,blockMass,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,
    sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  rfl

/-- The global mass discrepancy is negligible on every terminal scene. -/
theorem massError (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (_hj : 1 ≤ j) :
    ∀ᶠ D in scenes a b B C j, D.MassError (1/(R D.x)^2) := by
  obtain ⟨F,hF,hslide⟩ := uniform_joint
  filter_upwards [scene_bounds ha hb hB hC j,window,
    log_rad_tendsto.eventually (tests_pow 4 F 3 (by norm_num) hF le_rfl)] with D h hw ht
  have hh : 0 < (D.h:ℝ) := zero_lt_one.trans_le
    (h.inner.ppos.trans (Nat.cast_le.mpr (h.order.trans h.width)))
  have he := hslide h.inner h.outer (Nat.cast_le.mpr h.order) h.separate j h.joint
    ht.zero_period h.psave (Nat.cast_le.mpr (h.order.trans h.width)) (exp_log hh).ge D.X
  unfold Scene.MassError
  simp only [massAt_sub,hw.2]
  rw [two_mul D.X]
  apply he.trans
  have hsmall := exp_saving _ h.large
  rw [exp_log (zero_lt_one.trans_le h.rad)] at hsmall
  linarith only [mul_le_mul_of_nonneg_right hsmall
    (show (0:ℝ) ≤ D.X * (D.h:ℝ) by positivity)]

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedGraph.Arithmetic
/-! # The two arithmetic inputs to graph extraction -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

open Chowla.MarkedArithmetic Real

variable {S T : Finset ℕ} {ε p B P Y Z H L r : ℝ} {X h j d c M n : ℕ}

theorem blockMass_sub (S T : Finset ℕ) (j h x : ℕ) :
    blockMass S T j h x - h = ∑ i ∈ range h, (ν S j (x+i) * mark T (x+i) - 1) := by
  rw [blockMass, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, sum_sub_distrib]
  simp [weight]

/-- The first arithmetic input is the joint sliding estimate. -/
theorem select_joint {f : ℕ → ℕ → ℂ} (hh : 0 < h) (he : 0 < ε)
    (hf : ∀ x ∈ Ico X (2*X), UnitTest (f x))
    (hc : ε * X * h ≤ ∑ x ∈ Ico X (2*X), ‖score S T j h x (f x)‖)
    (hε : 40 * exp (-p/16) ≤ ε)
    (hm : (∑ x ∈ Ico X (X+X), |∑ i ∈ range h, (ν S j (x+i)*mark T (x+i)-1)|)
      ≤ 5*X*h*exp (-p/16)) :
    ∃ V ⊆ Ico X (2*X), (ε/4) * height X h ≤ V.card ∧
      Blocks X h (fun x : V => x.val) ∧ ∀ x ∈ V, Good S T j h f ε x := by
  apply select_blocks hh he hf hc
  simp_rw [blockMass_sub, two_mul]
  refine hm.trans ?_
  linarith only [mul_le_mul_of_nonneg_right hε (show 0 ≤ (X:ℝ)*h by positivity)]

variable {ι : Type*} {f : ι → ℕ → ℂ}

/-- Every local piece of a labelled product admits a cyclic test. -/
def PairTests (T : Finset ℕ) (d c M : ℕ) (p B : ℝ) (f : ι → ℕ → ℂ) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, ∀ (i l : ι) (x : ℕ),
    AllowedOn d c M p B x (pair (f i) (f l) a b)

/-- Specialize the inner sliding estimate to the two varying labels.
The vertices may change from one starting point to the next. -/
theorem PairTests.discrepancy (hf : PairTests T d c M p B f)
    (hm : ∀ (g : ℕ → ℕ → ℂ), (∀ x ∈ Ico 0 (0+n), AllowedOn d c M p B x (g x)) →
      (∑ x ∈ Ico 0 (0+n), ‖∑ i ∈ range M, ((ν S j (x+i)-1:ℝ):ℂ)*g x (x+i)‖)
        ≤ 5*n*M*exp (-p/16)) :
    Discrepancy S T j n M f (5*exp (-p/16)) := by
  intro a ha b hb i l
  have hs := hm (fun x => pair (f (i x)) (f (l x)) a b)
    (fun x _ => hf a ha b hb (i x) (l x) x)
  rw [zero_add, show Ico 0 n = range n by ext i; simp] at hs
  exact hs.trans_eq (by ring)

theorem PairTests.extract [Fintype ι] {Q δ σ : ℝ} {z : ι → ℕ}
    (a : Scale X h Q) (b : Blocks X h z) (g : Primes S T Q)
    (hf : ∀ i, Supported (z i) h (f i)) (hu : ∀ i, UnitTest (f i))
    (hδ : 0 < δ) (hσ : 0 < σ) (hv : δ * height X h ≤ Fintype.card ι)
    (hb : ∀ i, σ*h ≤ ‖score S T j h (z i) (f i)‖)
    (ht : PairTests T d c (step h Q) p B f)
    (hm : ∀ (w : ℕ → ℕ → ℂ), (∀ x ∈ Ico 0 (0+length X Q),
        AllowedOn d c (step h Q) p B x (w x)) →
      (∑ x ∈ Ico 0 (0+length X Q), ‖∑ i ∈ range (step h Q),
        ((ν S j (x+i)-1:ℝ):ℂ)*w x (x+i)‖) ≤ 5*length X Q*step h Q*exp (-p/16))
    (hk : 128 * (5*exp (-p/16)) ≤ (δ * σ / 100)^2)
    (hn : 4 ≤ (δ * σ / 100)^2 * T.card) :
    ∃ E, Graph E z f T X h Q ((δ * σ / 100)^2/4) :=
  extract_per_vertex a b g hf hu hδ hσ hv hb (ht.discrepancy hm) hk hn

end Chowla.MarkedGraph
end
end

-- Chowla.MarkedGraph.Density
/-! # Thresholds for a graph on many large blocks -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace Chowla.Terminal
open Levels Ladder Law MarkedGraph Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

open Chowla.Lift

private theorem graph_numbers {T V U p : ℝ} (ht : 6400000 ≤ T) (hv : T^5 ≤ V)
    (hu : T^5 ≤ U) (hp : T^5 ≤ exp (p/16)) :
    128 * (5*exp (-p/16)) ≤ (1 / T * (1 / T) / 100)^2 ∧
    4 ≤ (1 / T * (1 / T) / 100)^2 * U ∧
    1 / V ≤ (1 / T * (1 / T) / 100)^2 / 4 := by
  have ht' : 0 < T := by linarith
  have hv' : 0 < V := (pow_pos ht' 5).trans_le hv
  have hu' := mul_le_mul_of_nonneg_right ht (show 0 ≤ T^4 by positivity)
  have h₀ : 0 ≤ T^4 := by positivity
  rw [neg_div,Real.exp_neg]
  refine ⟨?_,?_,?_⟩
  · field_simp
    linarith only [hu',hp]
  · field_simp
    linarith only [hu',hu,h₀]
  · field_simp
    linarith only [hu',hv,h₀]

theorem scene_thresholds (hb : 0 < b) (k l : ℕ) (hk : 1 ≤ k) (hl : k+3 ≤ l) :
    ∀ᶠ D in scenes a b B C j,
      128 * (5*exp (-(log (R D.x))^l/16)) ≤
        (1/rate D.x k * (1/rate D.x k) / 100)^2 ∧
      4 ≤ (1/rate D.x k * (1/rate D.x k) / 100)^2 * D.U.card ∧
      1 / rate D.x (k+2) ≤ (1/rate D.x k * (1/rate D.x k) / 100)^2 / 4 := by
  filter_upwards [rate_pow_card hb k 5, (rate_tendsto (k:=k) hk).eventually_ge_atTop 6400000,
    log_rad_tendsto.eventually_ge_atTop 80] with D hu ht hr
  have hr' : 1 ≤ log (R D.x) := by linarith
  apply graph_numbers ht _ hu
  · rw [rate,← Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    have ht' := pow_le_pow_right₀ hr' (show k+1 ≤ l by omega)
    rw [pow_succ] at ht'
    linarith only [ht',mul_le_mul_of_nonneg_left hr (show 0 ≤ (log (R D.x))^k by
      exact pow_nonneg (zero_le_one.trans hr') _)]
  · exact (rate_nat_pow (by norm_num; linarith) (zero_le_one.trans hr') k).trans
      (rate_mono hr' (by omega))

theorem graph_mono {ι : Type*} [Fintype ι] {E : Edges ι} {z : ι → ℕ}
    {f : ι → Word} {δ δ' : ℝ} (h : Graph E z f D.U D.X D.h D.Q δ)
    (hle : δ' ≤ δ) : Graph E z f D.U D.X D.h D.Q δ' := by
  refine ⟨h.positions,h.balanced,?_,h.off,?_⟩
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle
      (show 0 ≤ MarkedGraph.height D.X D.h by
        unfold MarkedGraph.height MarkedGraph.position
        positivity)) (sq_nonneg _)).trans h.dense
  · intro i l p q he
    exact (mul_le_mul_of_nonneg_right hle (show 0 ≤ MarkedGraph.width D.h D.Q by
      unfold MarkedGraph.width
      positivity)).trans (h.large he)

end Chowla.Terminal
end
end

-- Chowla.MarkedGraph.Scene
/-! # Scene-level graph extraction -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace Chowla.Terminal
open Levels Ladder Law MarkedGraph Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

open MarkedArithmetic

/-- Apply arithmetic replacement and cofactor extraction to exactly the
blocks supplied by the caller. No thinning of the vertices is needed. -/
theorem graph (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j d c k l : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) (hl : k+3 ≤ l) :
    ∀ᶠ D in scenes a b B C j, ∀ (V : Finset ℕ) (f : V → Word),
      Blocks D.X D.h (fun i : V => i.val) → D.Y ≤ rate D.x k * V.card →
      (∀ i : V, D.Large (rate D.x k) i.val (f i)) →
      PairTests D.U d c (step D.h D.Q) ((log (R D.x))^l) ((log (R D.x))^l) f →
        ∃ E, Graph E (fun i : V => i.val) f D.U D.X D.h D.Q (1 / rate D.x (k+2)) := by
  obtain ⟨A,hA,huniform⟩ := uniform_nu d hd c
  have ht := tests_pow (2^(d+1)) A l (Nat.one_le_two_pow) hA (by omega)
  have hb' : 2 ≤ b := by linarith only [hb]
  filter_upwards [window, scene_scale, scene_step, scene_nu ha hb hB hC j,
    log_rad_tendsto.eventually ht,
    scene_thresholds (show 0<b by linarith only [hb]) k l hk hl] with D hw hs he hm ht hnum
  intro V f hv hy hlarge hp
  have hr := rate_pos D.x k
  have hy' : 1 / rate D.x k * D.Y ≤ (Fintype.card V:ℝ) := by
    rw [Fintype.card_coe,div_mul_eq_mul_div,one_mul,div_le_iff₀ hr,mul_comm]
    exact hy
  have hc (i : V) : 1 / rate D.x k * D.h ≤ D.sizeAt i.val (f i) := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hr,mul_comm]
    exact (hlarge i).corr
  have ht' := huniform hm.1 j hm.2.2 ht hm.2.1 (hw.1.step_ge hb') he 0
  rw [← hw.2] at ht'
  obtain ⟨E,hg⟩ := hp.extract hs hv (hw.1.graph_primes hb')
    (fun i => (hlarge i).support) (fun i => (hlarge i).bounded)
    (by positivity) (by positivity) hy' hc ht' hnum.1 hnum.2.1
  exact ⟨E,graph_mono hg hnum.2.2⟩

/-- Simultaneous witnesses for graph and arithmetic largeness. -/
def Scene.Graphical (D : Scene) (T δ : ℝ) (M : ℕ → Word → Prop) : Prop :=
  ∃ (V : Finset ℕ) (f : V → Word) (E : Lift.Edges V),
    (∀ i : V, M i.val (f i) ∧ D.Large T i.val (f i)) ∧
    Blocks D.X D.h (fun i : V => i.val) ∧ D.Y ≤ T * V.card ∧
    Graph E (fun i : V => i.val) f D.U D.X D.h D.Q δ

theorem Scene.Many.graphical {M : ℕ → Word → Prop} {T δ : ℝ}
    (h : D.Many T M)
    (hg : ∀ (V : Finset ℕ) (f : V → Word), Blocks D.X D.h (fun i : V => i.val) →
      D.Y ≤ T * V.card → (∀ i : V, D.Large T i.val (f i)) →
      (∀ i : V, M i.val (f i)) →
        ∃ E, Graph E (fun i : V => i.val) f D.U D.X D.h D.Q δ) :
    D.Graphical T δ M := by
  obtain ⟨V,hv,hy,hw⟩ := h.data
  choose f hf using fun i : V => hw i.val i.property
  obtain ⟨E,he⟩ := hg V f hv hy (fun i => (hf i).2) (fun i => (hf i).1)
  exact ⟨V,f,E,hf,hv,hy,he⟩

end Chowla.Terminal
end
end

-- Chowla.MarkedGraph.Polynomial
/-! # Cyclic detection of polynomial phases -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Sieve OAI.Erdos3 Polynomial Real
open scoped BigOperators

variable {N a b j : ℕ} [NeZero N]

private def cutInput (f : ZMod N → ℂ) (a b : ℕ) : ZMod N → ℂ :=
  fun z => f z * finiteIndicator (cyclicInterval (a : ZMod N) (b-a)) z

private lemma outside (f : ZMod N → ℂ) (z : ZMod N)
    (hab : a ≤ b) (hb : b ≤ N) (hz : ¬ (a ≤ z.val ∧ z.val < b)) :
    cutInput f a b z = 0 := by
  simp [cutInput,finiteIndicator,mem_cyclicInterval_representatives a b hab hb,hz]

/-- On an interval shorter than half the period or on a single point,
a translation turns the polynomial into one on an initial segment. -/
private lemma polynomial_cut_gowers (f : ZMod N → ℂ)
    (hab : a ≤ b) (hb : b ≤ N) (hw : 2*(b-a) ≤ N ∨ b ≤ a+1)
    (F : Polynomial ℝ) (hf : F.natDegree ≤ j) :
    gowersNorm (j+1) (fun x => ePhase (F.eval x.val) * cutInput f a b x) =
      gowersNorm (j+1) (cutInput f a b) := by
  rcases hw with hw | hw
  · let g (x : ZMod N) := cutInput f a b (a+x)
    have hg (x : ZMod N) (hx : b-a ≤ x.val) : g x = 0 := by
      have hn : (a:ZMod N)+x ∉ cyclicInterval (a:ZMod N) (b-a) := by
        intro he
        obtain ⟨k,hk,hke⟩ := mem_image.mp he
        have hkn := mem_range.mp hk
        have heq : (k:ZMod N) = x := add_left_cancel hke
        rw [← heq, ZMod.val_natCast_of_lt (by omega : k < N)] at hx
        omega
      simp [g,cutInput,finiteIndicator,hn]
    have he : (fun x : ZMod N => ePhase (F.eval ((a:ZMod N)+x).val) * g x) =
        (fun x => ePhase ((taylor (a:ℝ) F).eval x.val) * g x) := by
      funext x
      rcases lt_or_ge x.val (b-a) with hx|hx
      · have ha : ((a:ZMod N)+x).val = a+x.val := by
          rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega : a<N), Nat.mod_eq_of_lt (by omega)]
        rw [ha, taylor_eval,Nat.cast_add,add_comm (a:ℝ)]
      · rw [hg x hx,mul_zero,mul_zero]
    rw [← gowersNorm_translate _ _ (a:ZMod N)]
    change gowersNorm (j+1) (fun x => ePhase (F.eval ((a:ZMod N)+x).val) * g x) = _
    rw [he,gowersNorm_polynomial hw _ ((natDegree_taylor F (a:ℝ)).le.trans hf) g hg]
    exact gowersNorm_translate _ (cutInput f a b) a
  · have he : (fun x => ePhase (F.eval x.val) * cutInput f a b x) =
        (fun x => ePhase (F.eval a) * cutInput f a b x) := by
      funext x
      by_cases hx : a ≤ x.val ∧ x.val < b
      · rw [show x.val = a by omega]
      · rw [outside f x hab hb hx,mul_zero,mul_zero]
    rw [he,gowersNorm_const_mul,norm_ePhase,one_mul]

private lemma norm_cut (f : ZMod N → ℂ)
    (hab : a ≤ b) (hb : b ≤ N) (hw : 2*(b-a) ≤ N ∨ b ≤ a+1)
    (F : Polynomial ℝ) (hf : F.natDegree ≤ j) :
    ‖finiteCorrelation univ (cutInput f a b) (fun x => ePhase (F.eval x.val))‖ ≤
      gowersNorm (j+1) (cutInput f a b) := by
  have hs := norm_expect_le_gowersNorm j
    (fun x : ZMod N => ePhase ((-F).eval x.val) * cutInput f a b x)
  rw [polynomial_cut_gowers f hab hb hw _ (by simpa using hf)] at hs
  refine le_trans (le_of_eq (congrArg norm (expect_congr rfl fun x _ => ?_))) hs
  rw [eval_neg,← zero_sub,ePhase_sub,ePhase_zero,one_mul,mul_comm]

private lemma decompose (f : ZMod N → ℂ) (u : ZMod N → ℂ) :
    finiteCorrelation univ f u =
      finiteCorrelation univ (cutInput f 0 (N/2)) u +
      finiteCorrelation univ (cutInput f (N/2) (2*(N/2))) u +
      finiteCorrelation univ (cutInput f (2*(N/2)) N) u := by
  have h₁ : N/2 ≤ 2*(N/2) := by omega
  have h₂ : 2*(N/2) ≤ N := by omega
  have h₃ : N/2 ≤ N := h₁.trans h₂
  unfold finiteCorrelation
  simp only [← Finset.expect_add_distrib]
  apply expect_congr rfl
  intro x _
  rw [← add_mul,← add_mul]
  congr 1
  simp only [cutInput, finiteIndicator,mem_cyclicInterval_representatives _ _ (Nat.zero_le _) h₃,
    mem_cyclicInterval_representatives _ _ h₁ h₂,
    mem_cyclicInterval_representatives _ _ h₂ le_rfl]
  have := ZMod.val_lt x
  split_ifs <;> first | omega | ring

/-- Taking one of three intervals preserves a fixed fraction of any
global correlation. The third piece contains at most one point. -/
private lemma polynomial_detect (s : ℕ) (F : Polynomial ℝ) (hf : F.natDegree ≤ s+1)
    (f : ZMod N → ℂ) (hunit : ∀ x, ‖f x‖ ≤ 1)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hc : 3*η ≤ ‖finiteCorrelation univ f (fun x => ePhase (F.eval x.val))‖) :
    (η / 2) ^ (2 ^ (s + 2) + 1) / 4 ≤ gowersNorm (s+2) f := by
  by_contra! h
  let u (x : ZMod N) := ePhase (F.eval x.val)
  have hs (a b : ℕ) (hab : a ≤ b) (hb : b ≤ N) (hw : 2*(b-a) ≤ N ∨ b ≤ a+1) :
      ‖finiteCorrelation univ (cutInput f a b) u‖ < η := by
    by_contra! ht
    have hcut := ht.trans (norm_cut f hab hb hw F hf)
    exact h.not_ge (gowersNorm_transfer_cyclicInterval s f hunit (a:ZMod N) (b-a) hη hη1 hcut)
  change 3*η ≤ ‖finiteCorrelation univ f u‖ at hc
  rw [decompose f u] at hc
  have h₁ := hs 0 (N/2) (Nat.zero_le _) (by omega) (Or.inl (by omega))
  have h₂ := hs (N/2) (2*(N/2)) (by omega) (by omega) (Or.inl (by omega))
  have h₃ := hs (2*(N/2)) N (by omega) le_rfl (Or.inr (by omega))
  exact (hc.trans_lt ((norm_add_le _ _).trans_lt (add_lt_add
    ((norm_add_le _ _).trans_lt (add_lt_add h₁ h₂)) h₃))).not_ge (by linarith)

/-- The cyclic witness uses the same detector budget as the nilpotent
case. Coefficients need not be rational with denominator dividing N. -/
theorem exists_cyclic_poly (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℕ, 2 ≤ c ∧ ∀ p : ℝ, 0 ≤ p → ∀ F : Polynomial ℝ, F.natDegree ≤ d →
      Direct.CyclicWitness d c p (fun n : ℤ => ePhase (F.eval n)) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨c,hc,hbound⟩ := exists_cyclicDetectionBudget_bound s 1
  refine ⟨c,hc,?_⟩
  intro p hp F hf N _ f hunit hcor
  refine (Real.exp_le_exp.mpr (neg_le_neg (hbound (p+8) (by positivity)))).trans
    ((cyclic_transfer_exponential s 1 (p+8)).trans ?_)
  have hlow : p+8+8 ≤ cyclicCutoffBudget s 1 (p+8) := by
    unfold cyclicCutoffBudget
    rw [pow_one]
    have h₁ : (1:ℝ) ≤ ((2^(s+2) : ℕ):ℝ) := by exact_mod_cast Nat.one_le_two_pow
    exact le_trans (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) 1))
      ((le_mul_of_one_le_left (by positivity) h₁).trans (le_add_of_nonneg_left (by positivity)))
  apply polynomial_detect s F hf f hunit (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (by linarith only [hlow,hp]))
  simp only [Int.cast_natCast] at hcor
  have he := (Real.exp_le_exp.mpr (show -cyclicCutoffBudget s 1 (p+8) ≤ -(p+8)-8 by
    linarith only [hlow])).trans (exp_sub_eight_le_eighth_exp (-(p+8)))
  linarith only [he,hcor,Real.exp_pos (-(p+8))]

end Chowla.MarkedGraph
end
end
