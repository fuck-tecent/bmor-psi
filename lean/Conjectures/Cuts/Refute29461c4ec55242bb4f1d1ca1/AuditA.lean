import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.Convex.Combination
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Adapted from github.com/GitDrippin/Erdos773 (Apache License 2.0, author Tyler Holland),
file Erdos773/IndependentPowerAudit.lean (first part). Changes: module and visibility markers, diagnostic commands and
local irreducibility hints written with seal; modulo operators spaced; long files split. -/


/-!
The extremal problem and its reduction to three estimates.
Unconditional773.Main supplies the proofs of the estimates.
-/

open Filter Finset
noncomputable section
namespace IndependentPowerAudit

def δ : ℝ := 1 / 10 ^ 120

def squares (N : ℕ) : Finset ℕ := (Icc 1 N).image (fun n => n ^ 2)

def Sidon (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

open Classical in
def F (N : ℕ) : ℕ := ((squares N).powerset.filter Sidon).sup Finset.card

def AlmostFull : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 - ε) ≤ (F N : ℝ)

def Target : Prop :=
  ∀ᶠ N : ℕ in atTop, (F N : ℝ) < (N : ℝ) ^ (1 - δ)

/-- The pair of summands may have equal entries. There is no distinctness premise. -/
def Explicit773 : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ,
    (∀ x ∈ A, ∃ j : ℕ, 1 ≤ j ∧ j ≤ N ∧ j^2 = x) →
    (∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ A, ∀ v ∈ A, x+y = u+v →
      (x=u ∧ y=v) ∨ (x=v ∧ y=u)) →
    (A.card:ℝ) < (N:ℝ) ^ (1 - 1/(10:ℝ)^120)

private theorem clash (f g : ℕ → ℝ) (h : ∀ᶠ n in atTop, f n < g n)
    (h' : ∀ᶠ n in atTop, g n ≤ f n) : False := by
  obtain ⟨_, h₁, h₂⟩ := (h.and h').exists
  exact (not_lt_of_ge h₂) h₁

set_option maxRecDepth 4096 in
theorem negative_answer (h : Target) : ¬ AlmostFull := by
  intro ha
  unfold AlmostFull at ha
  have hδ : 0 < δ := by unfold δ; positivity
  exact clash (fun n => (F n : ℝ)) (fun n => (n : ℝ) ^ (1 - δ)) h (ha δ hδ)

def Hit (A : Finset ℕ) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, ∃ u ∈ A, ∃ v ∈ A,
    x ≠ y ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧ u ≠ v ∧
    x ^ 2 + y ^ 2 = u ^ 2 + v ^ 2

def RootClaim : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Icc 1 N,
    (N : ℝ) ^ (1 - δ) ≤ (A.card : ℝ) → Hit A

theorem of_roots (hr : RootClaim) : Target := by
  classical
  unfold Target
  filter_upwards [show ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Icc 1 N,
      (N : ℝ) ^ (1 - δ) ≤ (A.card : ℝ) → Hit A from hr] with N hN
  let S := (squares N).powerset.filter Sidon
  have hne : S.Nonempty := ⟨∅, by simp [S, Sidon]⟩
  obtain ⟨B,hB,hmax⟩ := exists_mem_eq_sup S hne Finset.card
  change ((S.sup Finset.card : ℕ) : ℝ) < _
  rw [hmax]
  obtain ⟨hsub, hsid⟩ := mem_filter.mp hB
  let A := (Icc 1 N).filter (fun n => n ^ 2 ∈ B)
  have hcov : B ⊆ A.image (fun n => n ^ 2) := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp (mem_powerset.mp hsub hm)
    exact mem_image.mpr ⟨n, mem_filter.mpr ⟨hn,hm⟩,rfl⟩
  by_contra! h
  have hcard : B.card ≤ A.card := (card_le_card hcov).trans card_image_le
  obtain ⟨x,hx,y,hy,u,hu,v,hv,_,hxu,hxv,_,_,_,he⟩ :=
    hN A (filter_subset _ _) (h.trans (by exact_mod_cast hcard))
  have hb : ∀ z ∈ A, z ^ 2 ∈ B := fun _ hz => (mem_filter.mp hz).2
  rcases hsid _ (hb x hx) _ (hb y hy) _ (hb u hu) _ (hb v hv) he with h' | h'
  · exact hxu (Nat.pow_left_injective (by decide : (2:ℕ) ≠ 0) h'.1)
  · exact hxv (Nat.pow_left_injective (by decide : (2:ℕ) ≠ 0) h'.1)

theorem rotation (k j h b : ℤ) :
    (k*h + j*b)^2 + (k*b - j*h)^2 =
    (k*h - j*b)^2 + (k*b + j*h)^2 := by ring

open scoped RealInnerProductSpace
abbrev Vec (N : ℕ) := EuclideanSpace ℝ (Fin N)


variable {N : ℕ}

/-- The free constant phase includes both signs in one real family. -/
def wave (N : ℕ) (a b c : ℝ) : Vec N :=
  WithLp.toLp 2 fun i => Real.cos (a * ((i.val : ℝ)+1)^2 + b * ((i.val : ℝ)+1) + c)

def budget (N : ℕ) (M : ℝ) : Set (Vec N) :=
  closedConvexHull ℝ ({0} ∪ {u | ∃ a b c : ℝ, u = M • wave N a b c})

def Small (f : Vec N) : Prop := ‖f‖ ^ 2 ≤ (N : ℝ)

def Residual (f : Vec N) (M : ℝ) : Prop :=
  Small f ∧ ∀ a b c : ℝ, M * ⟪f, wave N a b c⟫ ≤ (N : ℝ)

theorem approximate (f : Vec N) (hf : Small f) (M : ℝ) :
    ∃ g ∈ budget N M, Small g ∧ Residual (f-g) M := by
  have h0 : (0 : Vec N) ∈ budget N M :=
    subset_closedConvexHull (Or.inl rfl)
  have hc : Convex ℝ (budget N M) := convex_closedConvexHull
  have hcl : IsClosed (budget N M) := isClosed_closedConvexHull
  obtain ⟨g,hg,he⟩ := exists_norm_eq_iInf_of_complete_convex
      ⟨0,h0⟩ hcl.isComplete hc f
  have hp := (norm_eq_iInf_iff_real_inner_le_zero hc hg).mp he
  have hpos := hp _ h0
  rw [zero_sub, inner_neg_right] at hpos
  have hsum : ‖f-g‖^2 + ‖g‖^2 + 2 * ⟪f-g,g⟫ = ‖f‖^2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_sub_right, inner_sub_left, real_inner_comm g f]
    ring
  unfold Small at hf
  refine ⟨g,hg,?_,?_,?_⟩
  · unfold Small
    linarith [sq_nonneg ‖f-g‖]
  · unfold Small
    linarith [sq_nonneg ‖g‖]
  · intro a b c
    have h := hp (M • wave N a b c)
      (subset_closedConvexHull (Or.inr ⟨a,b,c,rfl⟩))
    rw [inner_sub_right, real_inner_smul_right] at h
    linarith [sq_nonneg ‖f-g‖, sq_nonneg ‖g‖]

def indicator (N : ℕ) (A : Finset ℕ) : Vec N :=
  WithLp.toLp 2 fun i => if i.val+1 ∈ A then 1 else 0

theorem small_indicator (A : Finset ℕ) : Small (indicator N A) := by
  unfold Small
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin N, (1 : ℝ) := by
      refine sum_le_sum fun i _ => ?_
      simp only [indicator, PiLp.toLp_apply]
      split <;> simp
    _ = _ := by simp



/-- Integer labels. The same label gives all four coordinates. -/
structure Label where
  k : ℤ
  j : ℤ
  h : ℤ
  b : ℤ
  deriving DecidableEq

namespace Label
def x (s : Label) := s.k*s.h + s.j*s.b
def y (s : Label) := s.k*s.b - s.j*s.h
def u (s : Label) := s.k*s.h - s.j*s.b
def v (s : Label) := s.k*s.b + s.j*s.h

def Good (s : Label) : Prop :=
  s.x ≠ s.y ∧ s.x ≠ s.u ∧ s.x ≠ s.v ∧ s.y ≠ s.u ∧ s.y ≠ s.v ∧ s.u ≠ s.v

open Classical in
def bad (s : Label) : ℝ := if s.Good then 0 else 1
end Label

def value (f : Vec N) (n : ℤ) : ℝ :=
  if h : n > 0 ∧ n ≤ (N : ℤ) then f ⟨n.toNat-1, by omega⟩ else 0

theorem value_sub (f g : Vec N) (n : ℤ) :
    value (f-g) n = value f n - value g n := by
  unfold value
  split <;> simp

theorem indicator_value (A : Finset ℕ) (z : ℤ) :
    value (indicator N A) z = 0 ∨
    (value (indicator N A) z = 1 ∧ z.toNat ∈ A ∧ (z.toNat : ℤ) = z) := by
  unfold value
  split
  · simp only [indicator, PiLp.toLp_apply]
    split
    · right
      have h : z.toNat - 1 + 1 = z.toNat := by omega
      exact ⟨rfl, by rwa [← h], by omega⟩
    · exact Or.inl rfl
  · exact Or.inl rfl

def average (S : Finset Label) (f : Label → ℝ) : ℝ :=
  (∑ s ∈ S, f s) / S.card

def four (S : Finset Label) (a b c d : Vec N) : ℝ :=
  average S fun s => value a s.x * value b s.y * value c s.u * value d s.v

def two (S : Finset Label) (a b : Vec N) : ℝ :=
  average S fun s => value a s.x * value b s.y

theorem no_hit_bound (S : Finset Label) (A : Finset ℕ) (ha : ¬ Hit A) :
    four S (indicator N A) (indicator N A) (indicator N A) (indicator N A) ≤
    average S Label.bad := by
  classical
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
  intro s _
  have hb : 0 ≤ s.bad := by unfold Label.bad; split <;> norm_num
  change value (indicator N A) s.x * value (indicator N A) s.y *
    value (indicator N A) s.u * value (indicator N A) s.v ≤ s.bad
  rcases indicator_value (N:=N) A s.x with h|⟨hx,hxA,hxZ⟩
  · simpa [h] using hb
  rcases indicator_value (N:=N) A s.y with h|⟨hy,hyA,hyZ⟩
  · simpa [h] using hb
  rcases indicator_value (N:=N) A s.u with h|⟨hu,huA,huZ⟩
  · simpa [h] using hb
  rcases indicator_value (N:=N) A s.v with h|⟨hv,hvA,hvZ⟩
  · simpa [h] using hb
  by_cases hg : s.Good
  · exfalso
    apply ha
    refine ⟨_,hxA,_,hyA,_,huA,_,hvA,?_⟩
    have he : s.x ^ 2 + s.y ^ 2 = s.u ^ 2 + s.v ^ 2 := rotation _ _ _ _
    have he' : s.x.toNat ^ 2 + s.y.toNat ^ 2 = s.u.toNat ^ 2 + s.v.toNat ^ 2 := by
      zify
      rw [hxZ,hyZ,huZ,hvZ]
      exact he
    unfold Label.Good at hg
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, he'⟩
  · simp [hx,hy,hu,hv,Label.bad,hg]

theorem telescoping (S : Finset Label) (f a b : Vec N) :
    four S f f f f = four S a b a b +
      four S (f-a) f f f + four S a f (f-a) f +
      four S a (f-b) a f + four S a b a (f-b) := by
  unfold four average
  simp only [← add_div, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  simp only [value_sub]
  ring

theorem telescoping_two (S : Finset Label) (f a b : Vec N) :
    two S f f = two S a b + two S (f-a) f + two S a (f-b) := by
  unfold two average
  simp only [← add_div, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  simp only [value_sub]
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem margin {L : ℝ} (h : 2 ≤ L) :
    0 < ((L^3)⁻¹ - 2 * (L^100)⁻¹)^2 - 6 * (L^100)⁻¹ ∧
    0 < (L^3)⁻¹ - 2 * (L^100)⁻¹ := by
  have hp : 0 < L := by linarith
  have h24 : 24 < L^94 := by
    have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 94
    norm_num at h'
    linarith
  have h4 : 4 < L^97 := by
    have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 97
    norm_num at h'
    linarith
  have hl : 1/(2*L^3) < (L^3)⁻¹ - 2 * (L^100)⁻¹ := by
    field_simp
    linarith
  have hu : 6 * (L^100)⁻¹ < (1/(2*L^3))^2 := by
    field_simp
    linarith
  have h0 : 0 < 1/(2*L^3) := by positivity
  exact ⟨sub_pos.mpr (hu.trans (pow_lt_pow_left₀ hl h0.le (by decide))),h0.trans hl⟩



def Bounded (f : Vec N) (M : ℝ) := ∀ i, |f i| ≤ M

theorem bounded_indicator (A : Finset ℕ) : Bounded (indicator N A) 1 := by
  intro i
  simp only [indicator, PiLp.toLp_apply]
  split <;> simp

theorem bounded_budget {M : ℝ} (hM : 0 ≤ M) {f : Vec N} (hf : f ∈ budget N M) :
    Bounded f M := by
  intro i
  let B : Set (Vec N) := {v | |v i| ≤ M}
  have hc : Convex ℝ B := by
    intro x hx y hy a b ha hb he
    change |x i| ≤ M at hx
    change |y i| ≤ M at hy
    change |a*x i+b*y i| ≤ M
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    calc
      _ ≤ a * M + b * M := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
      _ = M := by rw [← add_mul, he, one_mul]
  have hcl : IsClosed B := by
    change IsClosed {v : Vec N | |v i| ≤ M}
    exact isClosed_le (by fun_prop) continuous_const
  refine closedConvexHull_min ?_ hc hcl hf
  intro x hx
  rcases hx with hx | ⟨a,b,c,rfl⟩
  · rw [Set.mem_singleton_iff.mp hx]
    change |(0:ℝ)| ≤ M
    simpa using hM
  · change |M * Real.cos _| ≤ M
    rw [abs_mul, abs_of_nonneg hM]
    exact mul_le_of_le_one_right hM (Real.abs_cos_le_one _)

/-- These are open analytic obligations. A sample is specified before the set A.
    The inequalities apply uniformly to the indicated weights. -/
structure WeightEstimates (S : Finset Label) (N : ℕ) (L M₁ M₂ E : ℝ) : Prop where
  first : ∀ A ⊆ Icc 1 N, (N : ℝ) ^ (1 - δ) ≤ (A.card : ℝ) →
    (L^3)⁻¹ ≤ two S (indicator N A) (indicator N A)
  mean₁ : ∀ h f : Vec N, Residual h M₁ → Small f → |two S h f| ≤ E
  mean₂ : ∀ f h : Vec N, Small f → Residual h M₂ → |two S f h| ≤ E
  inv₁ : ∀ h a b c : Vec N, Residual h M₁ → Small a → Bounded b 1 → Bounded c 1 →
    |four S h b a c| ≤ E ∧ |four S a b h c| ≤ E
  inv₂ : ∀ h a b c : Vec N, Residual h M₂ → Small a → Bounded b M₁ → Bounded c M₁ →
    |four S b h c a| ≤ E ∧ |four S b a c h| ≤ E
  projection : ∀ a ∈ budget N M₁, ∀ b ∈ budget N M₂,
    (two S a b)^2 - E ≤ four S a b a b
structure Estimates (S : Finset Label) (N : ℕ) (L M₁ M₂ E : ℝ) : Prop
    extends WeightEstimates S N L M₁ M₂ E where
  repeats : average S Label.bad ≤ E

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem positive_mass {L E t p q : ℝ} (h : 2 ≤ L) (he : E = (L^100)⁻¹)
    (ht : (L^3)⁻¹ - 2*E ≤ t) (hp : t^2-E ≤ p) (hq : p-4*E ≤ q) :
    E < q := by
  subst E
  have hm := margin h
  have hl := pow_le_pow_left₀ hm.2.le ht 2
  linarith [hm.1]

theorem extraction {S : Finset Label} {L M₁ M₂ E : ℝ}
    (hL : 2 ≤ L) (hM : 0 ≤ M₁) (he : E = (L^100)⁻¹)
    (H : Estimates S N L M₁ M₂ E)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (hd : (N : ℝ) ^ (1 - δ) ≤ (A.card : ℝ)) :
    Hit A := by
  let f := indicator N A
  have hf : Small f := small_indicator A
  have hbf : Bounded f 1 := bounded_indicator A
  obtain ⟨a,ha,hsa,hra⟩ := approximate f hf M₁
  obtain ⟨b,hb,hsb,hrb⟩ := approximate f hf M₂
  have hba := bounded_budget hM ha
  have hm : (L^3)⁻¹ - 2*E ≤ two S a b := by
    have h₀ : (L^3)⁻¹ ≤ two S f f := H.first A hA hd
    have h₁ := (abs_le.mp (H.mean₁ _ _ hra hf)).2
    have h₂ := (abs_le.mp (H.mean₂ _ _ hsa hrb)).2
    linarith only [h₀, h₁, h₂, telescoping_two S f a b]
  have hq : four S a b a b - 4*E ≤ four S f f f f := by
    have h₁ := (abs_le.mp (H.inv₁ _ _ _ _ hra hf hbf hbf).1).1
    have h₂ := (abs_le.mp (H.inv₁ _ _ _ _ hra hsa hbf hbf).2).1
    have h₃ := (abs_le.mp (H.inv₂ _ _ _ _ hrb hf hba hba).1).1
    have h₄ := (abs_le.mp (H.inv₂ _ _ _ _ hrb hsb hba hba).2).1
    linarith only [h₁,h₂,h₃,h₄,telescoping S f a b]
  have hpos := positive_mass hL he hm (H.projection _ ha _ hb) hq
  by_contra hn
  exact (not_lt_of_ge ((no_hit_bound (N:=N) S A hn).trans H.repeats)) hpos

def M₁ (N : ℕ) := (N : ℝ) ^ (1 / 10^66 : ℝ)
def M₂ (N : ℕ) := (N : ℝ) ^ (1 / 10^14 : ℝ)
def scale (N : ℕ) := (N : ℝ) ^ δ

def AnalyticGoal : Prop :=
  ∀ᶠ N : ℕ in atTop, ∃ S : Finset Label,
    Estimates S N (scale N) (M₁ N) (M₂ N) ((scale N)^100)⁻¹

set_option maxRecDepth 4096 in
theorem reduction (h : AnalyticGoal) : RootClaim := by
  have hδ : 0 < δ := by unfold δ; positivity
  have hs : Tendsto scale atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  unfold RootClaim
  unfold AnalyticGoal at h
  filter_upwards [h, hs.eventually (eventually_ge_atTop 2)] with N hN hL
  obtain ⟨S, H⟩ := hN
  exact extraction hL (by unfold M₁; positivity) rfl H

theorem conditional_power (h : AnalyticGoal) : Target := of_roots (reduction h)

theorem conditional_answer (h : AnalyticGoal) : ¬ AlmostFull :=
  negative_answer (conditional_power h)



/- The actual sample for the asymptotic argument. The omitted axes and
   diagonals contain no primitive slope once K exceeds √2. -/
abbrev Pair := ℤ × ℤ

def side (r : ℕ) := Icc (-(r:ℤ)) (r:ℤ)

theorem side_card (r : ℕ) : (side r).card = 2*r+1 := by
  rw [side, Int.card_Icc]
  omega

def box (r : ℕ) := (side r) ×ˢ (side r)

def lengthSq (z : Pair) : ℝ := (z.1:ℝ)^2 + (z.2:ℝ)^2

def regular (z : Pair) : Prop := z.2 ≠ 0 ∧ z.1 ≠ z.2 ∧ z.1 ≠ -z.2

def K (N : ℕ) := (N:ℝ) ^ (1/1000:ℝ)
def radius (N : ℕ) := (N:ℝ) ^ (999/1000:ℝ)

open Classical in
def slopes (N : ℕ) : Finset Pair :=
  (box (2*⌊K N⌋₊+2)).filter fun z => regular z ∧ Int.gcd z.1 z.2 = 1 ∧
    (K N)^2 ≤ lengthSq z ∧ lengthSq z < (2*K N)^2

open Classical in
def lifts (N : ℕ) : Finset Pair :=
  (box (2*⌊radius N⌋₊+2)).filter fun z => lengthSq z ≤ (2*radius N)^2

def label (z l : Pair) : Label := ⟨z.1,z.2,l.1,l.2⟩

def makeLabel : Pair × Pair ↪ Label :=
  ⟨fun p => label p.1 p.2, by
    rintro ⟨⟨k,j⟩,h,b⟩ ⟨⟨k',j'⟩,h',b'⟩
    simp [label]
    tauto⟩

def sample (N : ℕ) := ((slopes N) ×ˢ (lifts N)).map makeLabel

theorem inner_box (N : ℕ) : box ⌊radius N⌋₊ ⊆ lifts N := by
  intro z hz
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  obtain ⟨hl,hr⟩ := mem_Icc.mp hx
  obtain ⟨hb,ht⟩ := mem_Icc.mp hy
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
    mem_Icc.mpr ⟨by omega,by omega⟩⟩, ?_⟩
  have hp : 0 ≤ radius N := by unfold radius; positivity
  have hd := Nat.floor_le hp
  have hx' : |(z.1:ℝ)| ≤ radius N :=
    le_trans (abs_le.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩) hd
  have hy' : |(z.2:ℝ)| ≤ radius N :=
    le_trans (abs_le.mpr ⟨by exact_mod_cast hb, by exact_mod_cast ht⟩) hd
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hx' 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hy' 2
  rw [sq_abs] at h₁ h₂
  unfold lengthSq
  nlinarith [sq_nonneg (radius N)]

def onLine (a b : ℤ) (z : Pair) := a*z.1 = b*z.2

open Classical in
def lineSet (t : Finset Pair) (a b : ℤ) := t.filter (onLine a b)

theorem line_bound {t : Finset Pair} {r : ℕ} (hs : t ⊆ box r) (a b : ℤ)
    (hab : a ≠ 0 ∨ b ≠ 0) : (lineSet t a b).card ≤ (side r).card := by
  classical
  rcases hab with ha|hb
  · refine card_le_card_of_injOn Prod.snd ?_ ?_
    · intro x hx
      exact (mem_product.mp (hs (mem_filter.mp hx).1)).2
    · intro x hx y hy he
      have h₁ : a*x.1 = b*x.2 := (mem_filter.mp hx).2
      have h₂ : a*y.1 = b*y.2 := (mem_filter.mp hy).2
      exact Prod.ext (mul_left_cancel₀ ha (h₁.trans ((congrArg (b*·) he).trans h₂.symm))) he
  · refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro x hx
      exact (mem_product.mp (hs (mem_filter.mp hx).1)).1
    · intro x hx y hy he
      have h₁ : a*x.1 = b*x.2 := (mem_filter.mp hx).2
      have h₂ : a*y.1 = b*y.2 := (mem_filter.mp hy).2
      exact Prod.ext he (mul_left_cancel₀ hb (h₁.symm.trans ((congrArg (a*·) he).trans h₂)))

theorem five_lines {k j h b : ℤ} (hr : regular (k,j))
    (hf : ¬ (label (k,j) (h,b)).Good) :
    h = 0 ∨ b = 0 ∨ h = b ∨ (k+j)*h=(k-j)*b ∨ (k-j)*h=(k+j)*b := by
  simp only [regular] at hr
  simp only [Label.Good, label, Label.x, Label.y, Label.u, Label.v] at hf
  obtain ⟨hj,hk,_⟩ := hr
  by_contra! H
  obtain ⟨hh,hb,hne,hp,hm⟩ := H
  have hjb := mul_ne_zero hj hb
  have hjh := mul_ne_zero hj hh
  have hd := mul_ne_zero (sub_ne_zero.mpr hk) (sub_ne_zero.mpr hne)
  have ha : k+j ≠ 0 := by omega
  have hs := mul_ne_zero ha (sub_ne_zero.mpr hne)
  apply hf
  exact ⟨fun e => hp (by linarith),fun e => hjb (by linarith),
    fun e => hd (by linarith),fun e => hs (by linarith),
    fun e => hjh (by linarith),fun e => hm (by linarith)⟩

open Classical in
theorem bad_card {t : Finset Pair} {r : ℕ} (hs : t ⊆ box r) {z : Pair} (hr : regular z) :
    (t.filter fun l => ¬ (label z l).Good).card ≤ 5 * (side r).card := by
  obtain ⟨k,j⟩ := z
  let a := lineSet t 1 0
  let b := lineSet t 0 1
  let c := lineSet t 1 1
  let d := lineSet t (k+j) (k-j)
  let e := lineSet t (k-j) (k+j)
  have sub : (t.filter fun l => ¬ (label (k,j) l).Good) ⊆ a ∪ b ∪ c ∪ d ∪ e := by
    rintro ⟨x,y⟩ h
    obtain ⟨ht,hf⟩ := mem_filter.mp h
    have h' := five_lines hr hf
    simp only [a,b,c,d,e,lineSet,mem_union,mem_filter,onLine,ht,true_and,zero_mul,
      one_mul,eq_comm (a := (0:ℤ))]
    tauto
  have hk : k-j ≠ 0 := sub_ne_zero.mpr hr.2.1
  have ha : a.card ≤ (side r).card := line_bound hs _ _ (by norm_num)
  have hb : b.card ≤ (side r).card := line_bound hs _ _ (by norm_num)
  have hc : c.card ≤ (side r).card := line_bound hs _ _ (by norm_num)
  have hd : d.card ≤ (side r).card := line_bound hs _ _ (Or.inr hk)
  have he : e.card ≤ (side r).card := line_bound hs _ _ (Or.inl hk)
  refine (card_le_card sub).trans ?_
  have h₁ := card_union_le a b
  have h₂ := card_union_le (a ∪ b) c
  have h₃ := card_union_le (a ∪ b ∪ c) d
  have h₄ := card_union_le (a ∪ b ∪ c ∪ d) e
  omega



theorem bad_sum (N : ℕ) :
    (∑ p ∈ sample N, p.bad) ≤ (slopes N).card * (5:ℝ) *
      ((side (2*⌊radius N⌋₊+2)).card : ℝ) := by
  classical
  rw [sample, sum_map, sum_product, mul_assoc]
  refine (sum_le_sum (g := fun _ => (5:ℝ) * (side (2*⌊radius N⌋₊+2)).card) ?_).trans ?_
  · intro z hz
    have h := bad_card (t:=lifts N) (r:=2*⌊radius N⌋₊+2) (filter_subset _ _)
      (z:=z) (mem_filter.mp hz).2.1
    change (∑ l ∈ lifts N, (label z l).bad) ≤ _
    have he (l : Pair) : (label z l).bad = if ¬ (label z l).Good then 1 else 0 := by
      unfold Label.bad
      split <;> simp_all
    simp only [he, sum_boole]
    exact_mod_cast h
  · simp

def width (N : ℕ) : ℝ := 2 * (⌊radius N⌋₊:ℝ) + 1

theorem many_lifts (N : ℕ) : width N ^ 2 ≤ ((lifts N).card : ℝ) := by
  have h := card_le_card (inner_box N)
  rw [box, card_product, side_card, ← sq] at h
  unfold width
  exact_mod_cast h

theorem repeat_bound (N : ℕ) : average (sample N) Label.bad ≤ 25 / width N := by
  have hw : 0 < width N := by unfold width; positivity
  have hc : ((sample N).card : ℝ) = ((slopes N).card : ℝ) * (lifts N).card := by
    simp [sample]
  unfold average
  by_cases hn : (sample N).card = 0
  · rw [hn]
    simp only [Nat.cast_zero, div_zero]
    positivity
  have hd : 0 < ((sample N).card : ℝ) := by positivity
  apply (div_le_div_iff₀ hd hw).mpr
  rw [hc]
  have hs : (0:ℝ) ≤ (slopes N).card := by positivity
  have hu : (5:ℝ) * (side (2*⌊radius N⌋₊+2)).card ≤ 25 * width N := by
    rw [side_card]
    unfold width
    push_cast
    linarith [show (0:ℝ) ≤ ⌊radius N⌋₊ by positivity]
  calc
    _ ≤ ((slopes N).card * (5:ℝ) * (side (2*⌊radius N⌋₊+2)).card) * width N :=
      mul_le_mul_of_nonneg_right (bad_sum N) hw.le
    _ ≤ ((slopes N).card * (25 * width N)) * width N := by
      rw [mul_assoc (↑(slopes N).card : ℝ) 5]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hs) hw.le
    _ = 25 * ((slopes N).card * (width N)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (many_lifts N) hs) (by norm_num)

set_option maxRecDepth 4096 in
theorem repeats_eventually :
    ∀ᶠ N : ℕ in atTop, average (sample N) Label.bad ≤ ((scale N)^100)⁻¹ := by
  let b : ℝ := 999/1000 - δ * (100:ℕ)
  have hb : 0 < b := by norm_num [b, δ]
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^b) atTop atTop :=
    (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 25), eventually_ge_atTop 1]
    with n ht' hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hw : 0 < width n := by unfold width; positivity
  have hL : 0 < (scale n)^100 := by unfold scale; positivity
  refine (repeat_bound n).trans ?_
  rw [← one_div]
  apply (div_le_div_iff₀ hw hL).mpr
  rw [one_mul]
  calc
    _ ≤ (n:ℝ)^b * (scale n)^100 := mul_le_mul_of_nonneg_right ht' hL.le
    _ = radius n := by
      rw [scale, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
      unfold radius b
      congr 1
      ring
    _ ≤ width n := by
      unfold width
      linarith [Nat.lt_floor_add_one (radius n), show (0:ℝ) ≤ ⌊radius n⌋₊ by positivity]

/-- This remaining obligation fixes the primitive slopes and disk lifts explicitly. -/
def WeightGoal : Prop :=
  ∀ᶠ N : ℕ in atTop,
    WeightEstimates (sample N) N (scale N) (M₁ N) (M₂ N) ((scale N)^100)⁻¹

theorem assemble (h : WeightGoal) : AnalyticGoal := by
  unfold WeightGoal at h
  unfold AnalyticGoal
  filter_upwards [h, repeats_eventually] with N hp hr
  exact ⟨sample N, hp, hr⟩

theorem power_from_weights (h : WeightGoal) : Target := conditional_power (assemble h)


/- The transition from one mean-square weight to two. We use unnormalized
   sums of absolute values and squared magnitudes on the N roots. -/
inductive Slot | x | u | y | v

def ordered (S : Finset Label) (i : Slot) (h a b c : Vec N) : ℝ :=
  match i with
  | .x => four S h b a c
  | .u => four S a b h c
  | .y => four S b h c a
  | .v => four S b a c h

theorem value_smul (t : ℝ) (f : Vec N) (z : ℤ) :
    value (t • f) z = t * value f z := by
  unfold value
  split <;> simp

theorem ordered_scale (S : Finset Label) (i : Slot) (h a b c : Vec N) (s t : ℝ) :
    ordered S i h (s • a) (t • b) (t • c) = s * t^2 * ordered S i h a b c := by
  cases i <;> simp only [ordered, four, average, ← mul_div_assoc, mul_sum]
  all_goals
    congr 1
    apply sum_congr rfl
    intro p _
    simp only [value_smul]
    ring

theorem ordered_sub (S : Finset Label) (i : Slot) (h a b c d : Vec N) :
    ordered S i h (a-d) b c = ordered S i h a b c - ordered S i h d b c := by
  cases i <;> simp only [ordered, four, average, ← sub_div, ← sum_sub_distrib]
  all_goals
    congr 1
    apply sum_congr rfl
    intro p _
    simp only [value_sub]
    ring

def cut (T : ℝ) (a : Vec N) : Vec N :=
  WithLp.toLp 2 fun i => if |a i| ≤ T then a i else 0

def absSum (a : Vec N) := ∑ i, |a i|

theorem cut_bounded {T : ℝ} (ht : 0 ≤ T) (a : Vec N) : Bounded (cut T a) T := by
  intro i
  simp only [cut,PiLp.toLp_apply]
  split <;> simp_all

theorem cut_tail (T : ℝ) {a : Vec N} (ha : Small a) :
    T * absSum (a - cut T a) ≤ (N : ℝ) := by
  unfold Small at ha
  rw [EuclideanSpace.norm_sq_eq] at ha
  unfold absSum
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_) ha
  intro i _
  simp only [PiLp.sub_apply, cut, Real.norm_eq_abs]
  split
  · simp [sq_nonneg]
  · rename_i h
    rw [sub_zero, sq]
    exact mul_le_mul_of_nonneg_right (le_of_not_ge h) (abs_nonneg _)

theorem normalize {t : ℝ} (ht : 0 < t) {f : Vec N} (h : Bounded f t) :
    Bounded (t⁻¹ • f) 1 := by
  intro i
  change |t⁻¹ * f i| ≤ 1
  rw [abs_mul,abs_of_pos (inv_pos.mpr ht),inv_mul_le_iff₀ ht,mul_one]
  exact h i

def OneInput (S : Finset Label) (N : ℕ) (M X : ℝ) : Prop :=
  ∀ (i : Slot) (h a b c : Vec N), Residual h M → Bounded a 1 → Bounded b 1 →
    Bounded c 1 → |ordered S i h a b c| ≤ X

/-- Integrated form of (5) in the second (opposite) coordinate. -/
def Fibers (S : Finset Label) (N : ℕ) (Y : ℝ) : Prop :=
  ∀ (i : Slot) (h a b c : Vec N), Small h → Bounded b 1 → Bounded c 1 →
    |ordered S i h a b c| ≤ Y * (absSum a / N)

theorem two_inputs {S : Finset Label} (hn : 0 < (N : ℝ)) {M X Y T B : ℝ}
    (hy : 0 ≤ Y) (ht : 0 < T) (hb : 0 < B)
    (H : OneInput S N M X) (G : Fibers S N Y) (i : Slot) (h a b c : Vec N)
    (hr : Residual h M) (ha : Small a) (h₁ : Bounded b B) (h₂ : Bounded c B) :
    |ordered S i h a b c| ≤ B^2 * (T * X + Y * T⁻¹) := by
  let b' := B⁻¹ • b
  let c' := B⁻¹ • c
  let d := cut T a
  have hb' : Bounded b' 1 := normalize hb h₁
  have hc' : Bounded c' 1 := normalize hb h₂
  have hd : Bounded d T := cut_bounded ht.le a
  have hcut := H i h (T⁻¹ • d) b' c' hr (normalize ht hd) hb' hc'
  have hx : |ordered S i h d b' c'| ≤ T * X := by
    have e := ordered_scale S i h d b' c' T⁻¹ 1
    simp only [one_smul,one_pow,mul_one] at e
    rw [e, abs_mul, abs_of_pos (inv_pos.mpr ht), inv_mul_le_iff₀ ht] at hcut
    exact hcut
  have ht' : absSum (a-d) / N ≤ T⁻¹ := by
    rw [← one_div, div_le_div_iff₀ hn ht,one_mul,mul_comm]
    exact cut_tail T ha
  have htail := (G i h (a-d) b' c' hr.1 hb' hc').trans
    (mul_le_mul_of_nonneg_left ht' hy)
  rw [ordered_sub] at htail
  have hall : |ordered S i h a b' c'| ≤ T*X+Y*T⁻¹ := by
    have hsub := abs_add_le (ordered S i h d b' c')
      (ordered S i h a b' c' - ordered S i h d b' c')
    rw [add_sub_cancel] at hsub
    exact hsub.trans (add_le_add hx htail)
  have e := ordered_scale S i h a b c 1 B⁻¹
  simp only [one_smul,one_mul,inv_pow] at e
  unfold b' c' at hall
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < (B^2)⁻¹),
    inv_mul_le_iff₀ (by positivity : 0 < B^2)] at hall
  exact hall



/- Fixed positive powers throughout. The estimates are stated for real data.
   Taking the phase offset that aligns a complex correlation yields the real test. -/
def InverseGoal : Prop :=
  ∀ b : ℝ, 0 < b → b ≤ 1/10^60 → ∀ᶠ n : ℕ in atTop,
    ∀ (i : Slot) (h a f g : Vec n), Small h → Bounded a 1 → Bounded f 1 → Bounded g 1 →
    (n:ℝ)^(-b) ≤ |ordered (sample n) i h a f g| →
    ∃ p q r : ℝ, (n:ℝ)*(n:ℝ)^(-(10^48*b)) ≤ ⟪h, wave n p q r⟫

def FiberGoal : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, Fibers (sample n) n ((n:ℝ)^η)

def err (n : ℕ) := ((scale n)^100)⁻¹

theorem err_eq (n : ℕ) : err n = (n:ℝ)^(-(δ*100)) := by
  unfold err scale
  rw [Real.rpow_neg (by positivity)]
  simpa using congrArg (fun x : ℝ => x⁻¹)
    (Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ n) δ 100).symm

theorem absorb (c : ℝ) {x y : ℝ} (hlt : x < y) :
    ∀ᶠ n : ℕ in atTop, c * (n:ℝ)^x ≤ (n:ℝ)^y := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(y-x)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hlt)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop c),eventually_ge_atTop 1]
    with n hc hn
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  change c ≤ (n:ℝ) ^ (y-x) at hc
  rwa [Real.rpow_sub h, le_div_iff₀ (by positivity)] at hc

theorem one_of_inverse (H : InverseGoal) {b ε : ℝ} (hb : 0 < b)
    (hb' : b ≤ 1 / 10^60) (he : 10^48*b < ε) :
    ∀ᶠ n : ℕ in atTop, OneInput (sample n) n ((n:ℝ)^ε) ((n:ℝ)^(-b)) := by
  filter_upwards [H b hb hb', eventually_gt_atTop 1] with n hN hn
  have h1 : (1:ℝ) < n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  intro i h a f g hr ha hf hg
  by_contra! hbad
  obtain ⟨p,q,r,ht⟩ := hN i h a f g hr.1 ha hf hg hbad.le
  have hs := (mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ (n:ℝ)^ε)).trans (hr.2 p q r)
  rw [mul_left_comm, ← Real.rpow_add hp] at hs
  have hm := Real.rpow_lt_rpow_of_exponent_lt h1
    (by linarith : (0:ℝ) < ε + -(10^48*b))
  rw [Real.rpow_zero] at hm
  exact (not_lt_of_ge hs) (by simpa using mul_lt_mul_of_pos_left hm hp)

theorem rescaled_error {n b e : ℝ} (hn : 1 ≤ n) (hb : 0 < b) :
    (n^e)^2 * (n^(b/2)*n^(-b) + n^(b/8)*(n^(b/2))⁻¹) ≤
    2*n^(2*e-3*b/8) := by
  have hn0 : 0 < n := by linarith
  rw [← Real.rpow_mul_natCast hn0.le, ← Real.rpow_neg hn0.le,
    ← Real.rpow_add hn0, ← Real.rpow_add hn0, mul_add, ← Real.rpow_add hn0,
    ← Real.rpow_add hn0, two_mul]
  apply add_le_add <;> apply Real.rpow_le_rpow_of_exponent_le hn <;> norm_num <;> linarith

def Mixed (n : ℕ) (M B : ℝ) : Prop :=
  ∀ (i : Slot) (h a f g : Vec n), Residual h M → Small a → Bounded f B → Bounded g B →
    |ordered (sample n) i h a f g| ≤ err n

set_option maxRecDepth 4096 in
theorem mixed_of_inverse (H : InverseGoal) (G : FiberGoal) {b ε e : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1/10^60) (he : 10^48*b < ε)
    (hg : 2*e-3*b/8 < -(δ*100)) :
    ∀ᶠ n : ℕ in atTop, Mixed n ((n:ℝ)^ε) ((n:ℝ)^e) := by
  filter_upwards [one_of_inverse H hb hb' he, G (b/8) (by positivity), absorb 2 hg,
    eventually_ge_atTop 1] with n hi hf hu hn
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnp : 0 < (n:ℝ) := by linarith
  intro i h a f g hr ha h₁ h₂
  rw [err_eq]
  exact (two_inputs (T:=(n:ℝ)^(b/2)) hnp (by positivity) (by positivity)
    (by positivity) hi hf i h a f g hr ha h₁ h₂).trans ((rescaled_error hn1 hb).trans hu)

set_option maxRecDepth 4096 in
theorem replacement_budget (H : InverseGoal) (G : FiberGoal) :
    ∀ᶠ n : ℕ in atTop, Mixed n (M₁ n) 1 ∧ Mixed n (M₂ n) (M₁ n) := by
  have h₁ := mixed_of_inverse H G (b:=1/10^116) (ε:=1/10^66) (e:=0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [δ])
  have h₂ := mixed_of_inverse H G (b:=1/10^64) (ε:=1/10^14) (e:=1/10^66)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [δ])
  filter_upwards [h₁,h₂] with n ha hb
  rw [Real.rpow_zero] at ha
  exact ⟨ha,hb⟩



/-- Form of (3) with the constant 500 from log P absorbed into c. -/
def PrimeGoal : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ A ⊆ Icc 1 n,
    c * ((A.card:ℝ)/n)^2 / Real.log n - C*(n:ℝ)^(-(1/500:ℝ)) ≤
      two (sample n) (indicator n A) (indicator n A)

/-- The quantitative first moment continuity from (6). -/
def ContinuityGoal : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ h f : Vec n, Residual h ((n:ℝ)^ε) → Small f →
      |two (sample n) h f| ≤ (n:ℝ)^(-ε/3) ∧ |two (sample n) f h| ≤ (n:ℝ)^(-ε/3)

/-- Restriction of (2) to real tensor products of interval phase sums. -/
def ProjectionGoal : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ X Y : ℝ, 1 ≤ X → 1 ≤ Y →
    ∀ a ∈ budget n X, ∀ b ∈ budget n Y,
      (two (sample n) a b)^2 - C*(n:ℝ)^(-(1/10^12:ℝ)) * (X*Y)^2 ≤
        four (sample n) a b a b

set_option maxRecDepth 4096 in
theorem log_saving {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 2*Real.log n ≤ c * (n:ℝ)^δ := by
  have hd : 0 < δ := by unfold δ; positivity
  have hp : 0 < δ/2 := by positivity
  filter_upwards [absorb (2/(δ/2)/c) (show δ/2 < δ by linarith)] with n h
  have ht := Real.log_le_rpow_div (Nat.cast_nonneg n) hp
  calc
    _ ≤ 2*((n:ℝ)^(δ/2)/(δ/2)) := by linarith
    _ = c*(2/(δ/2)/c*(n:ℝ)^(δ/2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h hc.le

set_option maxRecDepth 4096 in
theorem first_budget (P : PrimeGoal) :
    ∀ᶠ n : ℕ in atTop, ∀ A ⊆ Icc 1 n, (n:ℝ)^(1-δ) ≤ (A.card:ℝ) →
      ((scale n)^3)⁻¹ ≤ two (sample n) (indicator n A) (indicator n A) := by
  obtain ⟨c,C,hc,_,hp⟩ := P
  have he : -(1/500:ℝ) < -(δ*3) := by norm_num [δ]
  filter_upwards [hp, log_saving hc, absorb C he, eventually_gt_atTop 1] with n hm hl he' hn
  intro A ha hd
  have hn1 : (1:ℝ) < n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hlog := Real.log_pos hn1
  have hL : 0 < scale n := by unfold scale; positivity
  have hd' : (scale n)⁻¹ ≤ (A.card:ℝ) / n := by
    rw [le_div_iff₀ hn0,mul_comm,← div_eq_mul_inv,scale]
    rwa [Real.rpow_sub hn0,Real.rpow_one] at hd
  have ht : C * (n:ℝ)^(-(1 / 500:ℝ)) ≤ ((scale n)^3)⁻¹ := by
    unfold scale
    rw [← Real.rpow_mul_natCast hn0.le,← Real.rpow_neg hn0.le]
    simpa using he'
  have hmain : 2 * ((scale n)^3)⁻¹ ≤ c * ((A.card:ℝ)/n)^2 / Real.log n := by
    apply (le_div_iff₀ hlog).mpr
    have hlow := pow_le_pow_left₀ (by positivity) hd' 2
    calc
      _ = (2 * Real.log n) * ((scale n)^3)⁻¹ := by ring
      _ ≤ (c * scale n) * ((scale n)^3)⁻¹ :=
        mul_le_mul_of_nonneg_right hl (by positivity)
      _ = c * ((scale n)⁻¹)^2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow hc.le
  linarith only [ht,hmain,hm A ha]

set_option maxRecDepth 4096 in
theorem continuity_budget (H : ContinuityGoal) {ε : ℝ}
    (he : 0 < ε) (hg : -ε/3 < -(δ*100)) :
    ∀ᶠ n : ℕ in atTop, ∀ h f : Vec n, Residual h ((n:ℝ)^ε) → Small f →
      |two (sample n) h f| ≤ err n ∧ |two (sample n) f h| ≤ err n := by
  filter_upwards [H ε he, eventually_ge_atTop 1] with n hh hn
  intro h f hr hs
  have hle : (n:ℝ)^(-ε/3) ≤ err n := by
    rw [err_eq]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hg.le
  exact ⟨(hh h f hr hs).1.trans hle, (hh h f hr hs).2.trans hle⟩

set_option maxRecDepth 4096 in
theorem projection_budget (H : ProjectionGoal) :
    ∀ᶠ n : ℕ in atTop, ∀ a ∈ budget n (M₁ n), ∀ b ∈ budget n (M₂ n),
      (two (sample n) a b)^2 - err n ≤ four (sample n) a b a b := by
  obtain ⟨C,_,hp⟩ := H
  have he : -(1/10^12:ℝ)+(1/10^66+1/10^14)*(2:ℕ) < -(δ*100) := by norm_num [δ]
  filter_upwards [hp, absorb C he, eventually_ge_atTop 1] with n hh hC hn
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  intro a ha b hb
  have h1 : 1 ≤ M₁ n := Real.one_le_rpow hn1 (by norm_num)
  have h2 : 1 ≤ M₂ n := Real.one_le_rpow hn1 (by norm_num)
  refine le_trans (sub_le_sub_left ?_ _) (hh _ _ h1 h2 a ha b hb)
  rw [err_eq,M₁,M₂,← Real.rpow_add hn0,← Real.rpow_mul_natCast hn0.le,
    mul_assoc, ← Real.rpow_add hn0]
  exact hC

set_option maxRecDepth 4096 in
theorem weight_reduction (P : PrimeGoal) (C : ContinuityGoal) (G : FiberGoal)
    (I : InverseGoal) (B : ProjectionGoal) : WeightGoal := by
  have h₁ := continuity_budget C (ε:=1/10^66) (by norm_num) (by norm_num [δ])
  have h₂ := continuity_budget C (ε:=1/10^14) (by norm_num) (by norm_num [δ])
  unfold WeightGoal
  filter_upwards [first_budget P, h₁, h₂, replacement_budget I G, projection_budget B]
    with n hp hc hd hi hb
  refine ⟨hp, fun h f hr hs => (hc h f hr hs).1, fun f h hs hr => (hd h f hr hs).2,
    ?_, ?_, hb⟩
  · intro h a b c hr hs hf hg
    exact ⟨hi.1 .x h a b c hr hs hf hg, hi.1 .u h a b c hr hs hf hg⟩
  · intro h a b c hr hs hf hg
    exact ⟨hi.2 .y h a b c hr hs hf hg, hi.2 .v h a b c hr hs hf hg⟩

/-- Conditional theorem. All five named antecedents still require proofs. -/
theorem from_estimates (P : PrimeGoal) (C : ContinuityGoal) (G : FiberGoal)
    (I : InverseGoal) (B : ProjectionGoal) : Target :=
  power_from_weights (weight_reduction P C G I B)



theorem answer_from_estimates (P : PrimeGoal) (C : ContinuityGoal) (G : FiberGoal)
    (I : InverseGoal) (B : ProjectionGoal) : ¬ AlmostFull :=
  negative_answer (from_estimates P C G I B)



/- Pairwise comparison and arbitrarily many phases (Appendix B).
   Convex combinations are taken only after choosing one Gram vector per atom. -/
theorem gram_hull {U : Type} [AddCommGroup U] [Module ℝ U]
    (D : U →ₗ[ℝ] U →ₗ[ℝ] ℝ) (A : Set U) {m : ℕ} (v : U → Vec m) (E : ℝ)
    (h : ∀ p ∈ A, ∀ q ∈ A, ⟪v p,v q⟫ - E ≤ D p q) {x : U}
    (hx : x ∈ convexHull ℝ A) : -E ≤ D x x := by
  obtain ⟨ι,inst,w,z,hw,h1,hz,hs⟩ := mem_convexHull_iff_exists_fintype.mp hx
  let u : Vec m := ∑ i, w i • v (z i)
  have layer (y : U) (hy : y ∈ A) : ⟪u,v y⟫ - E ≤ D x y := by
    have he := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (h (z i) (hz i) y hy) (hw i)
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul] at he
    rw [← hs, map_sum, LinearMap.sum_apply]
    unfold u
    simpa only [sum_inner, real_inner_smul_left, map_smul, LinearMap.smul_apply,
      smul_eq_mul] using he
  have last : ⟪u,u⟫ - E ≤ D x x := by
    have he := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (layer (z i) (hz i)) (hw i)
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul] at he
    rw [show D x x = D x (∑ i, w i • z i) from congrArg (D x) hs.symm, map_sum]
    change ⟪u,∑ i, w i • v (z i)⟫ - E ≤ _
    simpa only [inner_sum, real_inner_smul_right, map_smul, smul_eq_mul] using he
  rw [real_inner_self_eq_norm_sq] at last
  linarith [sq_nonneg ‖u‖]

abbrev Plane := (Label → ℝ) × (Label → ℝ)

theorem avg_add (S : Finset Label) (f g : Label → ℝ) :
    average S (fun p => f p + g p) = average S f + average S g := by
  simp only [average, sum_add_distrib, add_div]

theorem avg_mul (S : Finset Label) (a : ℝ) (f : Label → ℝ) :
    average S (fun p => a * f p) = a * average S f := by
  simp only [average, ← mul_sum, mul_div_assoc]

def covariance (S : Finset Label) : Plane →ₗ[ℝ] Plane →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p q : Plane =>
    average S (fun s => p.1 s*q.2 s) - average S p.1 * average S q.1)
  (by
    intro x y z
    change average S (fun s => (x.1 s+y.1 s)*z.2 s) -
      average S (fun s => x.1 s+y.1 s)*average S z.1 = _
    simp only [add_mul, avg_add]
    ring)
  (by
    intro a x z
    change average S (fun s => (a*x.1 s)*z.2 s) -
      average S (fun s => a*x.1 s)*average S z.1 = _
    simp only [mul_assoc, avg_mul, smul_eq_mul]
    ring)
  (by
    intro z x y
    change average S (fun s => z.1 s*(x.2 s+y.2 s)) -
      average S z.1*average S (fun s => x.1 s+y.1 s) = _
    simp only [mul_add,avg_add]
    ring)
  (by
    intro a z x
    change average S (fun s => z.1 s*(a*x.2 s)) -
      average S z.1*average S (fun s => a*x.1 s) = _
    have he (s : Label) : z.1 s*(a*x.2 s) = a*(z.1 s*x.2 s) := by ring
    simp only [he, avg_mul, smul_eq_mul]
    ring)

theorem value_add (f g : Vec N) (n : ℤ) :
    value (f+g) n = value f n + value g n := by
  unfold value
  split <;> simp

def tensorValues (N : ℕ) : Vec N →ₗ[ℝ] Vec N →ₗ[ℝ] Plane :=
  LinearMap.mk₂ ℝ (fun a b : Vec N =>
    ((fun s : Label => value a s.x * value b s.y),
     (fun s : Label => value a s.u * value b s.v)))
  (by intro a b c; ext s <;> simp [value_add,add_mul])
  (by intro t a b; ext s <;> simp [value_smul,mul_assoc])
  (by intro a b c; ext s <;> simp [value_add,mul_add])
  (by intro t a b; ext s <;> simp [value_smul]; all_goals ring)

def generators (N : ℕ) (M : ℝ) : Set (Vec N) :=
  {0} ∪ {u | ∃ a b c : ℝ, u = M • wave N a b c}

def tensors (N : ℕ) (X Y : ℝ) : Set Plane :=
  {z | ∃ a ∈ generators N X, ∃ b ∈ generators N Y, z = tensorValues N a b}



theorem tensor_budget {X Y : ℝ} {a b : Vec N} (ha : a ∈ budget N X) (hb : b ∈ budget N Y) :
    tensorValues N a b ∈ closedConvexHull ℝ (tensors N X Y) := by
  let A := closedConvexHull ℝ (tensors N X Y)
  have hc : Convex ℝ A := convex_closedConvexHull
  have hd : IsClosed A := isClosed_closedConvexHull
  let L := (tensorValues N).flip b
  have hL : generators N X ⊆ L ⁻¹' A := by
    intro x hx
    have hx' : generators N Y ⊆ tensorValues N x ⁻¹' A := by
      intro y hy
      exact subset_closedConvexHull (s:=tensors N X Y) (𝕜:=ℝ) ⟨x,hx,y,hy,rfl⟩
    exact closedConvexHull_min hx' (hc.linear_preimage (tensorValues N x))
      (hd.preimage (tensorValues N x).continuous_of_finiteDimensional) hb
  exact closedConvexHull_min hL (hc.linear_preimage L)
    (hd.preimage L.continuous_of_finiteDimensional) ha

theorem covariance_continuous (S : Finset Label) :
    Continuous (fun x : Plane => covariance S x x) := by
  simp only [covariance, LinearMap.mk₂_apply, average]
  fun_prop

theorem diagonal {S : Finset Label} {X Y E : ℝ} {m : ℕ} (v : Plane → Vec m)
    (h : ∀ p ∈ tensors N X Y, ∀ q ∈ tensors N X Y,
      ⟪v p,v q⟫ - E ≤ covariance S p q)
    {a b : Vec N} (ha : a ∈ budget N X) (hb : b ∈ budget N Y) :
    (two S a b)^2 - E ≤ four S a b a b := by
  have hh : convexHull ℝ (tensors N X Y) ⊆ {x | -E ≤ covariance S x x} :=
    fun _ hx => gram_hull (covariance S) _ v E h hx
  have hc : IsClosed {x | -E ≤ covariance S x x} :=
    isClosed_le continuous_const (covariance_continuous S)
  have hz := tensor_budget ha hb
  rw [closedConvexHull_eq_closure_convexHull] at hz
  have hq := closure_minimal hh hc hz
  change -E ≤ covariance S (tensorValues N a b) (tensorValues N a b) at hq
  simp only [covariance, LinearMap.mk₂_apply, tensorValues, ← mul_assoc] at hq
  unfold two four
  linarith only [hq]

/-- Pairwise, centered version of (B2). The vector assignment precedes both atoms. -/
def GramGoal : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ X Y : ℝ, 1 ≤ X → 1 ≤ Y →
    ∃ m : ℕ, ∃ v : Plane → Vec m,
    ∀ p ∈ tensors n X Y, ∀ q ∈ tensors n X Y,
      ⟪v p,v q⟫ - C*(n:ℝ)^(-(1/10^12:ℝ))*(X*Y)^2 ≤ covariance (sample n) p q

theorem projection_from_gram (G : GramGoal) : ProjectionGoal := by
  obtain ⟨C,hc,h⟩ := G
  refine ⟨C,hc,?_⟩
  filter_upwards [h] with n hn
  intro X Y hx hy a ha b hb
  obtain ⟨m,v,hv⟩ := hn X Y hx hy
  exact diagonal v hv ha hb

theorem from_pairwise (P : PrimeGoal) (C : ContinuityGoal) (G : FiberGoal)
    (I : InverseGoal) (B : GramGoal) : Target :=
  from_estimates P C G I (projection_from_gram B)



/-- Centering the common model in the actual finite probability space. -/
def centered (S : Finset Label) (f : Label → ℝ) : Vec (Fintype.card S) :=
  WithLp.toLp 2 fun i => (f ((Fintype.equivFin S).symm i) - average S f) /
    Real.sqrt (S.card : ℝ)

theorem avg_center (S : Finset Label) (f g : Label → ℝ) :
    average S (fun s => (f s - average S f) * (g s - average S g)) =
      average S (fun s => f s*g s) - average S f * average S g := by
  by_cases hs : S.card = 0
  · simp [average,hs]
  have hp : (S.card:ℝ) ≠ 0 := by exact_mod_cast hs
  simp only [average, sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, nsmul_eq_mul]
  field_simp
  ring

theorem centered_inner (S : Finset Label) (f g : Label → ℝ) :
    ⟪centered S f,centered S g⟫ =
    average S (fun s => f s*g s) - average S f * average S g := by
  rw [← avg_center, PiLp.inner_apply]
  let h (s : Label) := (f s-average S f)*(g s-average S g)/(S.card:ℝ)
  trans ∑ i, h (((Fintype.equivFin S).symm i).val)
  · refine sum_congr rfl fun i _ => ?_
    simp only [centered,PiLp.toLp_apply,Real.inner_apply,div_mul_div_comm,h,
      ← sq,Real.sq_sqrt (Nat.cast_nonneg _)]
  · rw [Equiv.sum_comp (Fintype.equivFin S).symm (fun s : S => h s.val)]
    change ∑ s ∈ S.attach, h s.val = _
    rw [sum_attach]
    exact (sum_div _ _ _).symm

theorem product_error {x y a b L t : ℝ} (hx : |x| ≤ L) (hb : |b| ≤ L)
    (h₁ : |x-a| ≤ t*L) (h₂ : |y-b| ≤ t*L) (ht : 0 ≤ t) (hL : 0 ≤ L) :
    x*y-a*b ≤ 2*t*L^2 := by
  calc
    _ = x*(y-b)+(x-a)*b := by ring
    _ ≤ |x| * |y-b| + |x-a| * |b| := by
      rw [← abs_mul, ← abs_mul]
      exact add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ L*(t*L) + (t*L)*L := add_le_add (mul_le_mul hx h₂ (abs_nonneg _) hL)
        (mul_le_mul h₁ hb (abs_nonneg _) (mul_nonneg ht hL))
    _ = _ := by ring

/-- Real tensor version of the uncentered model comparison. Each p includes
    the values at both Z and W. The same projected function is used in all pairs. -/
def ModelGoal : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ X Y : ℝ, 1 ≤ X → 1 ≤ Y →
    ∃ M : Plane → Label → ℝ, ∀ p ∈ tensors n X Y,
      |average (sample n) p.1| ≤ X*Y ∧
      |average (sample n) (M p)| ≤ X*Y ∧
      |average (sample n) p.1 - average (sample n) (M p)| ≤
        C*(n:ℝ)^(-(1/10^12:ℝ))*(X*Y) ∧
      ∀ q ∈ tensors n X Y,
        |average (sample n) (fun s => p.1 s*q.2 s) -
          average (sample n) (fun s => M p s*M q s)| ≤
          C*(n:ℝ)^(-(1/10^12:ℝ))*(X*Y)^2

theorem gram_of_model (H : ModelGoal) : GramGoal := by
  obtain ⟨C,hC,h⟩ := H
  refine ⟨3*C, by positivity, ?_⟩
  filter_upwards [h] with n hn
  intro X Y hx hy
  obtain ⟨M,hm⟩ := hn X Y hx hy
  refine ⟨Fintype.card (sample n), fun p => centered (sample n) (M p), ?_⟩
  intro p hp q hq
  obtain ⟨h₁,_,h₃,h₄⟩ := hm p hp
  obtain ⟨_,h₂,h₅,_⟩ := hm q hq
  have hx0 : 0 < X := by linarith
  have hy0 : 0 < Y := by linarith
  have hprod := product_error h₁ h₂ h₃ h₅ (by positivity) (by positivity)
  have hpair := (abs_le.mp (h₄ q hq)).1
  rw [centered_inner]
  simp only [covariance,LinearMap.mk₂_apply]
  linarith only [hprod,hpair]

theorem from_model (P : PrimeGoal) (C : ContinuityGoal) (G : FiberGoal)
    (I : InverseGoal) (B : ModelGoal) : Target :=
  from_pairwise P C G I (gram_of_model B)



/- Independent divisor route for opposite coordinates. -/
theorem divisor_growth {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ C * (n:ℝ)^ε := by
  have ht := tendsto_rpow_atTop he
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((ht.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2) :
      ∀ᶠ p : ℕ in atTop, 2 ≤ (p:ℝ)^ε)
  let B := (2:ℝ)^ε
  have hB : 1 < B := Real.one_lt_rpow (by norm_num) he
  let A := 1 + (B-1)⁻¹
  have ha : 1 ≤ A := le_add_of_nonneg_right (inv_nonneg.mpr (by linarith))
  have hap : 0 < A := by linarith
  have hAB : 1 ≤ A*(B-1) := by
    unfold A
    rw [add_mul,one_mul,inv_mul_cancel₀ (by linarith)]
    linarith
  refine ⟨A^T,one_le_pow₀ ha,?_⟩
  intro n hn
  let f (p : ℕ) := if p < T then A else 1
  let v (p : ℕ) := (p : ℝ)^(n.factorization p)
  have hfac (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p:ℝ)+1 ≤ f p * (v p)^ε := by
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hz : 0 ≤ (p:ℝ) := by positivity
    unfold f v
    rw [← Real.rpow_natCast_mul hz, mul_comm ((n.factorization p:ℕ):ℝ),
      Real.rpow_mul_natCast hz]
    have hp' : B ≤ (p:ℝ)^ε := Real.rpow_le_rpow (by norm_num) h2 he.le
    have hq := one_add_mul_sub_le_pow (show -1 ≤ (p:ℝ)^ε by linarith) (n.factorization p)
    have hk : 0 ≤ (n.factorization p:ℝ) := by positivity
    split
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left hq hap.le)
      have h₁ := mul_le_mul_of_nonneg_left hp' hap.le
      have h₂ := mul_le_mul_of_nonneg_left (show 1 ≤ A*((p:ℝ)^ε-1) by linarith) hk
      linarith
    · rename_i h
      have h₁ : 2 ≤ (p:ℝ)^ε := hT p (le_of_not_gt h)
      rw [one_mul]
      nlinarith
  have hprod : (∏ p ∈ n.primeFactors, f p) ≤ A^T := by
    unfold f
    rw [← prod_filter, prod_const]
    apply pow_le_pow_right₀ ha
    have hh : n.primeFactors.filter (fun p => p < T) ⊆ range T :=
      fun _ h => mem_range.mpr (mem_filter.mp h).2
    simpa using card_le_card hh
  have hrad (t : Finset ℕ) : (∏ p ∈ t, (v p)^ε) = (∏ p ∈ t, v p)^ε := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert p t h ih =>
      have hv : 0 ≤ v p := by unfold v; positivity
      have hs : 0 ≤ ∏ x ∈ t, v x := prod_nonneg fun x _ => by unfold v; positivity
      rw [prod_insert h, prod_insert h, ih, Real.mul_rpow hv hs]
  have hvn : (∏ p ∈ n.primeFactors, v p) = (n:ℝ) := by
    unfold v
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  rw [Nat.card_divisors hn.ne',Nat.cast_prod]
  simp only [Nat.cast_add,Nat.cast_one]
  refine le_trans (Finset.prod_le_prod₀ (fun i _ => by positivity) hfac) ?_
  rw [prod_mul_distrib,hrad,hvn]
  exact mul_le_mul_of_nonneg_right hprod (by positivity)

theorem totient_divisors (n : ℕ) (hn : 0 < n) : n ≤ n.divisors.card * n.totient := by
  calc
    n = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
    _ ≤ ∑ _d ∈ n.divisors, n.totient := by
      apply sum_le_sum
      intro d hd
      exact Nat.le_of_dvd (Nat.totient_pos.mpr hn)
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = _ := by simp



def Cap (n : ℕ) (U : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 2*n → (m.divisors.card:ℝ) ≤ U

theorem cap_eventually {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Cap n ((n:ℝ)^ε) := by
  obtain ⟨C,hC,h⟩ := divisor_growth (show 0 < ε/2 by positivity)
  filter_upwards [absorb (C*(2:ℝ)^(ε/2)) (show ε/2 < ε by linarith)] with n hh
  intro m hm hmn
  refine (h m hm).trans ?_
  have hl : (m:ℝ) ≤ 2*n := by exact_mod_cast hmn
  calc
    _ ≤ C*((2*(n:ℝ))^(ε/2)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hl (by positivity))
        (by linarith)
    _ ≤ _ := by rw [Real.mul_rpow (by norm_num) (by positivity),← mul_assoc]; exact hh

theorem scale_product (n : ℕ) (hn : 0 < n) : K n * radius n = (n:ℝ) := by
  unfold K radius
  rw [← Real.rpow_add (by positivity : 0 < (n:ℝ))]
  norm_num

theorem scale_le (n : ℕ) (hn : 0 < n) : K n ≤ (n:ℝ) := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1/1000:ℝ) ≤ 1)
  rwa [Real.rpow_one] at h

theorem slopes_lower (n : ℕ) (hn : 0 < n) (hk : 8 ≤ K n) {U : ℝ}
    (hu : 0 ≤ U) (hd : Cap n U) : K n^2 ≤ 4*U*((slopes n).card:ℝ) := by
  classical
  let k (i : ℕ) := ⌊K n⌋₊ + 1 + i
  let r := ⌊K n/4⌋₊+1
  let t (i : ℕ) := (range (k i)).filter (fun j => (k i).Coprime j)
  let a := (range r).sigma t
  let emb (z : Σ _ : ℕ, ℕ) : Pair := (k z.1,z.2)
  have h₀ : 0 ≤ K n := by linarith
  have hlo (i : ℕ) : K n < (k i:ℝ) := by
    unfold k
    push_cast
    linarith [Nat.lt_floor_add_one (K n), (Nat.cast_nonneg i : 0 ≤ (i:ℝ))]
  have hhi (i : ℕ) (hi : i ∈ range r) : (k i:ℝ) ≤ (11/8)*K n := by
    have hi' : i ≤ ⌊K n / 4⌋₊ := Nat.le_of_lt_succ (mem_range.mp hi)
    have h : (i:ℝ) ≤ K n/4 :=
      le_trans (Nat.cast_le.mpr hi') (Nat.floor_le (by positivity))
    unfold k
    push_cast
    linarith [Nat.floor_le h₀]
  have hmap : Set.MapsTo emb a (slopes n) := by
    rintro ⟨i,j⟩ hz
    obtain ⟨hi,hj⟩ := mem_sigma.mp hz
    obtain ⟨hj',hc⟩ := mem_filter.mp hj
    have hjk : j < k i := mem_range.mp hj'
    have h1 : 1 < k i := by
      have : (1:ℝ) < k i := by linarith [hlo i]
      exact_mod_cast this
    have hjn : j ≠ 0 := by
      intro he
      subst j
      simp [Nat.Coprime] at hc
      omega
    have hb : k i ≤ 2*⌊K n⌋₊+2 := by
      have h : (k i:ℝ) ≤ 2*↑⌊K n⌋₊+2 := by
        linarith [hhi i hi,Nat.lt_floor_add_one (K n)]
      exact_mod_cast h
    change ((k i:ℤ),(j:ℤ)) ∈ slopes n
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
      mem_Icc.mpr ⟨by omega,by omega⟩⟩, ?_, ?_, ?_, ?_⟩
    · simp only [regular]
      omega
    · rw [Int.gcd_natCast_natCast]
      exact hc
    · unfold lengthSq
      push_cast
      exact le_add_of_le_of_nonneg (pow_le_pow_left₀ h₀ (hlo i).le 2) (sq_nonneg _)
    · unfold lengthSq
      push_cast
      have hsq := pow_le_pow_left₀ (by positivity) (hhi i hi) 2
      have hle := pow_le_pow_left₀ (by positivity : 0 ≤ (j:ℝ))
        (Nat.cast_le.mpr hjk.le) 2
      have hp : 0 < K n := by linarith
      nlinarith [sq_pos_of_pos hp]
  have hinj : Set.InjOn emb a := by
    rintro ⟨i,j⟩ _ ⟨i',j'⟩ _ he
    simp [emb,k] at he
    obtain ⟨rfl,rfl⟩ := he
    rfl
  have hcount := card_le_card_of_injOn emb hmap hinj
  have hrow (i : ℕ) (hi : i ∈ range r) : K n ≤ U*((t i).card:ℝ) := by
    have hp : 0 < k i := by
      unfold k
      omega
    have hm : k i ≤ 2*n := by
      have : (k i:ℝ) ≤ 2*n := by linarith [hhi i hi,scale_le n hn]
      exact_mod_cast this
    have ht : (t i).card = (k i).totient := (Nat.totient_eq_card_coprime _).symm
    rw [ht]
    refine (hlo i).le.trans ?_
    have hv : (k i:ℝ) ≤ ((k i).divisors.card:ℝ) * (k i).totient := by
      exact_mod_cast totient_divisors (k i) hp
    exact hv.trans (mul_le_mul_of_nonneg_right (hd _ hp hm) (by positivity))
  have htotal : (r:ℝ)*K n ≤ U*((slopes n).card:ℝ) := by
    have hz := sum_le_sum hrow
    simp only [sum_const,card_range,nsmul_eq_mul,← mul_sum] at hz
    refine hz.trans (mul_le_mul_of_nonneg_left ?_ hu)
    rw [← Nat.cast_sum, ← card_sigma]
    exact_mod_cast hcount
  have hr : K n / 4 < (r:ℝ) := by
    unfold r
    push_cast
    exact Nat.lt_floor_add_one _
  nlinarith [mul_le_mul_of_nonneg_right hr.le h₀]

theorem sample_lower (n : ℕ) (hn : 0 < n) (hk : 8 ≤ K n) {U : ℝ}
    (hu : 0 ≤ U) (hd : Cap n U) : (n:ℝ)^2 ≤ 4*U*((sample n).card:ℝ) := by
  have hw : radius n ≤ width n := by
    unfold width
    linarith [Nat.lt_floor_add_one (radius n), show (0:ℝ) ≤ ⌊radius n⌋₊ by positivity]
  have hr := (pow_le_pow_left₀ (by unfold radius; positivity) hw 2).trans (many_lifts n)
  have h := mul_le_mul (slopes_lower n hn hk hu hd) hr (sq_nonneg _) (by positivity)
  rw [← mul_pow,scale_product n hn,mul_assoc (4*U), ← Nat.cast_mul] at h
  simpa only [sample,card_map,card_product] using h



def signedFactors (m : ℤ) : Finset ℤ :=
  (m.natAbs.divisors.image (fun x : ℕ => (x : ℤ))) ∪
  (m.natAbs.divisors.image (fun x : ℕ => -(x : ℤ)))

theorem mem_signed {k m : ℤ} (hd : k ∣ m) (hm : m ≠ 0) : k ∈ signedFactors m := by
  obtain ⟨a,rfl⟩ := hd
  have h : k.natAbs ∈ (k*a).natAbs.divisors := by
    rw [Nat.mem_divisors]
    exact ⟨by rw [Int.natAbs_mul]; exact dvd_mul_right _ _,by omega⟩
  by_cases hk : 0 ≤ k
  · exact mem_union_left _ (mem_image.mpr ⟨_,h,by omega⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨_,h,by omega⟩)

theorem signed_bound {n : ℕ} {U : ℝ} (hc : Cap n U) {m : ℤ} (hm : m ≠ 0)
    (hl : m.natAbs ≤ 2*n) : ((signedFactors m).card:ℝ) ≤ 2*U := by
  have he : (signedFactors m).card ≤ m.natAbs.divisors.card + m.natAbs.divisors.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have h : ((signedFactors m).card:ℝ) ≤
      (m.natAbs.divisors.card:ℝ) + (m.natAbs.divisors.card:ℝ) := by exact_mod_cast he
  linarith [hc m.natAbs (by omega) hl]

def coords (i : Slot) (p : Label) : Pair :=
  match i with
  | .x => (p.x,p.u)
  | .u => (p.u,p.x)
  | .y => (p.y,p.v)
  | .v => (p.v,p.y)

theorem coord_factors (i : Slot) (p : Label) :
    p.k ∣ (coords i p).1 + (coords i p).2 ∧ p.j ∣ (coords i p).1 - (coords i p).2 := by
  cases i
  · exact ⟨⟨2*p.h, by simp only [coords,Label.x,Label.u]; ring⟩,
      ⟨2*p.b, by simp only [coords,Label.x,Label.u]; ring⟩⟩
  · exact ⟨⟨2*p.h, by simp only [coords,Label.x,Label.u]; ring⟩,
      ⟨-2*p.b, by simp only [coords,Label.x,Label.u]; ring⟩⟩
  · exact ⟨⟨2*p.b, by simp only [coords,Label.y,Label.v]; ring⟩,
      ⟨-2*p.h, by simp only [coords,Label.y,Label.v]; ring⟩⟩
  · exact ⟨⟨2*p.b, by simp only [coords,Label.y,Label.v]; ring⟩,
      ⟨2*p.h, by simp only [coords,Label.y,Label.v]; ring⟩⟩

theorem same_label {p q : Label} (i : Slot) (hk : p.k ≠ 0) (hj : p.j ≠ 0)
    (he : coords i p = coords i q) (hs : (p.k,p.j) = (q.k,q.j)) : p = q := by
  obtain ⟨k,j,h,b⟩ := p
  obtain ⟨k',j',h',b'⟩ := q
  simp only [Prod.mk.injEq] at hs
  obtain ⟨rfl,rfl⟩ := hs
  have ha : k*h = k*h' ∧ j*b = j*b' ∨ k*b = k*b' ∧ j*h = j*h' := by
    cases i <;> simp only [coords,Label.x,Label.y,Label.u,Label.v,Prod.mk.injEq] at he
    · left; constructor <;> linarith
    · left; constructor <;> linarith
    · right; constructor <;> linarith
    · right; constructor <;> linarith
  rcases ha with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [mul_left_cancel₀ hk h₁,mul_left_cancel₀ hj h₂]
  · rw [mul_left_cancel₀ hk h₁,mul_left_cancel₀ hj h₂]

theorem sample_j {p : Label} (hp : p ∈ sample N) :
    p.j ≠ 0 ∧ p.j ∈ side (2*⌊K N⌋₊+2) := by
  classical
  obtain ⟨⟨z,l⟩,h,rfl⟩ := mem_map.mp hp
  have hz : z ∈ slopes N := (mem_product.mp h).1
  exact ⟨(mem_filter.mp hz).2.1.1,(mem_product.mp (mem_filter.mp hz).1).2⟩

def multiplicity (n : ℕ) (i : Slot) (x y : ℤ) : ℝ :=
  ((sample n).filter fun p => coords i p = (x,y)).card

theorem multiplicity_bound {n : ℕ} (hk : 8 ≤ K n) {U : ℝ} (hc : Cap n U)
    (i : Slot) (x y : ℤ) (hx : 0 < x) (hx' : x ≤ (n:ℤ))
    (hy : 0 < y) (hy' : y ≤ (n:ℤ)) :
    multiplicity n i x y ≤ (2*U) * (if x=y then 5*K n else 2*U) := by
  let A := (sample n).filter fun p => coords i p = (x,y)
  let J := if x=y then side (2*⌊K n⌋₊+2) else signedFactors (x-y)
  have hxy : x+y ≠ 0 := by omega
  let B : Finset Pair := (signedFactors (x+y)) ×ˢ J
  have hmap : Set.MapsTo (fun p : Label => (p.k,p.j)) A B := by
    intro p hp
    obtain ⟨hs,he⟩ := mem_filter.mp hp
    have hd := coord_factors i p
    rw [he] at hd
    change (p.k,p.j) ∈ ((signedFactors (x+y)) ×ˢ J : Finset Pair)
    refine mem_product.mpr ⟨mem_signed hd.1 hxy,?_⟩
    unfold J
    split
    · exact (sample_j hs).2
    · exact mem_signed hd.2 (by omega)
  have hi : Set.InjOn (fun p : Label => (p.k,p.j)) A := by
    intro p hp q hq hs
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    have hd := (coord_factors i p).1
    rw [h₂] at hd
    have hk' : p.k ≠ 0 := by
      intro he
      rw [he] at hd
      exact hxy (zero_dvd_iff.mp hd)
    exact same_label i hk' (sample_j h₁).1 (h₂.trans (mem_filter.mp hq).2.symm) hs
  have hb := card_le_card_of_injOn _ hmap hi
  unfold B at hb
  rw [card_product] at hb
  have hreal : multiplicity n i x y ≤ ((signedFactors (x+y)).card:ℝ)*J.card := by
    unfold multiplicity
    exact_mod_cast hb
  refine hreal.trans (mul_le_mul (signed_bound hc hxy (by omega)) ?_ (Nat.cast_nonneg J.card)
    ((Nat.cast_nonneg _).trans (signed_bound hc hxy (by omega))))
  unfold J
  split
  · rw [side_card]
    push_cast
    linarith [Nat.floor_le (by linarith : 0 ≤ K n)]
  · exact signed_bound hc (by omega) (by omega)



def root (i : Fin N) : ℤ := (i.val:ℤ)+1

theorem value_sum (a : Vec N) (x : ℤ) :
    |value a x| = ∑ j : Fin N, if x = root j then |a j| else 0 := by
  unfold value
  split
  · rename_i h
    let j : Fin N := ⟨x.toNat-1, by omega⟩
    rw [sum_eq_single j]
    · have he : x = root j := by unfold root j; simp; omega
      rw [ite_eq_left he]
    · intro l _ hne
      have : x ≠ root l := by
        intro he
        apply hne
        apply Fin.ext
        unfold root at he
        unfold j
        simp
        omega
      rw [ite_eq_right this]
    · simp
  · rename_i h
    rw [abs_zero]
    symm
    refine sum_eq_zero fun j _ => ite_eq_right ?_
    unfold root
    omega

theorem value_pair (a b : Vec N) (z : Pair) :
    |value a z.1| * |value b z.2| =
      ∑ j : Fin N, ∑ i : Fin N,
        if z = (root i,root j) then |a i| * |b j| else 0 := by
  rw [value_sum,value_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨x,y⟩ := z
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all

theorem grouped (n : ℕ) (i : Slot) (h a : Vec n) :
    (∑ p ∈ sample n, |value h (coords i p).1| * |value a (coords i p).2|) =
    ∑ l : Fin n, (∑ j : Fin n, multiplicity n i (root j) (root l) * |h j|) * |a l| := by
  simp_rw [value_pair]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_assoc]
  rfl

theorem absSum_le {h : Vec N} (hs : Small h) : absSum h ≤ (N : ℝ) := by
  unfold Small at hs
  rw [EuclideanSpace.norm_sq_eq] at hs
  simp only [Real.norm_eq_abs] at hs
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun j => |h j|) (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hcs
  unfold absSum
  nlinarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg N : (0:ℝ) ≤ N)]

theorem abs_point {n : ℕ} (hn : 0 < n) {h : Vec n} (hs : Small h) (i : Fin n) :
    K n * |h i| ≤ (n:ℝ) := by
  have hk : (K n)^2 ≤ (n:ℝ) := by
    have hh := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ n by exact_mod_cast hn)
      (show (1/1000:ℝ)*(2:ℕ) ≤ 1 by norm_num)
    rw [Real.rpow_mul_natCast (by positivity),Real.rpow_one] at hh
    exact hh
  unfold Small at hs
  rw [EuclideanSpace.norm_sq_eq] at hs
  simp only [Real.norm_eq_abs] at hs
  have hh : |h i|^2 ≤ (n:ℝ) := le_trans
    (single_le_sum (f:=fun i => |h i|^2) (fun _ _ => sq_nonneg _) (mem_univ i)) hs
  nlinarith [sq_nonneg (K n - |h i|)]

theorem one_fiber (n : ℕ) (hn : 0 < n) (hk : 8 ≤ K n) {U : ℝ} (hu : 1 ≤ U)
    (hc : Cap n U) (i : Slot) (h : Vec n) (hs : Small h) (l : Fin n) :
    (∑ j : Fin n, multiplicity n i (root j) (root l) * |h j|) ≤ 14 * U^2 * n := by
  have hu0 : 0 ≤ U := by linarith
  have hb (j : Fin n) : multiplicity n i (root j) (root l) * |h j| ≤
      4 * U^2 * |h j| + if j=l then 10*U*n else 0 := by
    have hm := multiplicity_bound hk hc i (root j) (root l)
      (by unfold root; omega) (by unfold root; omega)
      (by unfold root; omega) (by unfold root; omega)
    by_cases he : j = l
    · subst j
      rw [ite_eq_left rfl] at hm
      rw [ite_eq_left rfl]
      have hl := mul_le_mul_of_nonneg_left (abs_point hn hs l) (by positivity : 0 ≤ 10 * U)
      have hh := mul_le_mul_of_nonneg_right hm (abs_nonneg (h l))
      linarith [show 0 ≤ 4 * U^2 * |h l| by positivity]
    · have he' : root j ≠ root l := by unfold root; omega
      rw [ite_eq_right he'] at hm
      rw [ite_eq_right he,add_zero]
      convert mul_le_mul_of_nonneg_right hm (abs_nonneg (h j)) using 1
      ring
  have hh := sum_le_sum (s:=univ) (fun j _ => hb j)
  rw [sum_add_distrib,← mul_sum] at hh
  simp only [sum_ite_eq',mem_univ,ite_true] at hh
  have hl := mul_le_mul_of_nonneg_left (absSum_le hs) (by positivity : 0 ≤ 4*U^2)
  unfold absSum at hl
  have hr := mul_le_mul_of_nonneg_right (show U ≤ U^2 by nlinarith) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  linarith only [hh,hl,hr]



def otherCoords (i : Slot) (p : Label) : Pair :=
  match i with
  | .x | .u => (p.y,p.v)
  | .y | .v => (p.x,p.u)

theorem ordered_eq (S : Finset Label) (i : Slot) (h a f g : Vec N) :
    ordered S i h a f g =
      average S (fun p => (value h (coords i p).1 * value a (coords i p).2) *
        (value f (otherCoords i p).1 * value g (otherCoords i p).2)) := by
  cases i <;> simp only [ordered, four, coords, otherCoords]
  all_goals
    congr 1
    funext p
    ring

theorem value_le {f : Vec N} (hf : Bounded f 1) (x : ℤ) : |value f x| ≤ 1 := by
  unfold value
  split
  · apply hf
  · norm_num

theorem weighted_fibers {n : ℕ} (hn : 0 < n) (hk : 8 ≤ K n) {U : ℝ}
    (hu : 1 ≤ U) (hc : Cap n U) : Fibers (sample n) n (56 * U^3) := by
  have hu0 : 0 < U := by linarith
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs := sample_lower n hn hk hu0.le hc
  have hcard : 0 < ((sample n).card:ℝ) := by
    by_contra! h
    have h0 := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4*U) h
    linarith [sq_pos_of_pos hn0]
  intro i h a f g hh hf hg
  rw [ordered_eq,average,abs_div,abs_of_pos hcard]
  apply (div_le_iff₀ hcard).mpr
  have hprod (p : Label) :
      |(value h (coords i p).1 * value a (coords i p).2) *
          (value f (otherCoords i p).1 * value g (otherCoords i p).2)| ≤
        |value h (coords i p).1| * |value a (coords i p).2| := by
    rw [abs_mul,abs_mul,abs_mul]
    exact mul_le_of_le_one_right (by positivity)
      ((mul_le_of_le_one_left (abs_nonneg _) (value_le hf _)).trans (value_le hg _))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun p _ => hprod p)).trans ?_)
  rw [grouped]
  refine (sum_le_sum (fun l _ => mul_le_mul_of_nonneg_right (one_fiber n hn hk hu hc i h hh l)
    (abs_nonneg (a l)))).trans ?_
  rw [← mul_sum]
  change 14 * U^2 * n * absSum a ≤ _
  have ha : 0 ≤ absSum a := sum_nonneg fun _ _ => abs_nonneg _
  calc
    _ = 14*U^2*(absSum a/(n:ℝ))*(n:ℝ)^2 := by field_simp
    _ ≤ 14*U^2*(absSum a/(n:ℝ))*(4*U*((sample n).card:ℝ)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

theorem fibers_proved : FiberGoal := by
  intro η hη
  have ht : Tendsto K atTop atTop :=
    (tendsto_rpow_atTop (show (0:ℝ)<1/1000 by norm_num)).comp tendsto_natCast_atTop_atTop
  have he : η/4 * (3:ℕ) < η := by push_cast; linarith
  filter_upwards [ht.eventually (eventually_ge_atTop 8),
    cap_eventually (show 0 < η/4 by positivity), absorb 56 he, eventually_ge_atTop 1]
    with n hk hc h hn
  have hu := Real.one_le_rpow (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
    (show 0 ≤ η/4 by positivity)
  rw [Real.rpow_mul_natCast (by positivity)] at h
  intro i f a b c hf hb hc'
  have ha : 0 ≤ absSum a := sum_nonneg fun _ _ => abs_nonneg _
  exact (weighted_fibers hn hk hu hc i f a b c hf hb hc').trans
    (mul_le_mul_of_nonneg_right h (by positivity))


/- The exact lattice identity behind the first moment. -/
def modulus (z : Pair) : ℕ := (z.1^2 + z.2^2).toNat

theorem modulus_int (z : Pair) : (modulus z:ℤ) = z.1^2 + z.2^2 :=
  Int.toNat_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem modulus_real (z : Pair) : (modulus z:ℝ) = lengthSq z := by
  unfold lengthSq
  exact_mod_cast modulus_int z

theorem slope_bounds {z : Pair} (hz : z ∈ slopes N) :
    0 < modulus z ∧ K N ^ 2 ≤ (modulus z:ℝ) ∧ (modulus z:ℝ) < 4*K N^2 := by
  classical
  obtain ⟨_,⟨hj,_,_⟩,_,hlo,hhi⟩ := mem_filter.mp hz
  refine ⟨?_, ?_⟩
  · have h : 0 < (modulus z : ℤ) := by
      rw [modulus_int]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hj)
    exact_mod_cast h
  · rw [modulus_real]
    exact ⟨hlo,by nlinarith⟩

theorem image_norm (z l : Pair) :
    ((label z l).x:ℝ)^2 + ((label z l).y:ℝ)^2 = lengthSq z * lengthSq l := by
  simp only [label, Label.x, Label.y, lengthSq]
  push_cast
  ring

theorem side_mem {r : ℝ} {a : ℤ} (h : (a:ℝ)^2 ≤ (2*r)^2) (hr : 0 ≤ r) :
    a ∈ side (2*⌊r⌋₊+2) := by
  have hp := Nat.lt_floor_add_one r
  have ha : |(a:ℝ)| ≤ 2*r := le_of_sq_le_sq (by rwa [sq_abs]) (by positivity)
  have hb : |(a:ℝ)| ≤ ((2*⌊r⌋₊+2:ℕ):ℝ) := by push_cast; linarith
  have hc : |a| ≤ ((2*⌊r⌋₊+2:ℕ):ℤ) := by exact_mod_cast hb
  exact mem_Icc.mpr (abs_le.mp hc)

theorem supported_lift {z l : Pair} (hn : 0 < N) (hz : z ∈ slopes N)
    {i j : Fin N} (hx : (label z l).x = root i) (hy : (label z l).y = root j) :
    l ∈ lifts N := by
  have hb (a : Fin N) : (root a:ℝ)^2 ≤ (N:ℝ)^2 := by
    have hh : (root a:ℝ) ≤ N := by exact_mod_cast (show root a ≤ (N:ℤ) by unfold root; omega)
    exact pow_le_pow_left₀ (by unfold root; push_cast; positivity) hh 2
  have ht := image_norm z l
  rw [hx,hy] at ht
  have hlo := (slope_bounds hz).2.1
  rw [modulus_real] at hlo
  have hp : 0 < K N := by unfold K; positivity
  have hl : 0 ≤ lengthSq l := by unfold lengthSq; positivity
  have hs : lengthSq l ≤ (2*radius N)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < K N^2 by positivity)
    have hmul : K N^2 * (2*radius N)^2 = 4*(N:ℝ)^2 := by
      rw [show K N^2 * (2*radius N)^2 = 4*(K N*radius N)^2 by ring, scale_product N hn]
    rw [hmul]
    nlinarith only [hb i,hb j,ht,mul_le_mul_of_nonneg_right hlo hl,sq_nonneg (N:ℝ)]
  refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,hs⟩
  · exact side_mem ((le_add_of_nonneg_right (sq_nonneg _)).trans hs) (by unfold radius; positivity)
  · exact side_mem ((le_add_of_nonneg_left (sq_nonneg _)).trans hs) (by unfold radius; positivity)

theorem slope_units {z : Pair} (hz : z ∈ slopes N) :
    IsCoprime (modulus z:ℤ) z.1 ∧ IsCoprime (modulus z:ℤ) z.2 := by
  classical
  have hc := Int.isCoprime_iff_gcd_eq_one.mpr (mem_filter.mp hz).2.2.1
  rw [modulus_int]
  constructor
  · rw [add_comm, sq z.1]
    exact (hc.pow_right.add_mul_left_right z.1).symm
  · rw [sq z.2]
    exact (hc.symm.pow_right.add_mul_left_right z.2).symm

def relation (z : Pair) (x y : ℤ) : Prop := (modulus z:ℤ) ∣ z.1*x - z.2*y

instance (z : Pair) (x y : ℤ) : Decidable (relation z x y) := by
  unfold relation
  infer_instance

theorem lift_equations (z l : Pair) :
    z.1 * (label z l).x - z.2 * (label z l).y = (modulus z:ℤ)*l.1 ∧
    z.2 * (label z l).x + z.1 * (label z l).y = (modulus z:ℤ)*l.2 := by
  simp only [label,Label.x,Label.y,modulus_int]
  constructor <;> ring

theorem exact_lift {z : Pair} (hn : 0 < N) (hz : z ∈ slopes N) (i j : Fin N) :
    relation z (root i) (root j) ↔
    ∃! l : Pair, l ∈ lifts N ∧ (label z l).x = root i ∧ (label z l).y = root j := by
  have hp : (modulus z:ℤ) ≠ 0 := by exact_mod_cast (slope_bounds hz).1.ne'
  constructor
  · intro hc
    have hd : (modulus z:ℤ) ∣ z.2*root i + z.1*root j := by
      apply (slope_units hz).2.dvd_of_dvd_mul_left
      rw [show z.2*(z.2*root i + z.1*root j) =
          (modulus z:ℤ)*root i - z.1*(z.1*root i-z.2*root j) by rw [modulus_int]; ring]
      exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hc _)
    obtain ⟨h,hh⟩ := hc
    obtain ⟨b,hb⟩ := hd
    have hx : (label z (h,b)).x = root i := by
      apply mul_left_cancel₀ hp
      change (modulus z:ℤ)*(z.1*h+z.2*b) = _
      rw [mul_add,mul_left_comm _ z.1,mul_left_comm _ z.2,← hh,← hb,modulus_int]
      ring
    have hy : (label z (h,b)).y = root j := by
      apply mul_left_cancel₀ hp
      change (modulus z:ℤ)*(z.1*b-z.2*h) = _
      rw [mul_sub,mul_left_comm _ z.1,mul_left_comm _ z.2,← hh,← hb,modulus_int]
      ring
    refine ⟨(h,b),⟨supported_lift hn hz hx hy,hx,hy⟩,?_⟩
    rintro l ⟨_,hx',hy'⟩
    obtain ⟨ha,hc⟩ := lift_equations z l
    rw [hx',hy',hh] at ha
    rw [hx',hy',hb] at hc
    exact Prod.ext (mul_left_cancel₀ hp ha.symm) (mul_left_cancel₀ hp hc.symm)
  · rintro ⟨l,⟨_,hx,hy⟩,_⟩
    exact ⟨l.1, by rw [← hx,← hy]; exact (lift_equations z l).1⟩


theorem value_signed (a : Vec N) (x : ℤ) :
    value a x = ∑ j : Fin N, if x = root j then a j else 0 := by
  unfold value
  split
  · rename_i h
    let j : Fin N := ⟨x.toNat-1, by omega⟩
    rw [sum_eq_single j]
    · have he : x = root j := by unfold root j; simp; omega
      rw [ite_eq_left he]
    · intro l _ hne
      refine ite_eq_right ?_
      intro he
      apply hne
      apply Fin.ext
      unfold root at he
      unfold j
      simp
      omega
    · simp
  · symm
    refine sum_eq_zero fun j _ => ite_eq_right ?_
    unfold root
    omega

def row (z : Pair) (a b : Vec N) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, if relation z (root i) (root j) then a i * b j else 0

theorem row_eq {z : Pair} (hn : 0 < N) (hz : z ∈ slopes N) (a b : Vec N) :
    (∑ l ∈ lifts N, value a (label z l).x * value b (label z l).y) = row z a b := by
  have ex (l : Pair) : value a (label z l).x * value b (label z l).y =
      ∑ i : Fin N, ∑ j : Fin N,
        if (label z l).x = root i ∧ (label z l).y = root j then a i * b j else 0 := by
    rw [value_signed,value_signed,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp_all
  simp_rw [ex]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases hc : relation z (root i) (root j)
  · obtain ⟨l,⟨hl,hxy⟩,hu⟩ := (exact_lift hn hz i j).mp hc
    rw [ite_eq_left hc, sum_eq_single_of_mem l hl, ite_eq_left hxy]
    exact fun l' hl' hne => ite_eq_right fun h => hne (hu l' ⟨hl',h⟩)
  · rw [ite_eq_right hc]
    apply sum_eq_zero
    intro l _
    refine ite_eq_right ?_
    rintro ⟨hx,hy⟩
    exact hc ⟨l.1, by rw [← hx,← hy]; exact (lift_equations z l).1⟩

theorem lattice_formula (hn : 0 < N) (a b : Vec N) :
    two (sample N) a b = (∑ z ∈ slopes N, row z a b) / (sample N).card := by
  unfold two average
  congr 1
  rw [sample,sum_map,sum_product]
  exact sum_congr rfl fun _ hz => row_eq hn hz a b


/- Counting primitive representations using the gcd of a determinant. -/
def det (a z : Pair) := a.1*z.2 - a.2*z.1
def dot (a z : Pair) := a.1*z.1 + a.2*z.2
def tag (m : ℕ) (w z : Pair) := Int.gcd m (det z w)

theorem circle_identity {m : ℕ} {a b : Pair} (ha : modulus a = m) (hb : modulus b = m) :
    det a b ^ 2 + dot a b ^ 2 = (m:ℤ)^2 := by
  calc
    _ = (a.1^2 + a.2^2)*(b.1^2 + b.2^2) := by unfold det dot; ring
    _ = _ := by rw [← modulus_int,← modulus_int,ha,hb,sq]

theorem cross_divides {m : ℕ} {w a b : Pair} (hw : modulus w = m) (hb : modulus b = m)
    (ht : tag m w a = tag m w b) :
    (m:ℤ) ∣ det a w * (b.1*w.2 + b.2*w.1) := by
  have hw' : w.1^2 + w.2^2 = (m:ℤ) := by rw [← modulus_int,hw]
  have hb' : b.1^2 + b.2^2 = (m:ℤ) := by rw [← modulus_int,hb]
  have hh : (m:ℤ) ∣ det b w * (b.1*w.2 + b.2*w.1) := by
    refine ⟨w.2^2-b.2^2,?_⟩
    unfold det
    linear_combination w.2^2 * hb' - b.2^2 * hw'
  have hg : (m:ℤ) ∣ (tag m w a:ℤ) * (b.1*w.2 + b.2*w.1) := by
    rw [ht,tag,Int.gcd_eq_gcd_ab,add_mul,mul_right_comm (det b w)]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_of_dvd_left hh _)
  exact dvd_trans hg (mul_dvd_mul (Int.gcd_dvd_right ..) (dvd_refl _))

theorem same_tag {m : ℕ} {w a b : Pair} (hw : w ∈ slopes N) (hm : modulus w = m)
    (ha : modulus a = m) (hb : modulus b = m) (ht : tag m w a = tag m w b) :
    (m:ℤ) ∣ 2*det a b := by
  have hc := slope_units hw
  rw [hm] at hc
  apply (hc.1.mul_right hc.2).dvd_of_dvd_mul_left
  convert dvd_sub (cross_divides hm hb ht) (cross_divides hm ha ht.symm) using 1
  unfold det
  ring

def tagCode (m : ℕ) (w a : Pair) : ℤ × Bool :=
  (2*det a w / (m:ℤ),decide (0 ≤ dot a w))

theorem tag_card {m : ℕ} (hm : 0 < m) (s : Finset Pair)
    (hs : ∀ z ∈ s, modulus z = m)
    (hd : ∀ z ∈ s, ∀ w ∈ s, (m:ℤ) ∣ 2*det z w) : s.card ≤ 10 := by
  by_cases hne : s.Nonempty
  · obtain ⟨w,hw⟩ := hne
    have hp : 0 < (m:ℤ) := by exact_mod_cast hm
    have eqn (z : Pair) (hz : z ∈ s) : (tagCode m w z).1 * (m:ℤ) = 2*det z w :=
      Int.ediv_mul_cancel (hd _ hz _ hw)
    have hle : s.card ≤ ((side 2) ×ˢ (univ : Finset Bool)).card := by
      apply card_le_card_of_injOn (tagCode m w)
      · intro z hz
        apply mem_product.mpr
        refine ⟨mem_Icc.mpr ⟨?_,?_⟩,mem_univ _⟩
        · apply le_of_mul_le_mul_right _ hp
          rw [eqn z hz]
          have h := circle_identity (hs _ hz) (hs _ hw)
          norm_num
          nlinarith [sq_nonneg (dot z w)]
        · apply le_of_mul_le_mul_right _ hp
          rw [eqn z hz]
          have h := circle_identity (hs _ hz) (hs _ hw)
          norm_num
          nlinarith [sq_nonneg (dot z w)]
      · intro a ha b hb he
        have hd' : det a w = det b w := by
          have he' := eqn a ha
          rw [he,eqn b hb] at he'
          omega
        have hu := circle_identity (hs _ ha) (hs _ hw)
        rw [hd'] at hu
        have hv := circle_identity (hs _ hb) (hs _ hw)
        have hq : dot a w ^ 2 = dot b w ^ 2 := by linarith
        have ht : dot a w = dot b w := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hq with e | e
          · exact e
          · have hsign := congrArg Prod.snd he
            simp only [tagCode, decide_eq_decide] at hsign
            omega
        have hp' : w.1^2+w.2^2 ≠ 0 := by rw [← modulus_int,hs w hw]; exact hp.ne'
        unfold det at hd'
        unfold dot at ht
        apply Prod.ext
        · apply mul_left_cancel₀ hp'
          linear_combination w.2 * hd' + w.1 * ht
        · apply mul_left_cancel₀ hp'
          linear_combination -w.1 * hd' + w.2 * ht
    simpa [side_card] using hle
  · simp [not_nonempty_iff_eq_empty.mp hne]

theorem norm_card {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ((slopes n).filter fun z => modulus z = m).card ≤ 10 * m.divisors.card := by
  let s := (slopes n).filter fun z => modulus z = m
  by_cases hne : s.Nonempty
  · obtain ⟨w,hw⟩ := hne
    obtain ⟨hw',hmw⟩ := mem_filter.mp hw
    have hmap : Set.MapsTo (tag m w) (s: Set Pair) (m.divisors : Set ℕ) := by
      intro z _
      exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left ..),hm.ne'⟩
    change s.card ≤ _
    rw [card_eq_sum_card_fiberwise hmap]
    calc
      _ ≤ ∑ _ ∈ m.divisors, 10 := by
        refine sum_le_sum fun d _ => tag_card hm _ ?_ ?_
        · exact fun z hz => (mem_filter.mp (mem_filter.mp hz).1).2
        · intro a ha b hb
          obtain ⟨has,hta⟩ := mem_filter.mp ha
          obtain ⟨hbs,htb⟩ := mem_filter.mp hb
          exact same_tag hw' hmw (mem_filter.mp has).2 (mem_filter.mp hbs).2 (hta.trans htb.symm)
      _ = _ := by simp [mul_comm]
  · change s.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp hne]


/- Fourier analysis on the actual sets of complex roots. -/
def grid (m : ℕ) : Finset ℂ := Polynomial.nthRootsFinset m 1

theorem grid_mem {m : ℕ} (hm : 0 < m) {z : ℂ} : z ∈ grid m ↔ z^m = 1 :=
  Polynomial.mem_nthRootsFinset hm 1

theorem grid_card {m : ℕ} (hm : 0 < m) : (grid m).card = m :=
  (Complex.isPrimitiveRoot_exp m hm.ne').card_nthRootsFinset

theorem grid_unit {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : z ∈ grid m) : ‖z‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hm.ne').mp
  rw [← norm_pow,(grid_mem hm).mp hz,norm_one,one_pow]

theorem grid_ne {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : z ∈ grid m) : z ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [grid_unit hm hz]; exact one_ne_zero)

theorem sum_permute {α β : Type} [DecidableEq α] [AddCommMonoid β] (s : Finset α)
    (f : α → β) (e : α → α) (h : ∀ z ∈ s, e z ∈ s) (hi : Set.InjOn e ↑s) :
    ∑ z ∈ s, f (e z) = ∑ z ∈ s, f z := by
  have he : s.image e = s := eq_of_subset_of_card_le
      (image_subset_iff.mpr h) (card_image_iff.mpr hi).ge
  rw [← sum_image hi,he]

theorem grid_perm {m : ℕ} (hm : 0 < m) {k : ℤ} (hk : IsCoprime (m:ℤ) k)
    (f : ℂ → ℝ) : ∑ z ∈ grid m, f (z ^ k) = ∑ z ∈ grid m, f z := by
  obtain ⟨u,v,h⟩ := hk
  have inv (z : ℂ) (hz : z ∈ grid m) : (z ^ k)^v = z := by
    calc
      _ = (z ^ (m:ℤ))^u * (z ^ k)^v := by rw [zpow_natCast,(grid_mem hm).mp hz,one_zpow,one_mul]
      _ = z ^ (u*(m:ℤ)+v*k) := by rw [zpow_add₀ (grid_ne hm hz),mul_comm u,mul_comm v,zpow_mul,zpow_mul]
      _ = _ := by rw [h,zpow_one]
  refine sum_permute _ _ _ ?_ ?_
  · intro z hz
    apply (grid_mem hm).mpr
    rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,(grid_mem hm).mp hz,one_zpow]
  · intro a ha b hb he
    exact (inv a ha).symm.trans ((congrArg (fun z : ℂ => z^v) he).trans (inv b hb))

theorem grid_ortho {m : ℕ} (hm : 0 < m) (r : ℤ) :
    ∑ z ∈ grid m, z^r = if (m:ℤ) ∣ r then (m:ℂ) else 0 := by
  split
  · rename_i h
    obtain ⟨t,rfl⟩ := h
    calc
      _ = ∑ _z ∈ grid m, (1:ℂ) := by
        refine sum_congr rfl fun z hz => ?_
        rw [zpow_mul,zpow_natCast,(grid_mem hm).mp hz,one_zpow]
      _ = _ := by simp [grid_card hm]
  · rename_i h
    let ξ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
    have hs : IsPrimitiveRoot ξ m := Complex.isPrimitiveRoot_exp _ hm.ne'
    have hx := grid_ne hm ((grid_mem hm).mpr hs.pow_eq_one)
    have he : ξ ^ r * (∑ z ∈ grid m, z ^ r) = ∑ z ∈ grid m, z ^ r := by
      rw [mul_sum]
      simp_rw [← mul_zpow]
      apply sum_permute (grid m) (fun z : ℂ => z^r) (fun z : ℂ => ξ*z)
      · intro z hz
        exact (grid_mem hm).mpr (by rw [mul_pow,hs.pow_eq_one,(grid_mem hm).mp hz,one_mul])
      · exact fun _ _ _ _ hh => mul_left_cancel₀ hx hh
    by_contra hne
    exact h ((hs.zpow_eq_one_iff_dvd r).mp (mul_right_cancel₀ hne (he.trans (one_mul _).symm)))

def ft (f : Vec N) (z : ℂ) := ∑ i : Fin N, (f i:ℂ)*z^(i.val+1)

theorem row_ft {z : Pair} (hz : z ∈ slopes N) (f g : Vec N) :
    (modulus z:ℂ) * (row z f g : ℂ) =
      ∑ w ∈ grid (modulus z), ft f (w^z.1) * ft g (w^(-z.2)) := by
  have hm := (slope_bounds hz).1
  unfold row ft
  push_cast
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm (s := grid (modulus z))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := grid (modulus z))]
  refine sum_congr rfl fun j _ => ?_
  trans ((f i : ℂ)*(g j:ℂ)) * (∑ w ∈ grid (modulus z), w^(z.1*root i-z.2*root j))
  · rw [grid_ortho hm]
    by_cases hc : (modulus z:ℤ) ∣ z.1*root i-z.2*root j
    · have hc' : relation z (root i) (root j) := hc
      simp [hc,hc',mul_comm]
    · have hc' : ¬ relation z (root i) (root j) := hc
      simp [hc,hc']
  rw [mul_sum]
  refine sum_congr rfl fun w hw => ?_
  have ee (k : ℤ) (a : Fin N) : w^(k*root a) = (w^k)^(a.val+1) := by
    rw [zpow_mul,show root a = ((a.val+1:ℕ):ℤ) by simp [root],zpow_natCast]
  rw [sub_eq_add_neg,← neg_mul,zpow_add₀ (grid_ne hm hw),ee,ee]
  ring


theorem ft_residual {M : ℝ} {f : Vec N} (hf : Residual f M) {z : ℂ}
    (hz : ‖z‖ = 1) : M * ‖ft f z‖ ≤ (N:ℝ) := by
  obtain ⟨θ,hθ⟩ := (Complex.norm_eq_one_iff z).mp hz
  let c := -(ft f z).arg
  have he : ft f z * Complex.exp ((c:ℂ) * Complex.I) = (‖ft f z‖:ℂ) := by
    calc
      _ = (‖ft f z‖:ℂ) * Complex.exp (((ft f z).arg:ℂ)*Complex.I) *
          Complex.exp ((c:ℂ) * Complex.I) := by rw [Complex.norm_mul_exp_arg_mul_I]
      _ = _ := by
        rw [mul_assoc,← Complex.exp_add]
        simp [c]
  have hw : ‖ft f z‖ = ⟪f,wave N 0 θ c⟫ := by
    rw [← Complex.ofReal_re ‖ft f z‖,← he, ft, sum_mul, Complex.re_sum, PiLp.inner_apply]
    apply sum_congr rfl
    intro i _
    rw [mul_assoc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have hphase : z^(i.val+1) * Complex.exp ((c:ℂ) * Complex.I) =
        Complex.exp (((θ*((i.val:ℝ)+1) + c:ℝ):ℂ)*Complex.I) := by
      rw [← hθ,← Complex.exp_nat_mul,← Complex.exp_add]
      push_cast
      congr 1
      ring
    rw [hphase,Complex.exp_ofReal_mul_I_re,Real.inner_apply]
    simp [wave,mul_comm]
  rw [hw]
  exact hf.2 0 θ c

open scoped ComplexConjugate

def col (n : ℕ) (z : ℂ) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i => z^(i.val+1)

def cv (f : Vec N) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun i => (f i:ℂ)

theorem small_cv {f : Vec N} (hf : Small f) : ‖cv f‖^2 ≤ (N:ℝ) := by
  unfold Small at hf
  rw [EuclideanSpace.norm_sq_eq] at hf ⊢
  simpa [cv] using hf

theorem ft_inner (f : Vec N) (z : ℂ) : inner ℂ (cv f) (col N z) = ft f z := by
  simp [PiLp.inner_apply,RCLike.inner_apply,cv,col,ft,mul_comm]

theorem partial_period {z : ℂ} {m : ℕ} (hm : 0 < m) (hz : z^m = 1) (hne : z ≠ 1)
    (n : ℕ) : ‖∑ i : Fin n, z^(i.val+1)‖ ≤ (m:ℝ) := by
  have hu := grid_unit hm ((grid_mem hm).mpr hz)
  have he : (∑ i ∈ range n, z^i) = ∑ i ∈ range (n % m), z^i := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    rw [geom_sum_mul,geom_sum_mul]
    conv_lhs => rw [← Nat.mod_add_div n m, pow_add,pow_mul,hz,one_pow,mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => z^(i+1))]
  simp_rw [pow_succ]
  rw [← sum_mul, norm_mul,hu,mul_one,he]
  apply (norm_sum_le _ _).trans
  simp only [norm_pow,hu,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
  exact_mod_cast (Nat.mod_lt n hm).le

theorem col_dot {Q m r : ℕ} {z w : ℂ} (hm : 0 < m) (hr : 0 < r)
    (hmq : m ≤ Q) (hrq : r ≤ Q) (hz : z ∈ grid m) (hw : w ∈ grid r) (n : ℕ) :
    ‖inner ℂ (col n z) (col n w)‖ ≤ (if z = w then (n:ℝ) else 0) + (Q:ℝ)^2 := by
  have hu := grid_unit hm hz
  by_cases he : z = w
  · subst w
    rw [ite_eq_left rfl]
    apply le_add_of_le_of_nonneg _ (sq_nonneg _)
    rw [PiLp.inner_apply]
    apply (norm_sum_le _ _).trans
    simp [col, hu]
  rw [ite_eq_right he,zero_add]
  have hp : (w*conj z)^(m*r) = 1 := by
    rw [mul_pow,← map_pow,pow_mul z,(grid_mem hm).mp hz,one_pow,map_one,
      mul_comm m r,pow_mul,(grid_mem hr).mp hw,one_pow,one_mul]
  have hd : w*conj z ≠ 1 := by
    have h : z*conj z = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]; norm_num
    exact fun hh => he (mul_right_cancel₀ (by simp [grid_ne hm hz] : conj z ≠ 0) (h.trans hh.symm))
  simp only [PiLp.inner_apply,RCLike.inner_apply,col,map_pow,← mul_pow]
  apply (partial_period (Nat.mul_pos hm hr) hp hd n).trans
  exact_mod_cast (show m*r ≤ Q^2 by rw [sq]; exact Nat.mul_le_mul hmq hrq)


/-- An elementary almost orthogonality bound, with an explicit cost per pair. -/
theorem synthesis_bound {s : Finset ℂ} {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ z ∈ s, ∀ w ∈ s,
      ‖inner ℂ (col N z) (col N w)‖ ≤ (if z = w then (N:ℝ) else 0) + D)
    (a : ℂ → ℂ) :
    ‖∑ z ∈ s, a z • col N z‖^2 ≤ ((N:ℝ) + D*s.card) * ∑ z ∈ s, ‖a z‖^2 := by
  let v := ∑ z ∈ s, a z • col N z
  have he : ‖inner ℂ v v‖ = ‖v‖^2 := by
    rw [inner_self_eq_norm_sq_to_K,norm_pow]
    simp
  change ‖v‖^2 ≤ _
  rw [← he]
  unfold v
  rw [sum_inner]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ z ∈ s, ((N:ℝ)*‖a z‖^2 + D * ‖a z‖ * ∑ w ∈ s, ‖a w‖) := by
      refine sum_le_sum fun z hz => ?_
      rw [inner_sum]
      apply (norm_sum_le _ _).trans
      trans ∑ w ∈ s, ((if z = w then (N:ℝ)*‖a z‖^2 else 0) + D*‖a z‖*‖a w‖)
      · refine sum_le_sum fun w hw => ?_
        rw [inner_smul_left,inner_smul_right,norm_mul,norm_mul,Complex.norm_conj]
        have hle := mul_le_mul_of_nonneg_left (h z hz w hw) (show 0 ≤ ‖a z‖*‖a w‖ by positivity)
        rw [← mul_assoc]
        refine hle.trans (le_of_eq ?_)
        by_cases hzw : z = w
        · subst w; rw [ite_eq_left rfl,ite_eq_left rfl]; ring
        · rw [ite_eq_right hzw,ite_eq_right hzw]; ring
      · rw [sum_add_distrib,← mul_sum]
        simp [hz]
    _ = N*(∑ z ∈ s, ‖a z‖^2) + D*(∑ z ∈ s, ‖a z‖)^2 := by
      rw [sum_add_distrib,← mul_sum,← sum_mul,← mul_sum]
      ring
    _ ≤ _ := by
      have hcs := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun z => ‖a z‖)
      simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
      rw [add_mul,mul_assoc D]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcs hd)

theorem bessel {s : Finset ℂ} {D : ℝ} (hd : 0 ≤ D) (hs : D*s.card ≤ (N:ℝ))
    (h : ∀ z ∈ s, ∀ w ∈ s,
      ‖inner ℂ (col N z) (col N w)‖ ≤ (if z = w then (N:ℝ) else 0) + D)
    {f : Vec N} (hf : Small f) : ∑ z ∈ s, ‖ft f z‖^2 ≤ 2*(N:ℝ)^2 := by
  let E := ∑ z ∈ s, ‖ft f z‖^2
  let a (z : ℂ) := conj (ft f z)
  let b := ∑ z ∈ s, a z • col N z
  have he : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  have hdot : inner ℂ (cv f) b = (E:ℂ) := by
    unfold b E
    rw [inner_sum,Complex.ofReal_sum]
    apply sum_congr rfl
    intro z _
    rw [inner_smul_right,ft_inner,mul_comm]
    exact (Complex.mul_conj _).trans (by rw [Complex.normSq_eq_norm_sq])
  have hb : ‖b‖^2 ≤ (N+D*s.card)*E := by
    simpa only [b,a,E,Complex.norm_conj] using synthesis_bound hd h a
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜:=ℂ) (cv f) b) 2
  rw [hdot,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he,mul_pow] at hsq
  have hle := hsq.trans (mul_le_mul (small_cv hf) hb (sq_nonneg _) (by positivity))
  change E ≤ _
  by_cases hp : 0 < E
  · apply le_of_mul_le_mul_right _ hp
    rw [← sq]
    refine hle.trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ he
    nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  · exact (le_of_not_gt hp).trans (by positivity)

def spectrum (Q : ℕ) : Finset ℂ := (Icc 1 Q).biUnion grid

theorem spectrum_card (Q : ℕ) : (spectrum Q).card ≤ Q^2 := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ Icc 1 Q, Q := by
      refine sum_le_sum fun m hm => ?_
      obtain ⟨hp,hq⟩ := mem_Icc.mp hm
      rw [grid_card hp]
      exact hq
    _ = _ := by simp [Nat.card_Icc,sq]

theorem finite_sieve {Q : ℕ} (hq : Q^4 ≤ N) {f : Vec N} (hf : Small f) :
    ∑ z ∈ spectrum Q, ‖ft f z‖^2 ≤ 2*(N:ℝ)^2 := by
  have h : (Q:ℝ)^2 * (spectrum Q).card ≤ N := by
    have hh : Q^2 * (spectrum Q).card ≤ N := by
      apply (Nat.mul_le_mul_left _ (spectrum_card Q)).trans
      rwa [← pow_add]
    exact_mod_cast hh
  refine bessel (sq_nonneg _) h ?_ hf
  intro z hz w hw
  obtain ⟨m,hm,hz⟩ := mem_biUnion.mp hz
  obtain ⟨r,hr,hw⟩ := mem_biUnion.mp hw
  obtain ⟨hm,hq⟩ := mem_Icc.mp hm
  obtain ⟨hr,hq'⟩ := mem_Icc.mp hr
  exact col_dot hm hr hq hq' hz hw N


def limitQ (n : ℕ) := ⌊4*K n^2⌋₊

theorem limitQ_eventually : ∀ᶠ n : ℕ in atTop, limitQ n ^ 4 ≤ n := by
  have he : ((1/1000:ℝ)*(2:ℕ))*(4:ℕ) < (1:ℝ) := by norm_num
  filter_upwards [absorb (4^4) he, eventually_ge_atTop 1] with n h hn
  have h0 : 0 ≤ (n:ℝ) := by positivity
  rw [Real.rpow_mul_natCast h0,Real.rpow_mul_natCast h0,Real.rpow_one, ← mul_pow] at h
  have hq : (limitQ n:ℝ) ≤ 4*K n^2 := Nat.floor_le (by positivity)
  exact_mod_cast (pow_le_pow_left₀ (by positivity) hq 4).trans h

theorem limitQ_le {n : ℕ} (hq : limitQ n ^ 4 ≤ n) : limitQ n ≤ n :=
  (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans hq

theorem modulus_le {z : Pair} (hz : z ∈ slopes N) : modulus z ≤ limitQ N :=
  Nat.le_floor (slope_bounds hz).2.2.le

theorem grid_subset {z : Pair} (hz : z ∈ slopes N) :
    grid (modulus z) ⊆ spectrum (limitQ N) :=
  fun _ hw => mem_biUnion.mpr ⟨_,mem_Icc.mpr ⟨(slope_bounds hz).1,modulus_le hz⟩,hw⟩

theorem spectrum_unit {Q : ℕ} {w : ℂ} (hw : w ∈ spectrum Q) :
    ‖w‖ = 1 ∧ 0 < orderOf w := by
  obtain ⟨m,hm,hw⟩ := mem_biUnion.mp hw
  have hp : 0 < m := (mem_Icc.mp hm).1
  exact ⟨grid_unit hp hw, Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one
    ((grid_mem hp).mp hw)) hp⟩

def countGrid (n : ℕ) (w : ℂ) :=
  ((slopes n).filter (fun z => w ∈ grid (modulus z))).card

theorem grid_count {n : ℕ} {U : ℝ} (hu : 0 ≤ U) (hc : Cap n U)
    (hq : limitQ n ≤ n) {w : ℂ} (hw : w ∈ spectrum (limitQ n)) :
    (orderOf w:ℝ) * countGrid n w ≤ 10*U*limitQ n := by
  let s := (slopes n).filter fun z => w ∈ grid (modulus z)
  let q := orderOf w
  have hp : 0 < q := (spectrum_unit hw).2
  have aux (z : Pair) (hz : z ∈ s) :
      0 < modulus z ∧ modulus z ≤ limitQ n ∧ q ∣ modulus z := by
    obtain ⟨hs,hr⟩ := mem_filter.mp hz
    have hm := (slope_bounds hs).1
    exact ⟨hm,modulus_le hs,orderOf_dvd_of_pow_eq_one ((grid_mem hm).mp hr)⟩
  let t := Icc 1 (limitQ n / q)
  let g (z : Pair) := modulus z / q
  have he (z : Pair) (hz : z ∈ s) : q*g z = modulus z := Nat.mul_div_cancel' (aux z hz).2.2
  have hmap : Set.MapsTo g (s : Set Pair) (t : Set ℕ) := by
    intro z hz
    obtain ⟨hm,hl,hd⟩ := aux z hz
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm hd) hp,Nat.div_le_div_right hl⟩
  have hcard : (s.card:ℝ) ≤ (t.card:ℝ) * (10*U) := by
    rw [card_eq_sum_card_fiberwise hmap,Nat.cast_sum]
    apply (sum_le_card_nsmul t _ (10*U) ?_).trans (by rw [nsmul_eq_mul])
    intro d hd
    have h1 : 0 < q*d := Nat.mul_pos hp (mem_Icc.mp hd).1
    have h2 : q*d ≤ limitQ n := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hp).mp (mem_Icc.mp hd).2
    have hsub : (s.filter fun z => g z = d) ⊆ (slopes n).filter fun z => modulus z = q*d := by
      intro z hz
      obtain ⟨hs,hg⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨(mem_filter.mp hs).1,by rw [← hg,he z hs]⟩
    have hbound := (card_le_card hsub).trans (norm_card h1 n)
    have hh := hc (q*d) h1 (by omega)
    exact le_trans (by exact_mod_cast hbound : (((s.filter fun z => g z = d).card):ℝ) ≤
      10 * ((q*d).divisors.card:ℝ)) (by linarith)
  have ht : q*t.card ≤ limitQ n := by
    simp only [t,Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.mul_div_le _ _
  calc
    _ ≤ (q:ℝ) * ((t.card:ℝ) * (10*U)) := mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = 10*U*((q:ℝ)*t.card) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by positivity)


def low (M : ℝ) (w : ℂ) := if (orderOf w:ℝ) ≤ M then (orderOf w:ℝ)⁻¹ else 0

theorem low_sum (Q : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∑ w ∈ spectrum Q, low M w ≤ M := by
  let t := (spectrum Q).filter fun w => (orderOf w:ℝ) ≤ M
  have hmap (w : ℂ) (hw : w ∈ t) : orderOf w ∈ Icc 1 ⌊M⌋₊ := by
    obtain ⟨hs,hm⟩ := mem_filter.mp hw
    exact mem_Icc.mpr ⟨(spectrum_unit hs).2,Nat.le_floor hm⟩
  unfold low
  rw [← sum_filter,← sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ _q ∈ Icc 1 ⌊M⌋₊, (1:ℝ) := by
      refine sum_le_sum fun q hq => ?_
      have hpos : 0 < q := (mem_Icc.mp hq).1
      let v := t.filter fun w => orderOf w = q
      have hsub : v ⊆ grid q := by
        intro w hw
        apply (grid_mem hpos).mpr
        rw [← (mem_filter.mp hw).2,pow_orderOf_eq_one]
      have hcard : v.card ≤ q := (card_le_card hsub).trans (grid_card hpos).le
      trans ∑ _w ∈ v, (q:ℝ)⁻¹
      · apply le_of_eq
        exact sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2]
      · rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv, div_le_iff₀ (by positivity),one_mul]
        exact_mod_cast hcard
    _ ≤ _ := by simpa [Nat.card_Icc] using Nat.floor_le hM

theorem weight_at {n : ℕ} {U M : ℝ} (hu : 0 ≤ U) (hc : Cap n U)
    (hq : limitQ n ≤ n) (hM : 0 < M) (f : Vec n) {w : ℂ} (hw : w ∈ spectrum (limitQ n))
    (hb : M*‖ft f w‖ ≤ (n:ℝ)) :
    M * ((countGrid n w:ℝ) * ‖ft f w‖^2) ≤
      (10*U*limitQ n) * (‖ft f w‖^2 + ((n:ℝ)^2/M)*low M w) := by
  have hd := grid_count hu hc hq hw
  have hp : 0 < (orderOf w:ℝ) := by exact_mod_cast (spectrum_unit hw).2
  have hl : 0 ≤ low M w := by unfold low; split <;> positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd (by positivity))
  by_cases h : (orderOf w:ℝ) ≤ M
  · have hsq := pow_le_pow_left₀ (by positivity) hb 2
    have hb' : M * ‖ft f w‖^2 ≤ (n:ℝ)^2 / M := by
      rw [le_div_iff₀ hM]
      convert hsq using 1
      ring
    rw [low,ite_eq_left h,mul_add]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    calc
      _ = (countGrid n w:ℝ) * (M * ‖ft f w‖^2) := by ring
      _ ≤ (countGrid n w:ℝ) * ((n:ℝ)^2 / M) :=
        mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = _ := by field_simp
  · rw [low,ite_eq_right h,mul_zero,add_zero,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_of_not_ge h) (by positivity)) (by positivity)

def energy (m : ℕ) (f : Vec N) := ∑ w ∈ grid m, ‖ft f w‖^2

theorem sum_energy (f : Vec N) :
    ∑ z ∈ slopes N, energy (modulus z) f =
    ∑ w ∈ spectrum (limitQ N), (countGrid N w:ℝ)*‖ft f w‖^2 := by
  unfold countGrid
  have he (w : ℂ) :
      (((slopes N).filter (fun z => w ∈ grid (modulus z))).card:ℝ)*‖ft f w‖^2 =
      ∑ z ∈ slopes N, if w ∈ grid (modulus z) then ‖ft f w‖^2 else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  simp_rw [he]
  rw [sum_comm (s := spectrum (limitQ N))]
  refine sum_congr rfl fun z hz => ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (grid_subset hz)]
  rfl

theorem energy_bound {n : ℕ} {U M : ℝ} (hu : 0 ≤ U) (hc : Cap n U)
    (hq : limitQ n ^ 4 ≤ n) (hM : 0 < M) {f : Vec n} (hf : Small f)
    (hb : ∀ w : ℂ, ‖w‖ = 1 → M*‖ft f w‖ ≤ (n:ℝ)) :
    M * (∑ z ∈ slopes n, energy (modulus z) f) ≤ 120*U*K n^2*(n:ℝ)^2 := by
  rw [sum_energy,mul_sum]
  have hsum := sum_le_sum (s := spectrum (limitQ n)) fun w hw =>
    weight_at hu hc (limitQ_le hq) hM f hw (hb w (spectrum_unit hw).1)
  apply hsum.trans
  rw [← mul_sum,sum_add_distrib,← mul_sum]
  have hle := add_le_add (finite_sieve hq hf) (mul_le_mul_of_nonneg_left
      (low_sum (limitQ n) hM.le) (by positivity : 0 ≤ (n:ℝ)^2/M))
  rw [div_mul_cancel₀ _ hM.ne'] at hle
  have hl : (limitQ n:ℝ) ≤ 4*K n^2 := Nat.floor_le (by positivity)
  apply (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 10*U*limitQ n)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl
    (show 0 ≤ 10*U by positivity)) (by positivity)).trans
  exact le_of_eq (by ring)


theorem ft_small {f : Vec N} (hf : Small f) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖ft f w‖ ≤ (N:ℝ) := by
  unfold ft
  apply (norm_sum_le _ _).trans
  simpa [norm_mul,hw,absSum] using absSum_le hf

theorem row_young {z : Pair} (hz : z ∈ slopes N) (a b : Vec N)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    2*s*t*(K N)^2*|row z a b| ≤ s^2*energy (modulus z) a + t^2*energy (modulus z) b := by
  have hm := (slope_bounds hz).1
  have hl := (slope_bounds hz).2.1
  have he := congrArg norm (row_ft hz a b)
  rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs] at he
  have hsum := he.le.trans (norm_sum_le _ _)
  rw [mul_assoc (2*s*t)]
  apply (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans hsum) (by positivity : 0 ≤ 2*s*t)).trans
  obtain ⟨hk,hj⟩ := slope_units hz
  unfold energy
  rw [← grid_perm hm hk (fun w => ‖ft a w‖^2),
      ← grid_perm hm hj.neg_right (fun w => ‖ft b w‖^2), mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  rw [norm_mul]
  nlinarith only [sq_nonneg (s*‖ft a (w^z.1)‖ - t*‖ft b (w^(-z.2))‖)]

def EBound (n : ℕ) (U s : ℝ) (f : Vec n) : Prop :=
  s^2 * (∑ z ∈ slopes n, energy (modulus z) f) ≤ 120*U*K n^2*(n:ℝ)^2

theorem first_young {n : ℕ} (hn : 0 < n) {U : ℝ} (hu : 0 ≤ U) (hc : Cap n U)
    (hk : 8 ≤ K n) {a b : Vec n} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : EBound n U s a) (hb : EBound n U t b) :
    s*t*|two (sample n) a b| ≤ 480*U^2 := by
  have hlow := sample_lower n hn hk hu hc
  have hp : 0 < ((sample n).card:ℝ) := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4*U) h
    exact (by positivity : 0 < (n:ℝ)^2).not_ge (hlow.trans this)
  have hpair : 2*s*t*K n^2*|∑ z ∈ slopes n, row z a b| ≤
      120*U*K n^2*(n:ℝ)^2 + 120*U*K n^2*(n:ℝ)^2 := by
    apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : 0 ≤ 2*s*t*K n^2)).trans
    rw [mul_sum]
    apply (sum_le_sum (s := slopes n) fun z hz => row_young hz a b hs ht).trans
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    exact add_le_add ha hb
  rw [lattice_formula hn,abs_div,abs_of_pos hp,← mul_div_assoc,div_le_iff₀ hp]
  have hkp : 0 < K n := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 2*K n^2 by positivity)
  calc
    _ = 2*s*t*K n^2*|∑ z ∈ slopes n, row z a b| := by ring
    _ ≤ _ := hpair
    _ = (240*U*K n^2)*(n:ℝ)^2 := by ring
    _ ≤ 240*U*K n^2*(4*U*((sample n).card:ℝ)) :=
      mul_le_mul_of_nonneg_left hlow (by positivity)
    _ = _ := by ring


theorem continuity_proved : ContinuityGoal := by
  intro ε hε
  have ht : Tendsto K atTop atTop :=
    (tendsto_rpow_atTop (show (0:ℝ)<1/1000 by norm_num)).comp tendsto_natCast_atTop_atTop
  have he : ε/20*(2:ℕ) < ε/2 + -ε/3 := by push_cast; linarith
  filter_upwards [ht.eventually (eventually_ge_atTop 8),limitQ_eventually,
    cap_eventually (show 0 < ε/20 by positivity),absorb 480 he,eventually_ge_atTop 1]
    with n hk hq hc h hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hu : 0 ≤ (n:ℝ)^(ε/20) := by positivity
  have hs : 0 < (n:ℝ)^(ε/2) := by positivity
  rw [Real.rpow_mul_natCast hp.le,Real.rpow_add hp] at h
  intro a b ha hb
  have ha' : EBound n ((n:ℝ)^(ε/20)) ((n:ℝ)^(ε/2)) a := by
    unfold EBound
    rw [← Real.rpow_mul_natCast hp.le,show ε/2*(↑(2:ℕ):ℝ) = ε by push_cast; ring]
    exact energy_bound hu hc hq (by positivity) ha.1 (fun _ hw => ft_residual ha hw)
  have hb' : EBound n ((n:ℝ)^(ε/20)) 1 b := by
    unfold EBound
    rw [one_pow]
    exact energy_bound hu hc hq one_pos hb (fun _ hw => by rw [one_mul]; exact ft_small hb hw)
  constructor
  · have hh := (first_young hn hu hc hk hs.le zero_le_one ha' hb').trans h
    rw [mul_one] at hh
    exact le_of_mul_le_mul_left hh hs
  · have hh := (first_young hn hu hc hk zero_le_one hs.le hb' ha').trans h
    rw [one_mul] at hh
    exact le_of_mul_le_mul_left hh hs


/- A lower bound from split primes. We use a shorter norm interval (P,3P]. -/
def splitBelow (X : ℝ) : Finset ℕ :=
  (Ioc 0 ⌊X⌋₊).filter fun p => p.Prime ∧ p ≡ 1 [MOD 4]

def splitBand (n : ℕ) := splitBelow (3*K n^2) \ splitBelow (K n^2)

def thetaOne (x : ℝ) := ∑ p ∈ splitBelow x, Real.log p

open scoped Topology in
theorem theta_limit : Tendsto (fun x => thetaOne x / x) atTop (𝓝 ((2:ℝ)⁻¹)) := by
  have h := Chebyshev.tendsto_sum_log_prime_modEq_div_atTop
    (show Nat.Coprime 1 4 by decide)
  rw [show Nat.totient 4 = 2 by decide] at h
  simpa [thetaOne,splitBelow] using h

theorem band_info {n p : ℕ} (hp : p ∈ splitBand n) :
    Nat.Prime p ∧ p % 4 = 1 ∧ K n^2 < (p:ℝ) ∧ (p:ℝ) ≤ 3*K n^2 ∧ p ≤ limitQ n := by
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
  obtain ⟨hx,hy⟩ := mem_filter.mp h1
  obtain ⟨hp0,hp1⟩ := mem_Ioc.mp hx
  have hlt : K n^2 < (p:ℝ) := by
    by_contra! hle
    exact h2 (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp0,Nat.le_floor hle⟩,hy⟩)
  have hle : (p:ℝ) ≤ 3*K n^2 := (Nat.le_floor_iff (by positivity)).mp hp1
  exact ⟨hy.1,hy.2,hlt,hle,Nat.le_floor (by nlinarith [sq_nonneg (K n)])⟩

theorem theta_difference :
    ∀ᶠ n : ℕ in atTop, K n^2 ≤ 3 * (thetaOne (3*K n^2) - thetaOne (K n^2)) := by
  have ht : Tendsto K atTop atTop :=
    (tendsto_rpow_atTop (show (0:ℝ)<1/1000 by norm_num)).comp tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun n => K n^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp ht
  have hl := theta_limit.eventually_const_lt (show (1:ℝ)/3 < (2:ℝ)⁻¹ by norm_num)
  have hu := theta_limit.eventually_lt_const (show (2:ℝ)⁻¹ < 2/3 by norm_num)
  filter_upwards [ht'.eventually hu,(ht'.const_mul_atTop (by norm_num : (0:ℝ)<3)).eventually hl,
    ht.eventually (eventually_gt_atTop 0)] with n h1 h2 hp
  have hx : 0 < K n^2 := by positivity
  have hh := (div_lt_iff₀ hx).mp h1
  have hj := (lt_div_iff₀ (show 0 < 3*K n^2 by positivity)).mp h2
  linarith

theorem prime_supply :
    ∀ᶠ n : ℕ in atTop, K n^2 ≤ 3 * (splitBand n).card * Real.log n := by
  filter_upwards [theta_difference,limitQ_eventually] with n h hq
  have hsub : splitBelow (K n^2) ⊆ splitBelow (3*K n^2) := by
    intro p hp
    obtain ⟨hx,hy⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hx
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha,hb.trans
      (Nat.floor_mono (by nlinarith [sq_nonneg (K n)]))⟩,hy⟩
  have hsum : ∑ p ∈ splitBand n, Real.log p ≤ (splitBand n).card * Real.log n := by
    apply (sum_le_card_nsmul _ _ _ ?_).trans (by rw [nsmul_eq_mul])
    intro p hp
    obtain ⟨hp,_,_,_,hb⟩ := band_info hp
    exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hb.trans (limitQ_le hq))
  have he : (∑ p ∈ splitBand n, Real.log p) + thetaOne (K n^2) = thetaOne (3*K n^2) :=
    sum_sdiff hsub
  linarith


theorem prime_rep_coprime {p a b : ℕ} (hp : p.Prime) (he : a^2+b^2 = p) :
    Nat.gcd a b = 1 := by
  have hsq : Nat.gcd a b ^ 2 ∣ p := by
    rw [← he]
    exact dvd_add (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left ..) _)
      (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right ..) _)
  have hd : Nat.gcd a b ∣ p := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hsq
  rcases hp.eq_one_or_self_of_dvd _ hd with h | h
  · exact h
  · rw [h] at hsq
    have hle := Nat.le_of_dvd hp.pos hsq
    nlinarith [hp.two_le]

theorem prime_slope {n p : ℕ} (hp : p ∈ splitBand n) :
    ∃ z ∈ slopes n, modulus z = p := by
  classical
  obtain ⟨hpr,hmod,hlo,hhi,_⟩ := band_info hp
  let : Fact p.Prime := ⟨hpr⟩
  obtain ⟨a,b,he⟩ := Nat.Prime.sq_add_sq (show p % 4 ≠ 3 by omega)
  have hd := prime_rep_coprime hpr he
  let z : Pair := ((a:ℤ),(b:ℤ))
  have hm : modulus z = p := by
    apply Int.ofNat_injective
    change (modulus z:ℤ) = (p:ℤ)
    rw [modulus_int]
    simp only [z]
    exact_mod_cast he
  have hl : lengthSq z = (p:ℝ) := by rw [← modulus_real,hm]
  have hj : b ≠ 0 := by
    intro hb
    subst b
    simp only [Nat.gcd_zero_right] at hd
    subst a
    norm_num at he
    exact hpr.ne_one he.symm
  have hab : a ≠ b := by
    intro h
    subst b
    omega
  have hreg : regular z := by
    unfold regular z
    simp only
    omega
  have hcop : Int.gcd z.1 z.2 = 1 := by simpa only [z,Int.gcd_natCast_natCast] using hd
  have htop : lengthSq z < (2*K n)^2 := by
    have hh : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
    nlinarith
  have hk : 0 ≤ K n := by unfold K; positivity
  have hbox : z ∈ box (2*⌊K n⌋₊+2) := by
    refine mem_product.mpr ⟨side_mem ?_ hk,side_mem ?_ hk⟩
    · exact (le_add_of_nonneg_right (sq_nonneg _)).trans htop.le
    · exact (le_add_of_nonneg_left (sq_nonneg _)).trans htop.le
  exact ⟨z,mem_filter.mpr ⟨hbox,hreg,hcop,hl.symm ▸ hlo.le,htop⟩,hm⟩

theorem indicator_ft {A : Finset ℕ} (ha : A ⊆ Icc 1 N) :
    ft (indicator N A) 1 = (A.card:ℂ) := by
  let t := (univ : Finset (Fin N)).filter fun i => i.val+1 ∈ A
  have he : t.card = A.card := by
    refine card_bij (fun i _ => i.val+1) (fun _ hi => (mem_filter.mp hi).2) ?_ ?_
    · intro i _ j _ h
      exact Fin.ext (by omega)
    · intro k hk
      obtain ⟨hl,hu⟩ := mem_Icc.mp (ha hk)
      let i : Fin N := ⟨k-1,by omega⟩
      have h : i.val + 1 = k := by unfold i; simp; omega
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,by rwa [h]⟩,h⟩
  simp [ft,indicator,apply_ite (fun x : ℝ => (x:ℂ)),sum_boole,← he,t]

def nontrivialGrid (m : ℕ) := (grid m).erase 1

theorem grid_one {m : ℕ} (hm : 0 < m) : 1 ∈ grid m := (grid_mem hm).mpr (one_pow m)

theorem energy_erase {m : ℕ} (hm : 0 < m) {k : ℤ} (hk : IsCoprime (m:ℤ) k) (a : Vec N) :
    ∑ w ∈ nontrivialGrid m, ‖ft a (w ^ k)‖^2 =
    ∑ w ∈ nontrivialGrid m, ‖ft a w‖^2 := by
  apply (add_left_inj (‖ft a 1‖^2)).mp
  have h := sum_erase_add (grid m) (fun w => ‖ft a (w ^ k)‖^2) (grid_one hm)
  rw [one_zpow,grid_perm hm hk (fun w => ‖ft a w‖^2)] at h
  exact h.trans (sum_erase_add _ _ (grid_one hm)).symm

theorem indicator_row_nonneg (A : Finset ℕ) (z : Pair) :
    0 ≤ row z (indicator N A) (indicator N A) := by
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  simp only [indicator, PiLp.toLp_apply]
  split_ifs <;> norm_num


theorem indicator_row {A : Finset ℕ} (ha : A ⊆ Icc 1 N) {z : Pair} (hz : z ∈ slopes N) :
    (A.card:ℝ)^2 ≤ 4*K N^2*row z (indicator N A) (indicator N A) +
      ∑ w ∈ nontrivialGrid (modulus z), ‖ft (indicator N A) w‖^2 := by
  let a := indicator N A
  let S := nontrivialGrid (modulus z)
  let part (w : ℂ) := ft a (w^z.1) * ft a (w^(-z.2))
  have hm := (slope_bounds hz).1
  have h0 : part 1 = (A.card:ℂ)^2 := by simp [part, a,indicator_ft ha,sq]
  have hrow : (modulus z:ℂ)*(row z a a:ℂ) = (∑ w ∈ S, part w) + (A.card:ℂ)^2 :=
    (row_ft hz a a).trans ((sum_erase_add _ part (grid_one hm)).symm.trans (by rw [h0]; rfl))
  have hre := congrArg Complex.re hrow
  rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_mul,
    ← Complex.ofReal_pow,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re] at hre
  have hr : -(∑ w ∈ S, part w).re ≤ ∑ w ∈ S, ‖part w‖ := by
    rw [← Complex.neg_re]
    apply (Complex.re_le_norm _).trans
    rw [norm_neg]
    exact norm_sum_le _ _
  have hu : ∑ w ∈ S, ‖part w‖ ≤ ∑ w ∈ S, ‖ft a w‖^2 := by
    obtain ⟨hk,hj⟩ := slope_units hz
    have hsum : 2 * (∑ w ∈ S, ‖part w‖) ≤
        (∑ w ∈ S, ‖ft a (w^z.1)‖^2) + ∑ w ∈ S, ‖ft a (w^(-z.2))‖^2 := by
      rw [mul_sum,← sum_add_distrib]
      refine sum_le_sum fun w _ => ?_
      unfold part
      rw [norm_mul]
      nlinarith [sq_nonneg (‖ft a (w^z.1)‖ - ‖ft a (w^(-z.2))‖)]
    unfold S at hsum ⊢
    rw [energy_erase hm hk,energy_erase hm hj.neg_right] at hsum
    linarith
  have hle := mul_le_mul_of_nonneg_right (slope_bounds hz).2.2.le (indicator_row_nonneg (N:=N) A z)
  change (A.card:ℝ)^2 ≤ 4*K N^2*row z a a + ∑ w ∈ S, ‖ft a w‖^2
  change (modulus z:ℝ)*row z a a ≤ 4*K N^2*row z a a at hle
  linarith only [hre,hr,hu,hle]


theorem prime_order {p : ℕ} (hp : p.Prime) {w : ℂ} (hw : w ∈ nontrivialGrid p) :
    orderOf w = p := by
  obtain ⟨hn,hz⟩ := mem_erase.mp hw
  have hd := orderOf_dvd_of_pow_eq_one ((grid_mem hp.pos).mp hz)
  rcases hp.eq_one_or_self_of_dvd _ hd with he | he
  · have h := pow_orderOf_eq_one w
    rw [he,pow_one] at h
    exact (hn h).elim
  · exact he

theorem error_sum {n : ℕ} (hq : limitQ n ^ 4 ≤ n) {a : Vec n} (ha : Small a) :
    ∑ p ∈ splitBand n, ∑ w ∈ nontrivialGrid p, ‖ft a w‖^2 ≤ 2*(n:ℝ)^2 := by
  have hd : (splitBand n : Set ℕ).PairwiseDisjoint nontrivialGrid := by
    intro p hp r hr hne
    apply Finset.disjoint_left.mpr
    intro w h1 h2
    exact hne ((prime_order (band_info hp).1 h1).symm.trans (prime_order (band_info hr).1 h2))
  have hsub : (splitBand n).biUnion nontrivialGrid ⊆ spectrum (limitQ n) := by
    intro w hw
    obtain ⟨p,hp,hw⟩ := mem_biUnion.mp hw
    obtain ⟨hpr,_,_,_,hq'⟩ := band_info hp
    exact mem_biUnion.mpr ⟨p,mem_Icc.mpr ⟨hpr.pos,hq'⟩,(mem_erase.mp hw).2⟩
  rw [← sum_biUnion hd]
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
    (finite_sieve hq ha)

theorem prime_rows {n : ℕ} (hq : limitQ n ^ 4 ≤ n) {A : Finset ℕ} (hA : A ⊆ Icc 1 n) :
    (splitBand n).card * (A.card:ℝ)^2 ≤
      4*K n^2*(∑ z ∈ slopes n, row z (indicator n A) (indicator n A)) + 2*(n:ℝ)^2 := by
  let a := indicator n A
  let z (p : ℕ) : Pair := if h : p ∈ splitBand n then (prime_slope h).choose else (0,0)
  have hx (p : ℕ) (hp : p ∈ splitBand n) : z p ∈ slopes n ∧ modulus (z p) = p := by
    dsimp only [z]
    rw [dite_eq_left hp]
    exact (prime_slope hp).choose_spec
  have hi : Set.InjOn z ↑(splitBand n) := by
    intro p hp r hr he
    rw [← (hx p hp).2,← (hx r hr).2,he]
  have him : (splitBand n).image z ⊆ slopes n :=
    image_subset_iff.mpr fun p hp => (hx p hp).1
  have hr : ∑ p ∈ splitBand n, row (z p) a a ≤ ∑ t ∈ slopes n, row t a a := by
    rw [← sum_image hi (f := fun t => row t a a)]
    exact sum_le_sum_of_subset_of_nonneg him (fun t _ _ => indicator_row_nonneg A t)
  have hl (p : ℕ) (hp : p ∈ splitBand n) :
      (A.card:ℝ)^2 ≤ 4*K n^2*row (z p) a a + ∑ w ∈ nontrivialGrid p, ‖ft a w‖^2 := by
    have h := indicator_row hA (hx p hp).1
    rw [(hx p hp).2] at h
    exact h
  have hh := sum_le_sum hl
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum] at hh
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left hr (by positivity))
    (error_sum hq (small_indicator A)))

theorem box_upper {r : ℝ} (hr : 1 ≤ r) :
    ((box (2*⌊r⌋₊+2)).card:ℝ) ≤ (9*r)^2 := by
  rw [box,card_product,side_card,Nat.cast_mul,← sq]
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  linarith [Nat.floor_le (show 0 ≤ r by linarith)]

theorem sample_upper (n : ℕ) (hn : 0 < n) :
    ((sample n).card:ℝ) ≤ 6561*(n:ℝ)^2 := by
  classical
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hk : 1 ≤ K n := Real.one_le_rpow h (by norm_num)
  have hr : 1 ≤ radius n := Real.one_le_rpow h (by norm_num)
  have hs : ((slopes n).card:ℝ) ≤ (9*K n)^2 :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (box_upper hk)
  have hl : ((lifts n).card:ℝ) ≤ (9*radius n)^2 :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (box_upper hr)
  rw [sample,card_map,card_product,Nat.cast_mul]
  apply (mul_le_mul hs hl (by positivity) (by positivity)).trans
  exact le_of_eq (by rw [show (9*K n)^2*(9*radius n)^2 = 6561*(K n*radius n)^2 by ring,
    scale_product n hn])


theorem sample_positive {n : ℕ} (hn : 0 < n) (hk : 8 ≤ K n) {U : ℝ}
    (hu : 0 ≤ U) (hc : Cap n U) : 0 < ((sample n).card:ℝ) := by
  have hl := sample_lower n hn hk hu hc
  by_contra! h
  have hh := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4*U) h
  exact (by positivity : 0 < (n:ℝ)^2).not_ge (hl.trans hh)

theorem prime_algebra {P n a r L H W T : ℝ}
    (hp : 0 < P) (hn : 0 < n) (hl : 0 < L) (hW : 0 < W) (ht : 0 ≤ T)
    (hs : P ≤ 3*r*L) (hr : r*a^2 ≤ 4*P*T + 2*n^2) (hw : W ≤ 6561*n^2)
    (he : H = T/W) :
    (1/78732:ℝ)*(a/n)^2/L - (1/13122:ℝ)*P⁻¹ ≤ H := by
  have hh : 0 ≤ H := by rw [he]; positivity
  have ht' : T ≤ H * (6561*n^2) := by
    calc
      _ = H * W := by rw [he,div_mul_cancel₀ _ hW.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hw hh
  have h2 : P/(3*L) ≤ r := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h3 := (mul_le_mul_of_nonneg_right h2 (sq_nonneg a)).trans hr
  have h4 := h3.trans (add_le_add (mul_le_mul_of_nonneg_left ht' (by positivity)) le_rfl)
  apply le_of_mul_le_mul_left _ (show 0 < 26244*P*n^2 by positivity)
  calc
    _ = P/(3*L)*a^2 - 2*n^2 := by field_simp; ring
    _ ≤ 4*P*(H*(6561*n^2)) := by linarith only [h4]
    _ = _ := by ring

theorem prime_proved : PrimeGoal := by
  refine ⟨1/78732,1/13122,by norm_num,by norm_num,?_⟩
  have ht : Tendsto K atTop atTop :=
    (tendsto_rpow_atTop (show (0:ℝ)<1/1000 by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [prime_supply,limitQ_eventually,ht.eventually (eventually_ge_atTop 8),
    cap_eventually (by norm_num : (0:ℝ)<1), eventually_gt_atTop 1]
    with n hs hq hk hc hn
  have hn1 : 0 < n := by omega
  have hn2 : 1 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < K n := by linarith
  have hw := sample_positive hn1 hk (by positivity) hc
  have he : (n:ℝ)^(-(1/500:ℝ)) = (K n^2)⁻¹ := by
    unfold K
    rw [Real.rpow_neg (by positivity),← Real.rpow_mul_natCast (by positivity)]
    norm_num
  intro A hA
  rw [he]
  exact prime_algebra (by positivity : 0 < K n^2) (by positivity) (Real.log_pos hn2) hw
    (sum_nonneg fun z _ => indicator_row_nonneg A z) hs (prime_rows hq hA)
    (sample_upper n hn1) (lattice_formula hn1 _ _)


/- Two input proofs are still required. The last two statements are implications,
   and neither can be applied to the question without those proofs. -/
theorem power_bound (I : InverseGoal)
    (B : ModelGoal) : Target :=
  from_model prime_proved continuity_proved fibers_proved I B

theorem problem_773 (I : InverseGoal)
    (B : ModelGoal) : ¬ AlmostFull :=
  negative_answer (power_bound I B)


/- Exact symmetries of the full sampled law, including all support cutoffs. -/
def flipSlope (p : Label) : Label := ⟨p.k,-p.j,p.h,p.b⟩
def flipLift (p : Label) : Label := ⟨p.k,p.j,p.b,p.h⟩

theorem sample_iff (p : Label) :
    p ∈ sample N ↔ (p.k,p.j) ∈ slopes N ∧ (p.h,p.b) ∈ lifts N := by
  constructor
  · intro hp
    obtain ⟨⟨⟨k,j⟩,h,b⟩,hm,rfl⟩ := mem_map.mp hp
    exact mem_product.mp hm
  · intro h
    exact mem_map.mpr ⟨((p.k,p.j),(p.h,p.b)),mem_product.mpr h,rfl⟩

theorem sample_flipSlope {p : Label} (hp : p ∈ sample N) : flipSlope p ∈ sample N := by
  classical
  obtain ⟨hs,hl⟩ := (sample_iff _).mp hp
  obtain ⟨hb,hr,hg,hlo,hhi⟩ := mem_filter.mp hs
  obtain ⟨hk,hj⟩ := mem_product.mp hb
  obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
  apply (sample_iff _).mpr
  refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hk,mem_Icc.mpr ?_⟩,?_,?_,?_⟩,hl⟩
  · simp only [flipSlope]
    omega
  · simp only [regular, flipSlope, neg_ne_zero,neg_neg]
    exact ⟨hr.1,hr.2.2,hr.2.1⟩
  · simpa [flipSlope] using hg
  · simpa [flipSlope,lengthSq] using And.intro hlo hhi

theorem sample_flipLift {p : Label} (hp : p ∈ sample N) : flipLift p ∈ sample N := by
  obtain ⟨hs,hl⟩ := (sample_iff _).mp hp
  obtain ⟨hb,hr⟩ := mem_filter.mp hl
  obtain ⟨hh,hb⟩ := mem_product.mp hb
  refine (sample_iff _).mpr ⟨hs,mem_filter.mpr ⟨mem_product.mpr ⟨hb,hh⟩,?_⟩⟩
  simpa [lengthSq,flipLift,add_comm] using hr

end IndependentPowerAudit
