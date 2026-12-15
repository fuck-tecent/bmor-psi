import Conjectures.Goldbach.PcSphericalMobiusParity.Local
import Conjectures.Goldbach.PcSphericalMobiusParity.Product

open Finset Function CarryGap
noncomputable section
namespace SpherePC

abbrev Pair (ι : Type) := ι → Pt

structure Model (ι : Type) where
  s : ι → Params
  J : Finset ι

namespace Model

variable {ι : Type} [Fintype ι] [DecidableEq ι] (m : Model ι)

def states (i : ι) := (m.s i).sqr 0
def plans (i : ι) := range ((m.s i).K + 1)
def prob (i : ι) (r : ℕ) :=
  if i ∈ m.J then (m.s i).prob r else if r = (m.s i).r₀ then (1:ℝ) else 0
def edge (i : ι) (r : ℕ) (z : Pt) :=
  if (m.s i).ok r z then m.prob i r / ((m.s i).m r:ℝ)^2 else 0
def mu (i : ι) (z : Pt) := ∑ r ∈ m.plans i, m.edge i r z

omit [Fintype ι] [DecidableEq ι] in
theorem center_mem (i : ι) : (m.s i).r₀ ∈ m.plans i :=
  mem_range.mpr (Nat.lt_succ_of_le (m.s i).hr)

omit [Fintype ι] in
theorem prob_nn (i : ι) (r : ℕ) : 0 ≤ m.prob i r := by
  unfold prob
  split
  · exact (m.s i).prob_nn _
  · split <;> norm_num

omit [Fintype ι] in
theorem prob_one (i : ι) : ∑ r ∈ m.plans i, m.prob i r = 1 := by
  by_cases hi : i ∈ m.J
  · simp only [prob,hi,ite_true,plans,(m.s i).prob_sum]
  · simp [prob,hi,m.center_mem]

omit [Fintype ι] in
theorem edge_nn (i : ι) (r : ℕ) (z : Pt) : 0 ≤ m.edge i r z := by
  unfold edge
  split
  · exact div_nonneg (m.prob_nn ..) (sq_nonneg _)
  · exact le_rfl

omit [Fintype ι] in
theorem edge_sum (i : ι) (r : ℕ) (hr : r ∈ m.plans i) :
    ∑ z ∈ m.states i, m.edge i r z = m.prob i r := by
  unfold states edge
  rw [(m.s i).inside r (fun _ => m.prob i r / ((m.s i).m r:ℝ)^2),sum_const,
    nsmul_eq_mul,Params.sqr,card_product,card_range,Nat.cast_mul,← sq,
    mul_div_cancel₀ _ (pow_ne_zero _ ((m.s i).m_pos (Nat.le_of_lt_succ (mem_range.mp hr))).ne')]

omit [Fintype ι] in
theorem mu_nn (i : ι) (z : Pt) : 0 ≤ m.mu i z :=
  sum_nonneg fun _ _ => m.edge_nn ..

omit [Fintype ι] in
theorem mu_sum (i : ι) : ∑ z ∈ m.states i, m.mu i z = 1 := by
  unfold mu
  rw [sum_comm,← m.prob_one i]
  exact sum_congr rfl (m.edge_sum i)

theorem mass_nn (z) (_ : z ∈ grid m.states) : 0 ≤ wt m.mu z :=
  prod_nonneg fun _ _ => m.mu_nn ..

theorem mass_sum : (∑ z ∈ grid m.states, wt m.mu z) = 1 := weight_one m.mu_sum

omit [Fintype ι] in
theorem mu_active {i : ι} (hi : i ∈ m.J) : m.mu i = (m.s i).mass := by
  funext z
  simp only [mu,plans,edge,prob,hi,ite_true,Params.mass,Params.w]

def P (i : ι) (f : Pair ι → ℝ) (z : Pair ι) :=
  (m.s i).proj (fun u => f (update z i u)) (z i)

def K (i : ι) (f : Pair ι → ℝ) (z : Pair ι) :=
  (m.s i).trans (fun u => f (update z i u)) (z i)

def walk : List ι → (Pair ι → ℝ) → Pair ι → ℝ
  | [], f => f
  | i :: l, f => m.K i (walk l f)

def energy (f : Pair ι → ℝ) := av m.states m.mu fun z => f z ^ 2

def test (f g : Pair ι → ℝ) := av m.states m.mu fun z => 2 * f z * g z - g z ^ 2

theorem energy_nn (f) : 0 ≤ m.energy f :=
  sum_nonneg fun z hz => mul_nonneg (m.mass_nn z hz) (sq_nonneg _)

theorem test_self (f) : m.test f f = m.energy f :=
  sum_congr rfl fun z _ => by ring

omit [Fintype ι] in
theorem P_upd (i : ι) (f) (z : Pair ι) (u : Pt) :
    m.P i f (update z i u) = (m.s i).proj (fun v => f (update z i v)) u := by
  simp only [P,update_self,update_idem]

omit [Fintype ι] in
theorem K_upd (i : ι) (f) (z : Pair ι) (u : Pt) :
    m.K i f (update z i u) = (m.s i).trans (fun v => f (update z i v)) u := by
  simp only [K,update_self,update_idem]

theorem test_P {i : ι} (hi : i ∈ m.J) (f g) :
    m.test (m.P i f) g ≤ m.test f (m.P i g) := by
  apply av_slice m.mass_nn (m.mu_sum i)
  intro z _
  simp only [m.P_upd,m.mu_active hi]
  exact (m.s i).proj_dual (fun v => f (update z i v)) (fun v => g (update z i v))

theorem energy_P {i : ι} (hi : i ∈ m.J) (f) : m.energy (m.P i f) ≤ m.energy f := by
  apply av_slice m.mass_nn (m.mu_sum i)
  intro z _
  simp only [m.P_upd,m.mu_active hi]
  have h := (m.s i).norm2_nn (fun u => f (update z i u) -
    (m.s i).proj (fun v => f (update z i v)) u)
  rw [(m.s i).split_norm (fun v => f (update z i v))] at h
  exact sub_nonneg.mp h

def q (i : ι) := Real.exp (-2 * rate (m.s i).b * (m.s i).p)

theorem energy_K {i : ι} (hi : i ∈ m.J) (f) :
    m.energy (m.K i f) ≤ m.q i * m.energy f + (1-m.q i) * m.energy (m.P i f) := by
  unfold energy
  rw [← av_mul,← av_mul,← av_add]
  apply av_slice m.mass_nn (m.mu_sum i)
  intro z _
  simp only [m.mu_active hi,m.K_upd,m.P_upd,mul_add,sum_add_distrib,
    mul_left_comm ((m.s i).mass _) (m.q i),mul_left_comm ((m.s i).mass _) (1-m.q i),← mul_sum]
  exact (m.s i).step (fun v => f (update z i v))

omit [Fintype ι] in
theorem commute {i j : ι} (hij : i ≠ j) (f) : m.P i (m.K j f) = m.K j (m.P i f) := by
  funext z
  simp only [P,K,update_of_ne hij,update_of_ne hij.symm,update_comm hij,
    Params.proj,Params.trans]
  split
  · simp
  let a := m.s i
  let b := m.s j
  let c := (∑ u ∈ a.chain (z i), a.mass u)⁻¹
  rw [show (∑ u ∈ a.chain (z i), a.mass u)⁻¹ = c from rfl]
  simp only [mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  split
  · exact sum_congr rfl fun u _ => by ring
  · simp

omit [Fintype ι] in
theorem walk_P {i : ι} {l : List ι} (hi : i ∉ l) (f) :
    m.P i (m.walk l f) = m.walk l (m.P i f) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at hi
    rw [walk,walk,m.commute hi.1,ih hi.2]

def fixed (U : Finset ι) (g : Pair ι → ℝ) :=
  ∀ i ∈ U, ∀ z ∈ grid m.states, ∀ u ∈ (m.s i).chain (z i), g (update z i u) = g z

theorem more_fixed {i : ι} {U : Finset ι} {g} (hg : m.fixed U g) :
    m.fixed (insert i U) (m.P i g) := by
  intro j hj z hz u hu
  by_cases h : j = i
  · subst j
    rw [m.P_upd]
    exact (m.s i).proj_const hu _
  have hj' := (mem_insert.mp hj).resolve_left h
  unfold P
  rw [update_of_ne (Ne.symm h)]
  unfold Params.proj
  congr 1
  refine sum_congr rfl fun v hv => ?_
  have hv' := ((m.s i).mem_chain _ _).mp hv
  dsimp only
  rw [update_comm h,hg j hj' _ (upd hz hv'.1) u (by rw [update_of_ne h]; exact hu)]

end Model
end SpherePC
