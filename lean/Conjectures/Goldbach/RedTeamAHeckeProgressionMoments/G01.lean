import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Analysis.Normed.Lp.lpSpace

-- Radial
section
noncomputable section
namespace R42
open PowerSeries Finset
variable {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
theorem op_ultra [IsUltrametricDist E] : IsUltrametricDist (E →L[K] E) := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  intro f g
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (le_max_left _ _))
  intro x
  change ‖f x+g x‖ ≤ _
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  exact max_le ((f.le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    ((g.le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
theorem ultra_sum {I A : Type} [SeminormedAddCommGroup A] [IsUltrametricDist A]
    (s : Finset I) (f : I → A) {a : ℝ} (e : 0 ≤ a) (h : ∀ i ∈ s, ‖f i‖ ≤ a) :
    ‖∑ i ∈ s, f i‖ ≤ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h _ (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj)))
variable {A : Type} [NormedRing A]
def Radial (R : ℝ) (g : A⟦X⟧) := ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖coeff n g‖ * R^n ≤ B
namespace Radial
variable {f g : A⟦X⟧} {R : ℝ}
theorem const (R : ℝ) (a : A) : Radial R (C a) := by
  refine ⟨‖a‖,norm_nonneg _,?_⟩
  intro n
  rw [coeff_C]
  split
  · subst n;simp
  simp
theorem one (R : ℝ) : Radial R (1:A⟦X⟧) := by simpa using const R (1:A)
theorem x (r : 0 < R) : Radial R (X:A⟦X⟧) := by
  refine ⟨‖(1:A)‖*R,by positivity,?_⟩
  intro n
  rw [coeff_X]
  split
  · subst n;rw [pow_one]
  rw [norm_zero,zero_mul]
  positivity
theorem sub (a : Radial R f) (b : Radial R g) (r : 0 < R) : Radial R (f-g) := by
  obtain ⟨B,u,h⟩ := a
  obtain ⟨C,v,k⟩ := b
  refine ⟨B+C,by positivity,?_⟩
  intro n
  rw [map_sub]
  apply (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans
  rw [add_mul]
  exact add_le_add (h n) (k n)
theorem add (a : Radial R f) (b : Radial R g) (r : 0 < R) : Radial R (f+g) := by
  obtain ⟨B,u,h⟩ := a
  obtain ⟨C,v,k⟩ := b
  refine ⟨B+C,by positivity,?_⟩
  intro n
  rw [map_add]
  apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans
  rw [add_mul]
  exact add_le_add (h n) (k n)
theorem mul [IsUltrametricDist A] (a : Radial R f) (b : Radial R g) (r : 0 < R) :
    Radial R (f*g) := by
  obtain ⟨B,u,h⟩ := a
  obtain ⟨C,v,k⟩ := b
  refine ⟨B*C,by positivity,?_⟩
  intro n
  rw [coeff_mul,← le_div_iff₀ (by positivity)]
  apply ultra_sum _ _ (by positivity)
  intro i hi
  rw [le_div_iff₀ (by positivity),← mem_antidiagonal.mp hi,pow_add]
  apply (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (by positivity)).trans
  rw [mul_mul_mul_comm]
  exact mul_le_mul (h _) (k _) (by positivity) u
end Radial
end R42
end
end

-- Expansion
section
noncomputable section
namespace R42
open Filter Topology Finset
variable {K : Type} [NormedField K]
def Decays (B : ℝ) (f : ℕ → K) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ‖f n‖*B^n ≤ C
def powers (s : Finset K) (a : K → K) (m : ℕ) := ∑ z ∈ s, a z * z^m
def Expansion (f : ℕ → K) (a : K → K) :=
  ∀ B : ℝ, 0 < B → ∃ s : Finset K, ∀ t, s ⊆ t → Decays B (f-powers t a)
variable {B R : ℝ} {f g : ℕ → K} {a b : K → K}
theorem Decays.mono (u : Decays R f) (h : 0 < B) (e : B ≤ R) : Decays B f := by
  obtain ⟨C,hC,c⟩ := u
  exact ⟨C,hC,fun n hn => (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le e _)
    (norm_nonneg _)).trans (c n hn)⟩
theorem Decays.add (u : Decays B f) (v : Decays B g) (h : 0 < B) : Decays B (f+g) := by
  obtain ⟨C,hC,c⟩ := u
  obtain ⟨D,hD,d⟩ := v
  refine ⟨C+D,by positivity,?_⟩
  intro n hn
  rw [Pi.add_apply]
  apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans
  rw [add_mul]
  exact add_le_add (c n hn) (d n hn)
theorem Decays.neg (u : Decays B f) : Decays B (-f) := by
  simpa only [Decays,Pi.neg_apply,norm_neg] using u
theorem Decays.sub (u : Decays B f) (v : Decays B g) (h : 0 < B) : Decays B (f-g) :=
  by rw [sub_eq_add_neg];exact u.add v.neg h
theorem Decays.mul (u : Decays B f) (c : K) : Decays B (c • f) := by
  obtain ⟨C,hC,d⟩ := u
  refine ⟨‖c‖*C,by positivity,?_⟩
  intro n hn
  rw [Pi.smul_apply,smul_eq_mul,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (d n hn) (norm_nonneg _)
theorem Decays.zero (B : ℝ) : Decays B (0:ℕ → K) :=
  ⟨0,le_rfl,by simp⟩
theorem powers_sub (s : Finset K) (a b : K → K) :
    powers s (a-b) = powers s a-powers s b := by
  funext i
  simp only [powers,Pi.sub_apply,sub_mul,sum_sub_distrib]
theorem power_small (h : 0 < B) (s : Finset K)
    (e : ∀ z ∈ s, 1 < ‖z‖*B → a z = 0) : Decays B (powers s a) := by
  refine ⟨∑ z ∈ s, ‖a z‖,sum_nonneg fun _ _ => norm_nonneg _,?_⟩
  intro n _
  apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg h.le n)).trans
  rw [sum_mul]
  apply sum_le_sum
  intro z hz
  rw [norm_mul,norm_pow,mul_assoc,← mul_pow]
  rcases le_or_gt (‖z‖*B) 1 with i|i
  · exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by positivity) i)
  rw [e _ hz i,norm_zero,zero_mul]
theorem models (h : 0 < B) {s t : Finset K} (j : s ⊆ t)
    (e : Decays B (f-powers s b)) (same : ∀ z, 1 < ‖z‖*B → a z=b z)
    (none : ∀ z ∉ s, 1 < ‖z‖*B → b z=0) : Decays B (f-powers t a) := by
  classical
  have x : Decays B (powers t (a-b)) := power_small h _ (fun z _ hm => sub_eq_zero.mpr (same z hm))
  have y : Decays B (powers (t \ s) b) :=
    power_small h _ (fun z hz hm => none z (mem_sdiff.mp hz).2 hm)
  have m : powers t b = powers s b + powers (t \ s) b := by
    funext n
    rw [add_comm]
    exact (sum_sdiff j).symm
  rw [powers_sub,m] at x
  simpa only [show f-powers t a = f-powers s b-powers (t \ s) b -
      (powers t a-(powers s b+powers (t \ s) b)) by abel] using ((e.sub y h).sub x h)
theorem Expansion.add (u : Expansion f a) (v : Expansion g b) : Expansion (f+g) (a+b) := by
  classical
  intro B h
  obtain ⟨s,x⟩ := u B h
  obtain ⟨t,y⟩ := v B h
  refine ⟨s ∪ t,?_⟩
  intro r j
  have eq : powers r (a+b) = powers r a + powers r b := by
    funext n
    simp only [powers,Pi.add_apply,add_mul,sum_add_distrib]
  rw [eq,add_sub_add_comm]
  exact (x _ (union_subset_iff.mp j).1).add (y _ (union_subset_iff.mp j).2) h
theorem Expansion.mul (u : Expansion f a) (c : K) : Expansion (c • f) (c • a) := by
  intro B h
  obtain ⟨s,x⟩ := u B h
  refine ⟨s,fun t j => ?_⟩
  have m : powers t (c • a) = c • powers t a := by
    funext n
    simp only [powers,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]
  rw [m,← smul_sub]
  exact (x _ j).mul _
theorem Expansion.sub (u : Expansion f a) (v : Expansion g b) : Expansion (f-g) (a-b) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using u.add (v.mul (-1))
theorem Expansion.zero : Expansion (0:ℕ → K) 0 := by
  intro B _
  refine ⟨∅,fun t _ => ?_⟩
  have h : powers t (0:K → K) = 0 := by ext;simp [powers]
  rw [h,sub_zero]
  exact Decays.zero B
theorem Expansion.sum {I : Type} (s : Finset I) (f : I → ℕ → K) (a : I → K → K)
    (e : ∀ i ∈ s, Expansion (f i) (a i)) :
    Expansion (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];exact Expansion.zero
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (e i (mem_insert_self _ _)).add (ih fun j hj => e _ (mem_insert_of_mem hj))
end R42
end
end

-- ScalarSeries
section
noncomputable section
namespace R42
open PowerSeries Finset
variable {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
variable {R : ℝ} {g : K⟦X⟧} {H : (E →L[K] E)⟦X⟧}
def liftSeries (E : Type) [NormedAddCommGroup E] [NormedSpace K E] :=
  PowerSeries.map (algebraMap K (E →L[K] E))
theorem central (g : K⟦X⟧) (H : (E →L[K] E)⟦X⟧) :
    Commute (liftSeries E g) H := by
  unfold Commute SemiconjBy liftSeries
  apply PowerSeries.ext
  intro n
  rw [coeff_mul,coeff_mul,← Nat.sum_antidiagonal_swap]
  apply sum_congr rfl
  intro i _
  rw [coeff_map,coeff_map]
  exact Algebra.commutes _ _
theorem Radial.lift (e : Radial R g) (E : Type) [NormedAddCommGroup E] [NormedSpace K E]
    (r : 0 < R) : Radial R (liftSeries E g) := by
  obtain ⟨B,h,hb⟩ := e
  refine ⟨B,h,?_⟩
  intro n
  rw [liftSeries,coeff_map]
  refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans (hb n)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  exact (norm_smul _ _).le
def evaluate (H : (E →L[K] E)⟦X⟧) (u : E) (f : E →L[K] K) : K⟦X⟧ :=
  PowerSeries.mk fun n => f (coeff n H u)
theorem Radial.evaluation (e : Radial R H) (r : 0 < R) (u : E) (f : E →L[K] K) :
    Radial R (evaluate H u f) := by
  obtain ⟨B,h,hb⟩ := e
  refine ⟨‖f‖*B*‖u‖,by positivity,?_⟩
  intro n
  rw [evaluate,coeff_mk]
  apply (mul_le_mul_of_nonneg_right (f.le_opNorm _) (by positivity)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((coeff n H).le_opNorm _) (norm_nonneg _)) (by positivity)).trans
  rw [mul_assoc,mul_right_comm _ ‖u‖,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _))
    (norm_nonneg _)
theorem collapse (H : (E →L[K] E)⟦X⟧) (u : E) (f : E →L[K] K) :
    C (f.smulRight u) * H * C (f.smulRight u) =
      C (f.smulRight u) * liftSeries E (evaluate H u f) := by
  ext n x
  rw [coeff_mul_C,coeff_C_mul,coeff_C_mul,liftSeries,coeff_map,evaluate,coeff_mk]
  change f (coeff n H (f x • u)) • u = f (f (coeff n H u) • x) • u
  rw [map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
end R42
end
end

-- RankOne
section
noncomputable section
namespace R42
open PowerSeries Finset
variable {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
theorem adjugate {A : Type} [Ring A] {L H U G B : A}
    (e : L*H=G) (b : U*H*U=U*B) (c : Commute G (U*H)) (d : Commute B H) :
    (L-U) * (H * (G-B+U*H)) = G*(G-B) := by
  rw [← mul_assoc,sub_mul,e,sub_mul,mul_add,mul_add,← mul_assoc (U*H) U,b,
    mul_assoc U B H,d.eq,← mul_assoc U H B,c.eq]
  noncomm_ring
theorem shift_collapse {A : Type} [Ring A] {H U B : A⟦X⟧} (e : U*H*U = U*B) :
    X*U*H*(X*U)= X*U*(X*B) := by
  calc
    X*U*H*(X*U)= X*X*(U*H*U) := by
      rw [← mul_assoc (X*U*H) X U, (commute_X (X*U*H)).eq]
      simp only [mul_assoc]
    _ = X*U*(X*B) := by
      rw [e,← mul_assoc (X*U) X B,(commute_X (X*U)).eq]
      simp only [mul_assoc]
variable {R : ℝ} {T : E →L[K] E}
def Resolvent (R : ℝ) (T : E →L[K] E) :=
  ∃ (g : K⟦X⟧) (H : (E →L[K] E)⟦X⟧),
    constantCoeff g = 1 ∧ Radial R g ∧ Radial R H ∧
    (1-X*C T)*H = liftSeries E g
theorem Resolvent.next [IsUltrametricDist K] [IsUltrametricDist E] (r : 0 < R)
    (h : Resolvent R T) (u : E) (f : E →L[K] K) :
    Resolvent R (T + f.smulRight u) := by
  have := op_ultra (K:=K) (E:=E)
  obtain ⟨g,H,hg,a,b,e⟩ := h
  let B := X * evaluate H u f
  let U := X * C (f.smulRight u)
  have hb : Radial R B := (Radial.x r).mul (b.evaluation r _ _) r
  have hu : Radial R U := (Radial.x r).mul (Radial.const _ _) r
  have eB : liftSeries E B = X * liftSeries E (evaluate H u f) := by
    unfold B
    rw [map_mul,show liftSeries E (X:K⟦X⟧) = X from PowerSeries.map_X _]
  refine ⟨g*(g-B),H*(liftSeries E (g-B)+U*H),?_,a.mul (a.sub hb r) r,
    b.mul (((a.sub hb r).lift E r).add (hu.mul b r) r) r,?_⟩
  · simp only [B,map_mul,map_sub,hg,constantCoeff_X,zero_mul,sub_zero,one_mul]
  rw [map_add C,mul_add X,← sub_sub,map_mul,map_sub]
  have es : U*H*U = U*liftSeries E B := by rw [eB]; exact shift_collapse (collapse H u f)
  exact adjugate e es (central _ _) (central _ _)
end R42
end
end

-- Denominator
section
noncomputable section
namespace R42
open PowerSeries Finset
variable {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
variable {R : ℝ} {T : E →L[K] E}
theorem Resolvent.small (r : 0 < R) (h : ‖T‖*R ≤ 1) : Resolvent R T := by
  let H : (E →L[K] E)⟦X⟧ := PowerSeries.mk fun n => T^n
  refine ⟨1,H,constantCoeff_one,Radial.one _,?_,?_⟩
  · refine ⟨1,zero_le_one,?_⟩
    intro n
    unfold H
    rw [coeff_mk]
    cases n with
    | zero =>
      rw [pow_zero,pow_zero,mul_one]
      exact ContinuousLinearMap.norm_id_le
    | succ n =>
      apply (mul_le_mul_of_nonneg_right (norm_pow_le' T n.succ_pos) (by positivity)).trans
      rw [← mul_pow]
      exact pow_le_one₀ (by positivity) h
  rw [map_one,sub_mul,one_mul,mul_assoc]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [map_sub,coeff_zero_eq_constantCoeff_apply (X*_),
      map_mul,constantCoeff_X,zero_mul,sub_zero,coeff_zero_one]
    simp only [H,coeff_mk,pow_zero]
  | succ n =>
    rw [map_sub,coeff_succ_X_mul,coeff_C_mul,coeff_one,ite_eq_right (by omega)]
    simp only [H,coeff_mk,pow_succ' T n,sub_self]
def Elementary (P : E →L[K] E) :=
  ∃ (n : ℕ) (u : Fin n → E) (f : Fin n → E →L[K] K),
    P = ∑ i, (f i).smulRight (u i)
def Approx (T : E →L[K] E) :=
  ∀ ε : ℝ, 0 < ε → ∃ P : E →L[K] E, Elementary P ∧ ‖T-P‖ < ε
theorem Resolvent.finite [IsUltrametricDist K] [IsUltrametricDist E] (r : 0 < R)
    (h : Resolvent R T) {P : E →L[K] E} (e : Elementary P) : Resolvent R (T+P) := by
  obtain ⟨n,u,f,rfl⟩ := e
  generalize (univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,add_zero];exact h
  | @insert i s hi ih =>
    rw [sum_insert hi,add_comm ((f i).smulRight _),← add_assoc]
    exact ih.next r _ _
theorem Approx.denominator [IsUltrametricDist K] [IsUltrametricDist E] (h : Approx T)
    (r : 0 < R) : Resolvent R T := by
  obtain ⟨P,fin,le⟩ := h (1/R) (by positivity)
  rw [lt_div_iff₀ r] at le
  simpa only [sub_add_cancel] using (Resolvent.small r le.le).finite r fin
def Recurs (T : E →L[K] E) (g : ℕ → K) (H : ℕ → E →L[K] E) :=
  H 0=1 ∧ g 0=1 ∧ ∀ n, H (n+1) = T*H n + algebraMap K (E →L[K] E) (g (n+1))
theorem Resolvent.sequences (h : Resolvent R T) :
    ∃ (g : ℕ → K) (H : ℕ → E →L[K] E) (C : ℝ),
      Recurs T g H ∧ 0 < C ∧ (∀ n, ‖g n‖*R^n ≤ C) ∧ (∀ n, ‖H n‖*R^n ≤ C) := by
  obtain ⟨g,H,hg,⟨a,ha,ga⟩,⟨b,hb,gb⟩,e⟩ := h
  refine ⟨fun n => coeff n g,fun n => coeff n H,a+b+1,?_,by positivity,
    fun n => (ga n).trans ((le_add_of_nonneg_right hb).trans (le_add_of_nonneg_right zero_le_one)),
    fun n => (gb n).trans ((le_add_of_nonneg_left ha).trans (le_add_of_nonneg_right zero_le_one))⟩
  rw [sub_mul,one_mul,mul_assoc,liftSeries] at e
  have eq (n : ℕ) := congrArg (coeff n) e
  refine ⟨?_,by simpa only [coeff_zero_eq_constantCoeff_apply] using hg,?_⟩
  · have z := eq 0
    rw [map_sub,coeff_zero_eq_constantCoeff_apply (X*_),map_mul,
      constantCoeff_X,zero_mul,sub_zero,coeff_map,coeff_zero_eq_constantCoeff_apply g,hg,map_one] at z
    exact z
  intro n
  have a := eq (n+1)
  rw [map_sub,coeff_succ_X_mul,coeff_C_mul,coeff_map,sub_eq_iff_eq_add'] at a
  exact a
theorem Recurs.comm {g : ℕ → K} {H : ℕ → E →L[K] E} (h : Recurs T g H) (n : ℕ) :
    Commute (H n) T := by
  induction n with
  | zero => rw [h.1]; exact Commute.one_left _
  | succ n ih => rw [h.2.2]; exact ((Commute.refl _).mul_left ih).add_left (Algebra.commutes _ _)
end R42
end
end

-- Peak
section
noncomputable section
namespace R42
open PowerSeries Finset
variable {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
open Filter Topology
theorem tie {a b r t : ℝ} {i j : ℕ} (h : a*r^i ≤ b*r^j)
    (bp : 0 < b) (rp : 0 < r) (tr : r < t) (ij : i < j) : a*t^i < b*t^j := by
  have tp := rp.trans tr
  have e : 1 < t/r := (one_lt_div rp).mpr tr
  rw [show t=r*(t/r) from (mul_div_cancel₀ _ rp.ne').symm,mul_pow,mul_pow,← mul_assoc,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_lt
    (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ e ij) (by positivity))
theorem last_peak (s : Finset ℕ) (f : ℕ → ℝ) (hs : s.Nonempty) :
    ∃ r ∈ s, (∀ i ∈ s, f i ≤ f r) ∧ ∀ i ∈ s, r < i → f i < f r := by
  classical
  obtain ⟨m,hm,e⟩ := s.exists_max_image f hs
  let u := s.filter (fun i => f i=f m)
  have hu : u.Nonempty := ⟨m,mem_filter.mpr ⟨hm,rfl⟩⟩
  let r := u.max' hu
  obtain ⟨hr,eq⟩ := mem_filter.mp (u.max'_mem hu)
  refine ⟨r,hr,fun i hi => (e i hi).trans_eq eq.symm,?_⟩
  intro i hi gt
  exact (lt_of_le_of_ne (e i hi) (fun x => gt.not_ge
    (u.le_max' i (mem_filter.mpr ⟨hi,x⟩)))).trans_eq eq.symm
theorem strict_peak (a : ℕ → ℝ) (ha : a 0=1) (n : ℕ) (B : ℝ) (hb : 0 < B) :
    ∃ R : ℝ, B < R ∧ R < 2*B ∧ ∃ r ≤ n, 1 ≤ a r * R^r ∧
      ∀ i ≤ n, i ≠ r → a i * R^i < a r * R^r := by
  let s := range (n+1)
  have hzero : 0 ∈ s := mem_range.mpr (by omega)
  obtain ⟨r,hr,e,j⟩ := last_peak s (fun i => a i*B^i) ⟨0,hzero⟩
  have lower := e 0 hzero
  rw [ha,pow_zero,one_mul] at lower
  have pos := pos_of_mul_pos_left (zero_lt_one.trans_le lower) (by positivity)
  have u : ∀ᶠ t in 𝓝[>] B, ∀ i ∈ s, r < i → a i*t^i < a r*t^r := by
    apply (eventually_all_finset _).mpr
    intro i hi
    by_cases h : r < i
    · have x : Tendsto (fun t => a i*t^i) (𝓝[>] B) (𝓝 (a i*B^i)) :=
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).pow i |>.const_mul _
      have y : Tendsto (fun t => a r*t^r) (𝓝[>] B) (𝓝 (a r*B^r)) :=
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).pow r |>.const_mul _
      exact (x.eventually_lt y (j _ hi h)).mono (fun _ hf _ => hf)
    exact Eventually.of_forall fun _ t => False.elim (h t)
  have small : ∀ᶠ t in 𝓝[>] B, t < 2*B :=
    (gt_mem_nhds (show B < 2*B by linarith) : Set.Iio (2*B) ∈ 𝓝 B) |>
      mem_nhdsWithin_of_mem_nhds
  have big : ∀ᶠ t in 𝓝[>] B, B < t := self_mem_nhdsWithin
  obtain ⟨R,⟨lo,up⟩,w⟩ := ((big.and small).and u).exists
  change B < R at lo
  refine ⟨R,lo,up,r,Nat.lt_succ_iff.mp (mem_range.mp hr),lower.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le lo.le _) pos.le),?_⟩
  intro i hi ne
  have mem : i ∈ s := mem_range.mpr (by omega)
  rcases lt_or_gt_of_ne ne with h|h
  · exact tie (e _ mem) pos hb lo h
  exact w i mem h
end R42
end
end

-- Annulus
section
noncomputable section
namespace R42
open PowerSeries Finset
variable {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
open Filter Topology
variable {T : E →L[K] E} {B : ℝ}
structure Data (T : E →L[K] E) (R : ℝ) where
  N : ℕ
  r : ℕ
  g : ℕ → K
  H : ℕ → E →L[K] E
  h : Recurs T g H
  valid : r ≤ N
  one : 1 ≤ ‖g r‖*R^r
  gap : ∀ i ≤ N, i ≠ r → ‖g i‖*R^i < ‖g r‖*R^r
  last : ‖T*H N‖*R^(N+1) < ‖g r‖*R^r
  pos : 0 < R
theorem small_term {C : ℝ} (e : 0 < B) (_hc : 0 < C)
    {H : ℕ → E →L[K] E} (h : ∀ i, ‖H i‖*((2*B)*2)^i ≤ C) (T : E →L[K] E) :
    ∃ n, ‖T*H n‖ * (2*B)^(n+1) < 1 := by
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (2:ℝ)⁻¹ by positivity)
    (inv_lt_one_of_one_lt₀ one_lt_two)).const_mul (‖T‖*(2*B)*C)
  rw [mul_zero] at hlim
  obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
  refine ⟨n,lt_of_le_of_lt ?_ hn⟩
  apply (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (by positivity)).trans
  have b := mul_le_mul_of_nonneg_right (h n) (show 0 ≤ ((2:ℝ)⁻¹)^n by positivity)
  rw [mul_assoc,← mul_pow,mul_assoc,mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0),mul_one] at b
  rw [pow_succ',mul_mul_mul_comm, mul_assoc (‖T‖* (2*B))]
  exact mul_le_mul_of_nonneg_left b (by positivity)
theorem Approx.annulus [IsUltrametricDist K] [IsUltrametricDist E] (e : Approx T)
    (hb : 0 < B) : ∃ R, B < R ∧ Nonempty (Data T R) := by
  obtain ⟨g,H,C,h,hc,_,v⟩ :=
    (e.denominator (show 0 < (2*B)*2 by positivity)).sequences
  obtain ⟨n,hn⟩ := small_term hb hc v T
  obtain ⟨R,l,u,r,vr,hr,j⟩ := strict_peak (fun i => ‖g i‖)
    (by rw [h.2.1,norm_one]) n B hb
  have t := hb.trans l
  refine ⟨R,l,⟨n,r,g,H,h,vr,hr,j,?_,t⟩⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t.le u.le _) (norm_nonneg _)).trans_lt
    (hn.trans_le hr)
end R42
end
end

-- Difference
section
noncomputable section
namespace R42
open PowerSeries Finset
variable {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
open Filter Topology
variable {R : ℝ} {T : E →L[K] E}
def diff (T : E →L[K] E) (f : ℤ → E) (n : ℤ) := f n - T (f (n-1))
def batch (H : ℕ → E →L[K] E) (N : ℕ) (f : ℤ → E) (n : ℤ) :=
  ∑ i ∈ range (N+1), H i (f (n-i))
theorem difference {g : ℕ → K} {H : ℕ → E →L[K] E} (e : Recurs T g H)
    (N : ℕ) (f : ℤ → E) (n : ℤ) :
    diff T (batch H N f) n =
    (∑ i ∈ range (N+1), g i • f (n-i)) - (T*H N) (f (n-(N+1:ℕ))) := by
  unfold diff batch
  induction N with
  | zero =>
    simp only [sum_range_one,e.1,e.2.1,one_smul,Nat.cast_zero,zero_add,Nat.cast_one,sub_zero,
      one_apply_eq_self,mul_one]
  | succ N ih =>
    rw [sum_range_succ (n:=N+1),sum_range_succ (n:=N+1),sum_range_succ (n:=N+1),map_add]
    rw [← sub_sub,add_sub_right_comm,ih]
    have h (x : E) : H (N+1) x = T (H N x) + g (N+1) • x := by rw [e.2.2];rfl
    rw [h, mul_apply_eq_comp, mul_apply_eq_comp,
      show n-1-((N+1:ℕ):ℤ)=n-((N.succ+1:ℕ):ℤ) by omega]
    abel
theorem switch {g : ℕ → K} {H : ℕ → E →L[K] E} (e : Recurs T g H)
    (N : ℕ) (f : ℤ → E) (n : ℤ) :
    batch H N (diff T f) n = diff T (batch H N f) n := by
  unfold batch diff
  rw [map_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [map_sub,show n-i-1=n-1-i by omega]
  have h (x : E) : H i (T x) = T (H i x) :=
    congrArg (fun w : E →L[K] E => w x) (e.comm i).eq
  rw [h]
namespace Data
variable (d : Data T R)
def fix (f : ℤ → E) (n : ℤ) := (d.g d.r)⁻¹ • batch d.H d.N f (n+d.r)
theorem nz : d.g d.r ≠ 0 := by
  intro h
  have u := d.one
  rw [h,norm_zero,zero_mul] at u
  exact one_pos.not_ge u
theorem commute (f : ℤ → E) : d.fix (diff T f) = diff T (d.fix f) := by
  funext n
  rw [diff,fix,fix,fix,switch d.h,diff,map_smul,smul_sub,
    show n+d.r-1=n-1+d.r by omega]
def other := (range (d.N+1)).erase d.r
theorem residual (f : ℤ → E) (n : ℤ) :
    f n - diff T (d.fix f) n =
      (d.g d.r)⁻¹ • ((T*d.H d.N) (f (n+d.r-(d.N+1:ℕ))) -
        ∑ i ∈ d.other, d.g i • f (n+d.r-i)) := by
  have ir : d.r ∈ range (d.N+1) := mem_range.mpr (Nat.lt_succ_iff.mpr d.valid)
  rw [← d.commute,fix,switch d.h,difference d.h,← add_sum_erase _ _ ir, add_sub_cancel_right,smul_sub,smul_add,inv_smul_smul₀ d.nz,smul_sub]
  unfold other
  abel
end Data
end R42
end
end

-- ShellBounds
section
noncomputable section
namespace R42
open PowerSeries Finset
variable {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
open Filter Topology
variable {R : ℝ} {T : E →L[K] E}
def Sized (R B : ℝ) (f : ℤ → E) := ∀ n, ‖f n‖*R^n ≤ B
variable {f : ℤ → E} {B : ℝ}
theorem Sized.nonneg (h : Sized R B f) : 0 ≤ B := by
  have e := h 0
  rw [zpow_zero,mul_one] at e
  exact (norm_nonneg _).trans e
theorem Sized.le [IsUltrametricDist E] {I : Type} (s : Finset I) (a : I → E)
    (b : ℝ) (hb : 0 ≤ b) {c : ℝ} (hc : 0 < c)
    (e : ∀ i ∈ s, ‖a i‖*c ≤ b) : ‖∑ i ∈ s, a i‖*c ≤ b := by
  simp only [← le_div_iff₀ hc] at e ⊢
  exact ultra_sum _ _ (by positivity) e
namespace Data
variable (d : Data T R)
def mag := ‖d.g d.r‖ * R^d.r
theorem mag_pos : 0 < d.mag := zero_lt_one.trans_le d.one
theorem scaled_bound (h : Sized R B f) (a : ℝ) (i : ℕ) (n : ℤ) (y : E)
    (le : ‖y‖ ≤ a*‖f (n+d.r-i)‖) (ha : 0 ≤ a) :
    ‖(d.g d.r)⁻¹ • y‖ * R^n ≤ (a*R^i/d.mag)*B := by
  have r := d.pos
  rw [norm_smul,norm_inv,div_mul_eq_mul_div,le_div_iff₀ d.mag_pos]
  unfold mag
  rw [show ‖d.g d.r‖⁻¹ * ‖y‖ * R^n * (‖d.g d.r‖ * R^d.r) = ‖y‖ * (R^n * R^d.r) by
    have hn : ‖d.g d.r‖ ≠ 0 := norm_ne_zero_iff.mpr d.nz
    field_simp]
  apply (mul_le_mul_of_nonneg_right le (mul_nonneg (zpow_pos r n).le (pow_nonneg r.le _))).trans
  rw [show R^n * R^d.r = R^i * R^(n+d.r-i) by
    rw [← zpow_natCast,← zpow_natCast,← zpow_add₀ r.ne',← zpow_add₀ r.ne']
    congr 1
    omega]
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (h _) (by positivity)
theorem constants : ∃ L q : ℝ, 0 < L ∧ 0 ≤ q ∧ q < 1 ∧
    (∀ i ≤ d.N, ‖d.H i‖ * R^i/d.mag ≤ L) ∧
    (∀ i ∈ d.other, ‖d.g i‖ * R^i/d.mag ≤ q) ∧
    ‖T*d.H d.N‖ * R^(d.N+1)/d.mag ≤ q := by
  classical
  have r := d.pos
  have m := d.mag_pos
  let A (i : ℕ) := ‖d.H i‖ * R^i/d.mag
  let tail := ‖T*d.H d.N‖ * R^(d.N+1)/d.mag
  let C (i : ℕ) := if i=d.r then tail else ‖d.g i‖ * R^i/d.mag
  have ir : d.r ∈ range (d.N+1) := mem_range.mpr (by have e := d.valid;omega)
  obtain ⟨i,_,hi⟩ := exists_max_image _ A ⟨_,ir⟩
  obtain ⟨j,hj,b⟩ := exists_max_image _ C ⟨_,ir⟩
  have t : tail ≤ C j := by simpa only [C,ite_eq_left rfl] using b d.r ir
  refine ⟨max 1 (A i),C j,lt_max_of_lt_left zero_lt_one,
    le_trans (by unfold tail;positivity) t,?_,?_,?_,t⟩
  · unfold C tail
    split
    · exact (div_lt_one m).mpr d.last
    next ne => exact (div_lt_one m).mpr (d.gap j (Nat.lt_succ_iff.mp (mem_range.mp hj)) ne)
  · exact fun k hk => (hi _ (mem_range.mpr (Nat.lt_succ_iff.mpr hk))).trans (le_max_right _ _)
  intro k hk
  obtain ⟨ne,hk⟩ := mem_erase.mp hk
  have e := b k hk
  unfold C at e
  rwa [ite_eq_right ne] at e
end Data
end R42
end
end

-- Contraction
section
noncomputable section
namespace R42
open PowerSeries Finset
variable {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
open Filter Topology
variable {R : ℝ} {T : E →L[K] E}
variable [IsUltrametricDist E]
theorem ultra_sub {x y : E} {a : ℝ} (h : ‖x‖ ≤ a) (e : ‖y‖ ≤ a) : ‖x-y‖ ≤ a := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h (by rw [norm_neg];exact e))
theorem ultra_sub_mul {x y : E} {a c : ℝ} (r : 0 < c)
    (h : ‖x‖*c ≤ a) (e : ‖y‖*c ≤ a) : ‖x-y‖*c ≤ a := by
  rw [← le_div_iff₀ r] at h e ⊢
  exact ultra_sub h e
namespace Data
variable (d : Data T R)
def err (f : ℤ → E) : ℤ → E := fun n => f n - diff T (d.fix f) n
theorem estimates : ∃ L q : ℝ, 0 < L ∧ 0 ≤ q ∧ q < 1 ∧
    ∀ {B : ℝ} {f : ℤ → E}, Sized R B f → Sized R (L*B) (d.fix f) ∧ Sized R (q*B) (d.err f) := by
  obtain ⟨L,q,hL,hq,fq,A,G,t⟩ := d.constants
  refine ⟨L,q,hL,hq,fq,?_⟩
  intro B f h
  have u := h.nonneg
  constructor
  · intro n
    rw [fix,batch,Finset.smul_sum]
    apply Sized.le _ _ _ (by positivity) (zpow_pos d.pos n)
    intro i hi
    exact (d.scaled_bound h _ i n _ ((d.H i).le_opNorm _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (A _ (Nat.lt_succ_iff.mp (mem_range.mp hi))) u)
  intro n
  rw [err,residual,smul_sub,Finset.smul_sum]
  apply ultra_sub_mul (zpow_pos d.pos n)
  · exact (d.scaled_bound h _ (d.N+1) n _ ((T*d.H d.N).le_opNorm _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right t u)
  apply Sized.le _ _ _ (by positivity) (zpow_pos d.pos n)
  intro i hi
  exact (d.scaled_bound h ‖d.g i‖ i n _ (norm_smul _ _).le (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (G i hi) u)
def rem (f : ℤ → E) : ℕ → ℤ → E
  | 0 => f
  | k+1 => d.err (rem f k)
theorem iterate : ∃ L q : ℝ, 0 < L ∧ 0 ≤ q ∧ q < 1 ∧
    ∀ {B : ℝ} {f : ℤ → E}, Sized R B f → ∀ k : ℕ,
      Sized R (B*q^k) (d.rem f k) ∧ Sized R (L*B*q^k) (d.fix (d.rem f k)) := by
  obtain ⟨L,q,hL,hq,fq,e⟩ := d.estimates
  refine ⟨L,q,hL,hq,fq,?_⟩
  intro B f h k
  have a : Sized R (B*q^k) (d.rem f k) := by
    induction k with
    | zero => rwa [rem,pow_zero,mul_one]
    | succ k ih => rw [rem,pow_succ,← mul_assoc,mul_comm _ q];exact (e ih).2
  exact ⟨a,by rw [mul_assoc];exact (e a).1⟩
end Data
end R42
end
end

-- Bilateral
section
noncomputable section
namespace R42
open PowerSeries Finset
variable {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
open Filter Topology
variable {R : ℝ} {T : E →L[K] E}
variable {f g : ℤ → E} {B C q : ℝ}
theorem Sized.add (a : Sized R B f) (b : Sized R C g) (r : 0 < R) :
    Sized R (B+C) (fun n => f n+g n) := by
  intro n
  apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (zpow_pos r n).le).trans
  rw [add_mul]
  exact add_le_add (a n) (b n)
theorem Sized.sub (a : Sized R B f) (b : Sized R C g) (r : 0 < R) :
    Sized R (B+C) (fun n => f n-g n) := by
  intro n
  apply (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (zpow_pos r n).le).trans
  rw [add_mul]
  exact add_le_add (a n) (b n)
theorem Sized.smul (a : Sized R B f) (c : K) :
    Sized R (‖c‖*B) (fun n => c • f n) := by
  intro n
  rw [norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (a n) (norm_nonneg _)
theorem vanish {s : ℕ → ℤ → E} (r : 0 < R) (hq : 0 ≤ q) (up : q < 1)
    (a : ∀ i, Sized R (B*q^i) (s i)) (n : ℤ) :
    Tendsto (fun i => s i n) atTop (𝓝 0) := by
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one hq up).const_mul B
  rw [mul_zero] at t
  have u := t.div_const (R^n)
  rw [zero_div] at u
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun i => (le_div_iff₀ (zpow_pos r n)).mpr (a i n)) u
theorem convergence [IsUltrametricDist E] [CompleteSpace E] {s : ℕ → ℤ → E}
    (r : 0 < R) (hq : 0 ≤ q) (up : q < 1) (a : ∀ i, Sized R (B*q^i) (s i)) :
    ∃ x : ℤ → E, Sized R B x ∧ ∀ n,
      Tendsto (fun k => ∑ i ∈ range k, s i n) atTop (𝓝 (x n)) := by
  have t (n : ℤ) : Summable (fun i => s i n) := by
    apply Summable.of_norm_bounded (((summable_geometric_of_lt_one hq up).mul_left B).div_const (R^n))
    intro i
    exact (le_div_iff₀ (zpow_pos r n)).mpr (a i n)
  refine ⟨fun n => ∑' i, s i n,?_,fun n => (t n).hasSum.tendsto_sum_nat⟩
  have hb : 0 ≤ B := by simpa using (a 0).nonneg
  intro n
  apply le_of_tendsto' (((t n).hasSum.tendsto_sum_nat).norm.mul_const (R^n))
  intro k
  exact Sized.le (range k) _ B hb (zpow_pos r n) (fun i _ => (a i n).trans
    (mul_le_of_le_one_right hb (pow_le_one₀ hq up.le)))
namespace Data
variable (d : Data T R)
theorem telescope (f : ℤ → E) (n : ℤ) (k : ℕ) :
    (∑ i ∈ range k, d.fix (d.rem f i) n) -
      T (∑ i ∈ range k, d.fix (d.rem f i) (n-1)) = f n - d.rem f k n := by
  induction k with
  | zero => simp [rem]
  | succ k ih =>
    rw [sum_range_succ,sum_range_succ,map_add,add_sub_add_comm,ih,rem,err,diff]
    abel
variable [IsUltrametricDist E]
include d in
theorem unique (h : Sized R B f) (e : Sized R C g) (eq : diff T f = diff T g) : f=g := by
  let u := fun i => f i-g i
  have a : diff T u=0 := by
    funext i
    have m : diff T f i=diff T g i := congrFun eq _
    unfold diff at *
    simp only [u,map_sub,Pi.zero_apply]
    rw [sub_sub_sub_comm,m,sub_self]
  have b (k : ℕ) : d.rem u k = u := by
    induction k with
    | zero => rfl
    | succ k ih =>
      funext n
      rw [rem,ih,err,← d.commute,a,fix,batch]
      simp
  obtain ⟨_,q,_,hq,fq,j⟩ := d.iterate
  funext n
  apply sub_eq_zero.mp
  have t := vanish d.pos hq fq (fun i => (j (h.sub e d.pos) i).1) n
  change Tendsto (fun i => d.rem u i n) _ _ at t
  simp only [b] at t
  exact tendsto_nhds_unique tendsto_const_nhds t
include d in
theorem solve [CompleteSpace E] : ∃ L : ℝ, 0 < L ∧ ∀ {f : ℤ → E} {B : ℝ},
    Sized R B f → ∃ x : ℤ → E, Sized R (L*B) x ∧ diff T x = f := by
  obtain ⟨L,q,hL,hq,fq,j⟩ := d.iterate
  refine ⟨L,hL,?_⟩
  intro f B h
  obtain ⟨x,s,a⟩ := convergence d.pos hq fq (fun i => (j h i).2)
  refine ⟨x,s,?_⟩
  funext n
  have t := (a n).sub ((T.continuous.tendsto _).comp (a (n-1)))
  have y := (vanish d.pos hq fq (fun i => (j h i).1) n).const_sub (f n)
  rw [sub_zero] at y
  exact tendsto_nhds_unique t (y.congr (fun k => (d.telescope f n k).symm))
end Data
end R42
end
end

-- Green
section
noncomputable section
namespace R42
open PowerSeries Finset
variable {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
open Filter Topology
variable {R : ℝ} {T : E →L[K] E}
def pulse (v : E) (n : ℤ) := if n=0 then v else 0
theorem pulse_size (v : E) (R : ℝ) : Sized R ‖v‖ (pulse v) := by
  intro n
  by_cases e : n=0
  · simp [e,pulse]
  simp [pulse,e]
structure Green (T : E →L[K] E) (R : ℝ) where
  U : ℤ → E →L[K] E
  C : ℝ
  pc : 0 < C
  pr : 0 < R
  sized : ∀ x, Sized R (C*‖x‖) (fun n => U n x)
  eq : ∀ x, diff T (fun n => U n x) = pulse x
  unique : ∀ {f g : ℤ → E} {A B : ℝ}, Sized R A f → Sized R B g →
    diff T f = diff T g → f=g
theorem Data.green [IsUltrametricDist E] [CompleteSpace E] (d : Data T R) :
    Nonempty (Green T R) := by
  obtain ⟨C,h,s⟩ := d.solve
  choose u a b using fun x => s (pulse_size x R)
  have add (x y : E) : u (x+y) = fun n => u x n + u y n := by
    apply d.unique (a _) ((a x).add (a y) d.pos)
    rw [b]
    funext n
    have e := congrFun (b x) n
    have h := congrFun (b y) n
    unfold diff at *
    rw [map_add,add_sub_add_comm,e,h]
    simp only [pulse]
    split <;> simp
  have smul (c : K) (x : E) : u (c • x) = fun n => c • u x n := by
    apply d.unique (a _) ((a x).smul c)
    rw [b]
    funext n
    have e := congrFun (b x) n
    unfold diff at *
    rw [map_smul,← smul_sub,e]
    simp only [pulse]
    split <;> simp
  let v (n : ℤ) : E →ₗ[K] E :=
    { toFun := fun x => u x n
      map_add' := fun x y => congrFun (add x y) n
      map_smul' := fun c x => congrFun (smul c x) n }
  have y (n : ℤ) (x : E) : ‖v n x‖ ≤ (C/R^n)*‖x‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (zpow_pos d.pos n)]
    exact a x n
  exact ⟨⟨fun n => (v n).mkContinuous _ (y n),C,h,d.pos,a,b,d.unique⟩⟩
theorem Approx.green [IsUltrametricDist K] [IsUltrametricDist E] [CompleteSpace E]
    (e : Approx T) {B : ℝ} (b : 0 < B) : ∃ R, B < R ∧ Nonempty (Green T R) := by
  obtain ⟨R,r,⟨d⟩⟩ := e.annulus b
  exact ⟨R,r,d.green⟩
namespace Green
variable (G : Green T R)
theorem apply_eq (x : E) (n : ℤ) :
    G.U n x - T (G.U (n-1) x) = pulse x n := congrFun (G.eq x) n
theorem step (x : E) (n : ℕ) :
    G.U ((n:ℤ)+1) x = T (G.U n x) := by
  have e := G.apply_eq x (n+1)
  rw [pulse,ite_eq_right (by omega),add_sub_cancel_right,sub_eq_zero] at e
  exact e
theorem future (x : E) (n : ℕ) : G.U n x = (T^n) (G.U 0 x) := by
  induction n with
  | zero => rw [pow_zero,one_apply_eq_self,Nat.cast_zero]
  | succ n h => rw [Nat.cast_succ,G.step,h,pow_succ',mul_apply_eq_comp]
theorem op_bound (n : ℤ) : ‖G.U n‖*R^n ≤ G.C := by
  rw [← le_div_iff₀ (zpow_pos G.pr n)]
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg G.pc.le (zpow_pos G.pr _).le)
  intro x
  rw [div_mul_eq_mul_div,le_div_iff₀ (zpow_pos G.pr n)]
  exact G.sized x n
end Green
end R42
end
end

-- Projector
section
noncomputable section
namespace R42
open PowerSeries Finset
variable {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
open Filter Topology
variable {R : ℝ} {T : E →L[K] E}
namespace Green
variable (G : Green T R)
theorem natural {F : Type} [NormedAddCommGroup F] [NormedSpace K F] {S : F →L[K] F}
    (H : Green S R) (A : E →L[K] F) (eq : ∀ x, S (A x) = A (T x)) (x : E) (n : ℤ) :
    H.U n (A x) = A (G.U n x) := by
  have e : Sized R (‖A‖*(G.C*‖x‖)) (fun i => A (G.U i x)) := by
    intro i
    apply (mul_le_mul_of_nonneg_right (A.le_opNorm _) (zpow_pos G.pr i).le).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (G.sized x i) (norm_nonneg _)
  refine congrFun (H.unique (H.sized _) e ?_) n
  rw [H.eq]
  funext i
  rw [diff,eq,← map_sub,G.apply_eq]
  simp only [pulse]
  split <;> simp
theorem commute (n : ℤ) : Commute (G.U n) T := by
  apply ContinuousLinearMap.ext
  intro x
  exact G.natural G T (fun _ => rfl) _ _
theorem on_forward (x : E) (n : ℤ) :
    G.U n (G.U 0 x) = if 0 ≤ n then G.U n x else 0 := by
  let f (i : ℤ) := if 0 ≤ i then G.U i x else 0
  have e : Sized R (G.C*‖x‖) f := by
    intro i
    unfold f
    split
    · exact G.sized x i
    rw [norm_zero,zero_mul]
    exact mul_nonneg G.pc.le (norm_nonneg _)
  refine congrFun (G.unique (G.sized _) e ?_) n
  rw [G.eq]
  funext i
  rcases lt_trichotomy i 0 with h|h|h
  · simp [diff,f,pulse,h.ne,h.not_ge,show ¬1 ≤ i by omega]
  · simp [diff,f,pulse,h]
  rw [diff]
  simp only [f,ite_eq_left h.le,ite_eq_left (show 0 ≤ i-1 by omega)]
  rw [apply_eq,pulse,pulse,ite_eq_right h.ne',ite_eq_right h.ne']
def P := 1-G.U 0
theorem P_apply (x : E) : G.P x=x-G.U 0 x := rfl
theorem back (x : E) : G.P x = -(T (G.U (-1) x)) := by
  have e := G.apply_eq x 0
  simp only [pulse,ite_true,zero_sub] at e
  rw [P_apply]
  nth_rw 1 [← e]
  abel
theorem idempotent : G.P * G.P = G.P := by
  ext x
  rw [mul_apply_eq_comp,P_apply,P_apply,map_sub,on_forward,ite_eq_left le_rfl,sub_self,sub_zero]
theorem P_comm : Commute G.P T :=
  (Commute.one_left T).sub_left (G.commute 0)
theorem decay (n : ℕ) :
    ‖T^n * (1-G.P)‖ * R^n ≤ G.C := by
  have e : T^n * (1-G.P) = G.U n := by
    rw [P,sub_sub_cancel]
    exact ContinuousLinearMap.ext (fun x => (G.future x n).symm)
  rw [e,← zpow_natCast]
  exact G.op_bound n
end Green
end R42
end
end

-- Fast
section
noncomputable section
namespace R42
open PowerSeries Finset
variable {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
open Filter Topology
variable {R : ℝ} {T : E →L[K] E}
namespace Green
variable (G : Green T R)
def fast : Submodule K E := LinearMap.range G.P.toLinearMap
theorem in_fast {x : E} : x ∈ G.fast ↔ G.P x = x := by
  constructor
  · rintro ⟨y,rfl⟩
    exact congrArg (fun A : E →L[K] E => A y) G.idempotent
  intro e
  exact ⟨x,e⟩
theorem stable (x : E) (h : x ∈ G.fast) : T x ∈ G.fast := by
  apply G.in_fast.mpr
  have he : G.P (T x) = T (G.P x) := congrArg (fun A : E →L[K] E => A x) G.P_comm.eq
  rw [he,G.in_fast.mp h]
theorem inject_test (Q : E →L[K] E) (e : ‖T-Q‖*‖G.U (-1)‖ < 1)
    (x : E) (h : x ∈ G.fast) (zero : Q (G.U (-1) x) = 0) : x = 0 := by
  have w := (T-Q).le_opNorm (G.U (-1) x)
  have j : (T-Q) (G.U (-1) x) = -x := by
    change T _ - Q _ = _
    rw [zero,sub_zero,← neg_eq_iff_eq_neg,← G.back,G.in_fast.mp h]
  rw [j,norm_neg] at w
  by_contra nx
  have m := w.trans (mul_le_mul_of_nonneg_left ((G.U (-1)).le_opNorm x) (norm_nonneg _))
  rw [← mul_assoc] at m
  exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr nx) e).not_ge m
theorem finite (h : Approx T) : FiniteDimensional K G.fast := by
  obtain ⟨Q,⟨n,u,f,q⟩,e⟩ := h (1/(‖G.U (-1)‖+1)) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at e
  have k : ‖T-Q‖*‖G.U (-1)‖ < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg _)) e
  let F : G.fast →ₗ[K] (Fin n → K) :=
    LinearMap.pi (fun i => ((f i).comp (G.U (-1))).toLinearMap.comp G.fast.subtype)
  apply FiniteDimensional.of_injective F
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply Subtype.ext
  apply G.inject_test Q k x x.property
  rw [q,sum_apply]
  apply sum_eq_zero
  intro i _
  have m : f i (G.U (-1) x) = 0 := congrFun hx i
  rw [ContinuousLinearMap.smulRight_apply,m,zero_smul]
def part : Module.End K G.fast :=
  T.toLinearMap.restrict (fun x e => G.stable x e)
theorem part_pow (x : G.fast) (n : ℕ) :
    ((G.part^n) x).val = (T^n) x.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
    exact congrArg T ih
end Green
end R42
end
end

-- FiniteTrace
section
noncomputable section
namespace R42
open PowerSeries Finset
variable {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
open Module.End
inductive Records (T : E →L[K] E) (t : K) : Prop where
  | via {W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      (u : W →ₗ[K] E) (v : E →ₗ[K] W)
      (prod : ∀ x, T x = u (v x))
      (tr : t = LinearMap.trace K W (v.comp u)) : Records T t
variable {T S : E →L[K] E} {a b : K}
theorem Records.sub (e : Records T a) (j : Records S b) : Records (T-S) (a-b) := by
  obtain @⟨W,_,_,_,u,v,h,rfl⟩ := e
  obtain @⟨Z,_,_,_,x,y,k,rfl⟩ := j
  let U := LinearMap.coprod u (-x)
  let V := LinearMap.prod v y
  refine Records.via U V (fun z => ?_) ?_
  · change T z-S z = u (v z) + -(x (y z))
    rw [h,k,sub_eq_add_neg]
  have eq : V.comp U = (LinearMap.inl K W Z).comp (v.comp U) +
      (LinearMap.inr K W Z).comp (y.comp U) := by
    apply LinearMap.ext
    intro z
    apply Prod.ext
    · change v (U z) = v (U z) + 0
      rw [add_zero]
    · change y (U z) = 0 + y (U z)
      rw [zero_add]
  have e1 : (v.comp U).comp (LinearMap.inl K W Z) = v.comp u := by
    ext z
    change v (u z + -x 0) = v (u z)
    rw [map_zero,neg_zero,add_zero]
  have e2 : (y.comp U).comp (LinearMap.inr K W Z) = -(y.comp x) := by
    ext z
    change y (u 0 + -x z) = -y (x z)
    rw [map_zero,zero_add,map_neg]
  rw [eq,map_add,LinearMap.trace_comp_comm' (g:=LinearMap.inl K W Z),LinearMap.trace_comp_comm' (g:=LinearMap.inr K W Z),
    e1,e2,map_neg,sub_eq_add_neg]
theorem ms_bound [IsUltrametricDist K] {C : ℝ} (hC : 0 ≤ C) (s : Multiset K)
    (h : ∀ a ∈ s, ‖a‖ ≤ C) : ‖s.sum‖ ≤ C := by
  induction s using Multiset.induction_on with
  | empty => simpa
  | cons x s ih =>
    rw [Multiset.sum_cons]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      (h x (Multiset.mem_cons_self _ _)) (ih fun _ hj => h _ (Multiset.mem_cons_of_mem hj)))
theorem Records.bound [IsAlgClosed K] [IsUltrametricDist K] (e : Records T a) :
    ‖a‖ ≤ ‖T‖ := by
  obtain @⟨W,_,_,_,u,v,h,rfl⟩ := e
  rw [trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  apply ms_bound (norm_nonneg _)
  intro z hz
  by_cases nz : z=0
  · rw [nz,norm_zero];exact norm_nonneg _
  have ev := (hasEigenvalue_iff_isRoot_charpoly (v.comp u) z).mpr
    ((Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mp hz)
  obtain ⟨x,hx⟩ := ev.exists_hasEigenvector
  have eq : v (u x) = z • x := hx.apply_eq_smul
  have ne : u x ≠ 0 := by
    intro w
    rw [w,map_zero] at eq
    exact hx.2 ((smul_eq_zero.mp eq.symm).resolve_left nz)
  have le := T.le_opNorm (u x)
  rw [h,eq,map_smul,norm_smul] at le
  exact le_of_mul_le_mul_right le (norm_pos_iff.mpr ne)
end R42
end
end

-- TraceLimit
section
noncomputable section
namespace R42
open PowerSeries Finset
variable {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
open Filter Topology
variable {R : ℝ} {T : E →L[K] E}
variable {S : E →L[K] E} {a b : K}
def Traced (T : E →L[K] E) (a : K) :=
  ∃ (A : ℕ → E →L[K] E) (s : ℕ → K),
    Tendsto A atTop (𝓝 T) ∧ Tendsto s atTop (𝓝 a) ∧ ∀ i, Records (A i) (s i)
theorem Records.limit (h : Records T a) : Traced T a :=
  ⟨fun _ => T,fun _ => a,tendsto_const_nhds,tendsto_const_nhds,fun _ => h⟩
theorem Traced.control [IsAlgClosed K] [IsUltrametricDist K]
    (h : Traced T a) (e : Traced S b) : ‖a-b‖ ≤ ‖T-S‖ := by
  obtain ⟨A,s,hA,hs,g⟩ := h
  obtain ⟨B,t,hB,ht,k⟩ := e
  exact le_of_tendsto_of_tendsto' (hs.sub ht).norm (hA.sub hB).norm
    (fun i => ((g i).sub (k i)).bound)
theorem Traced.unique [IsAlgClosed K] [IsUltrametricDist K]
    (h : Traced T a) (e : Traced T b) : a=b := by
  have u := h.control e
  rw [sub_self,norm_zero] at u
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm u (norm_nonneg _)))
namespace Green
variable (G : Green T R)
def proj : E →ₗ[K] G.fast :=
  G.P.toLinearMap.codRestrict _ (fun x => ⟨x,rfl⟩)
theorem proj_self (x : G.fast) : G.proj x=x :=
  Subtype.ext (G.in_fast.mp x.property)
theorem part_trace [FiniteDimensional K G.fast] (n : ℕ) :
    Records (T^n*G.P) (LinearMap.trace K G.fast (G.part^n)) := by
  refine Records.via (G.fast.subtype.comp (G.part^n)) G.proj
    (fun x => (G.part_pow (G.proj x) n).symm) ?_
  have e : G.proj.comp (G.fast.subtype.comp (G.part^n)) = G.part^n := by
    apply LinearMap.ext
    intro x
    exact G.proj_self _
  rw [e]
theorem trace_decay [IsAlgClosed K] [IsUltrametricDist K] [FiniteDimensional K G.fast]
    (n : ℕ) (e : Traced (T^n) a) :
    ‖a-LinearMap.trace K G.fast (G.part^n)‖ * R^n ≤ G.C := by
  have h := e.control (G.part_trace n).limit
  have b := G.decay n
  rw [mul_sub,mul_one] at b
  exact (mul_le_mul_of_nonneg_right h (pow_nonneg G.pr.le _)).trans b
variable {A : E →L[K] E}
theorem goes (h : Commute A T) (x : E) : G.P (A x) = A (G.P x) := by
  have v := G.natural G A (fun _ => DFunLike.congr_fun h.symm.eq _) x 0
  rw [G.P_apply,G.P_apply,map_sub,v]
theorem takes (h : Commute A T) (x : E) (m : x ∈ G.fast) : A x ∈ G.fast := by
  rw [in_fast,G.goes h,G.in_fast.mp m]
def along (h : Commute A T) : Module.End K G.fast :=
  A.toLinearMap.restrict (fun x e => G.takes h x e)
theorem along_comm (h : Commute A T) : Commute (G.along h) G.part := by
  apply LinearMap.ext
  intro x
  exact Subtype.ext (DFunLike.congr_fun h.eq x.val)
theorem along_decay [IsAlgClosed K] [IsUltrametricDist K] [FiniteDimensional K G.fast]
    (h : Commute A T) (n : ℕ) (e : Traced (A*T^n) a) :
    ‖a-LinearMap.trace K G.fast (G.along h*G.part^n)‖ * R^n ≤ ‖A‖*G.C := by
  have j : Records (A*(T^n*G.P)) (LinearMap.trace K G.fast (G.along h*G.part^n)) := by
    refine Records.via (G.fast.subtype.comp (G.along h * G.part^n)) G.proj
      (fun x => congrArg A (G.part_pow (G.proj x) n).symm) ?_
    have s : G.proj.comp (G.fast.subtype.comp (G.along h * G.part^n)) =
        G.along h * G.part^n := by
      apply LinearMap.ext
      intro x
      exact G.proj_self _
    rw [s]
  have m := e.control j.limit
  rw [← mul_sub,show T^n-T^n*G.P=T^n*(1-G.P) by
    rw [mul_sub,mul_one]] at m
  apply (mul_le_mul_of_nonneg_right (m.trans (norm_mul_le _ _)) (pow_nonneg G.pr.le _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (G.decay n) (norm_nonneg _)
end Green
end R42
end
end

-- Pieces
section
noncomputable section
namespace R42
open Module Module.End Finset
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
open Classical in
def labels (T : End K V) : Finset K := T.charpoly.roots.toFinset
theorem label_iff (T : End K V) (z : K) : z ∈ labels T ↔ T.HasEigenvalue z := by
  classical
  rw [labels,Multiset.mem_toFinset,Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
    hasEigenvalue_iff_isRoot_charpoly]
theorem outside (T : End K V) {z : K} (h : z ∉ labels T) : T.maxGenEigenspace z = ⊥ := by
  by_contra u
  apply h
  rw [maxGenEigenspace_eq_genEigenspace_finrank] at u
  exact (label_iff _ _).mpr (hasEigenvalue_of_hasGenEigenvalue (hasGenEigenvalue_iff.mpr u))
theorem components [IsAlgClosed K] (T : End K V) :
    ∃ q : ∀ z : K, V →ₗ[K] T.maxGenEigenspace z,
      (∀ z, ∀ x : T.maxGenEigenspace z, q z x = x) ∧
      (∑ z ∈ labels T, (T.maxGenEigenspace z).subtype.comp (q z)) = LinearMap.id := by
  classical
  let d := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    T.independent_maxGenEigenspace T.iSup_maxGenEigenspace_eq_top
  let _ := d.chooseDecomposition
  let q (z : K) : V →ₗ[K] T.maxGenEigenspace z :=
    (DirectSum.component K K _ z).comp (DirectSum.decomposeLinearEquiv T.maxGenEigenspace).toLinearMap
  have qp (z : K) (x : T.maxGenEigenspace z) : q z x = x :=
    Subtype.ext (DirectSum.decompose_of_mem_same T.maxGenEigenspace x.property)
  refine ⟨q,qp,?_⟩
  apply DirectSum.decompose_lhom_ext T.maxGenEigenspace
  intro z
  apply LinearMap.ext
  intro x
  by_cases e : z ∈ labels T
  · rw [LinearMap.comp_apply,LinearMap.sum_apply,sum_eq_single_of_mem z e]
    · exact congrArg Subtype.val (qp z x)
    intro w _ ne
    exact DirectSum.decompose_of_mem_ne T.maxGenEigenspace x.property ne.symm
  have hx : x = 0 := by
    apply Subtype.ext
    exact (show T.maxGenEigenspace z ≤ ⊥ from le_of_eq (outside T e)) x.property
  rw [hx,map_zero,map_zero]
theorem slice_trace [IsAlgClosed K] (T A : End K V)
    (B : ∀ z : K, End K (T.maxGenEigenspace z))
    (eq : ∀ z, ∀ x : T.maxGenEigenspace z, A x = B z x) :
    LinearMap.trace K V A = ∑ z ∈ labels T, LinearMap.trace K _ (B z) := by
  classical
  obtain ⟨q,hq,s⟩ := components T
  have e : A = ∑ z ∈ labels T, ((T.maxGenEigenspace z).subtype.comp (B z)).comp (q z) := by
    apply LinearMap.ext
    intro x
    have a := LinearMap.congr_fun s x
    rw [LinearMap.sum_apply,LinearMap.id_apply] at a
    rw [← a,map_sum,a,LinearMap.sum_apply]
    apply sum_congr rfl
    intro z _
    exact eq _ _
  rw [e,map_sum]
  apply sum_congr rfl
  intro z _
  rw [LinearMap.trace_comp_comm']
  congr 1
  exact LinearMap.ext fun x => hq _ _
end R42
end
end

-- Weights
section
noncomputable section
namespace R42
open Module Module.End Finset
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {A T : End K V}
def slice (h : Commute A T) (z : K) : End K (T.maxGenEigenspace z) :=
  A.restrict (mapsTo_maxGenEigenspace_of_comm h.symm z)
def rootPart (T : End K V) (z : K) := slice (Commute.refl T) z
def wt (h : Commute A T) (z : K) := LinearMap.trace K _ (slice h z)
theorem slice_comm (h : Commute A T) (z : K) :
    Commute (slice h z) (rootPart T z) := by
  apply LinearMap.ext
  intro x
  exact Subtype.ext (LinearMap.congr_fun h.eq x.val)
theorem rootPart_pow (T : End K V) (z : K) (x : T.maxGenEigenspace z) (n : ℕ) :
    ((rootPart T z^n) x).val = (T^n) x.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
    exact congrArg T ih
variable [FiniteDimensional K V]
theorem trace_part (h : Commute A T) (z : K) (n : ℕ) :
    LinearMap.trace K _ (slice h z * rootPart T z^n) = wt h z * z^n := by
  have u : IsNilpotent (rootPart T z-algebraMap K _ z) := by
    have g := isNilpotent_restrict_maxGenEigenspace_sub_algebraMap T z
    exact g
  induction n with
  | zero => rw [pow_zero,mul_one,pow_zero,mul_one];rfl
  | succ n ih =>
    have c : Commute (slice h z*rootPart T z^n) (rootPart T z) :=
      (slice_comm h z).mul_left ((Commute.refl _).pow_left n)
    rw [pow_succ,← mul_assoc,Module.End.mul_eq_comp,
      LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent z c u,ih,pow_succ,mul_comm z,
      mul_assoc]
theorem spectrum [IsAlgClosed K] (h : Commute A T) (n : ℕ) :
    LinearMap.trace K V (A*T^n) = ∑ z ∈ labels T, wt h z * z^n := by
  rw [slice_trace T _ (fun z => slice h z * rootPart T z^n)]
  · exact sum_congr rfl fun z _ => trace_part h z n
  intro z x
  exact congrArg A (rootPart_pow T z x n).symm
theorem id_wt (T : End K V) (z : K) :
    wt (Commute.one_left T) z = (finrank K (T.maxGenEigenspace z) : K) := by
  change LinearMap.trace K _ LinearMap.id = _
  rw [LinearMap.trace_id]
theorem spectra [IsAlgClosed K] (T : End K V) (n : ℕ) :
    LinearMap.trace K V (T^n) =
      ∑ z ∈ labels T, (finrank K (T.maxGenEigenspace z) : K)*z^n := by
  simpa only [one_mul,id_wt] using spectrum (Commute.one_left T) n
end R42
end
end

-- Inclusion
section
noncomputable section
namespace R42
open PowerSeries Finset
variable {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
open Filter Topology
variable {R : ℝ} {T : E →L[K] E}
open Module Module.End
def lin (T : E →L[K] E) : End K E := T.toLinearMap
namespace Green
variable (G : Green T R)
variable {z : K} {x : E}
theorem kill (h : 1 < ‖z‖*R) (e : T (G.U 0 x) = z • G.U 0 x) : G.U 0 x = 0 := by
  have val (n : ℕ) : G.U n x=z^n • G.U 0 x := by
    induction n with
    | zero => rw [Nat.cast_zero,pow_zero,one_smul]
    | succ n ih => rw [Nat.cast_succ,G.step,ih,map_smul,e,smul_smul,pow_succ]
  by_contra b
  have p := norm_pos_iff.mpr b
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (G.C*‖x‖ / ‖G.U 0 x‖) h
  have op := G.sized x n
  dsimp only at op
  rw [val,norm_smul,norm_pow,zpow_natCast,mul_right_comm,← mul_pow] at op
  exact ((div_lt_iff₀ p).mp hn).not_ge op
theorem contain (h : 1 < ‖z‖*R) (e : x ∈ (lin T).maxGenEigenspace z) : x ∈ G.fast := by
  rw [mem_maxGenEigenspace] at e
  obtain ⟨n,q⟩ := e
  suffices G.U 0 x = 0 from G.in_fast.mpr (by rw [P_apply,this,sub_zero])
  induction n generalizing x with
  | zero =>
    rw [pow_zero,one_apply_eq_self] at q
    rw [q,map_zero]
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp] at q
    have ep := ih q
    change G.U 0 (T x-z • x)=0 at ep
    have t : G.U 0 (T x) = T (G.U 0 x) := DFunLike.congr_fun (G.commute 0).eq x
    rw [map_sub,map_smul,t,sub_eq_zero] at ep
    exact G.kill h ep
theorem member (x : G.fast) (z : K) :
    x ∈ G.part.maxGenEigenspace z ↔ x.val ∈ (lin T).maxGenEigenspace z := by
  rw [mem_maxGenEigenspace,mem_maxGenEigenspace]
  apply exists_congr
  intro n
  have e : (((G.part - z • 1)^n) x).val = ((lin T - z • 1)^n) x.val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
      exact congrArg (fun v => T v-z • v) ih
  rw [← e]
  exact ⟨fun e => by rw [e];rfl,fun e => Subtype.ext e⟩
def identify (h : 1 < ‖z‖*R) :
    G.part.maxGenEigenspace z ≃ₗ[K] (lin T).maxGenEigenspace z where
  toFun y := ⟨y.val.val,(G.member _ _).mp y.property⟩
  invFun x := ⟨⟨x.val,G.contain h x.property⟩,(G.member _ _).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
variable {A : E →L[K] E}
theorem lift_comm (a : Commute A T) : Commute (lin A) (lin T) :=
  LinearMap.ext fun x => DFunLike.congr_fun a.eq x
theorem fixed_weight [FiniteDimensional K G.fast] (a : Commute A T) (h : 1 < ‖z‖*R) :
    wt (G.along_comm a) z = wt (lift_comm a) z := by
  have := FiniteDimensional.of_injective (G.identify h).symm.toLinearMap
    (G.identify h).symm.injective
  exact (LinearMap.trace_conj' (slice (G.along_comm a) z) (G.identify h)).symm
end Green
end R42
end
end

-- Spectral
section
noncomputable section
namespace R42
open PowerSeries Finset
variable {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
open Filter Topology
variable {R : ℝ} {T : E →L[K] E}
open Module Module.End
theorem weight_off {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {J U : End K V} (h : Commute J U) {z : K} (e : z ∉ labels U) : wt h z = 0 := by
  have k : slice h z = 0 := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext ((show U.maxGenEigenspace z ≤ ⊥ from le_of_eq (outside U e)) (slice h z x).property)
  rw [wt,k,map_zero]
variable [IsAlgClosed K] [IsUltrametricDist K] [IsUltrametricDist E] [CompleteSpace E]
theorem Approx.series (e : Approx T) {A : E →L[K] E} (h : Commute A T)
    {f : ℕ → K} (hf : ∀ n, 0 < n → Traced (A*T^n) (f n)) :
    Expansion f (wt (Green.lift_comm h)) := by
  intro B hb
  obtain ⟨R,hr,⟨G⟩⟩ := e.green hb
  have := G.finite e
  refine ⟨labels G.part,?_⟩
  intro t j
  have dec : Decays R (f-powers (labels G.part) (wt (G.along_comm h))) := by
    refine ⟨‖A‖*G.C,mul_nonneg (norm_nonneg _) G.pc.le,?_⟩
    intro n hn
    have u := G.along_decay h n (hf n hn)
    rw [spectrum (G.along_comm h)] at u
    exact u
  apply models hb j (dec.mono hb hr.le)
  · exact fun z hz => (G.fixed_weight h (hz.trans_le
      (mul_le_mul_of_nonneg_left hr.le (norm_nonneg z)))).symm
  exact fun _ ne _ => weight_off _ ne
omit [IsAlgClosed K] in
theorem Approx.local_finite (e : Approx T) {z : K} (hz : z ≠ 0) :
    FiniteDimensional K ((lin T).maxGenEigenspace z) := by
  have v := norm_pos_iff.mpr hz
  obtain ⟨R,hr,⟨G⟩⟩ := e.green (show 0 < 1/‖z‖ by positivity)
  have := G.finite e
  have w := (div_lt_iff₀' v).mp hr
  exact FiniteDimensional.of_injective (G.identify w).symm.toLinearMap (G.identify w).symm.injective
theorem Approx.plain (e : Approx T) {f : ℕ → K}
    (hf : ∀ n, 0 < n → Traced (T^n) (f n)) :
    Expansion f (fun z => (finrank K ((lin T).maxGenEigenspace z) : K)) := by
  have j : Expansion f (wt (Green.lift_comm (Commute.one_left T))) :=
    e.series (Commute.one_left T) (by intro n hn;rw [one_mul];exact hf n hn)
  intro B hb
  obtain ⟨s,u⟩ := j B hb
  refine ⟨s,fun t ht => ?_⟩
  have eq : powers t (wt (Green.lift_comm (Commute.one_left T))) =
      (fun i => ∑ z ∈ t, wt (Green.lift_comm (Commute.one_left T)) z*z^i) := rfl
  obtain ⟨C,k,l⟩ := u _ ht
  refine ⟨C,k,?_⟩
  intro n hn
  have h := l n hn
  rw [Pi.sub_apply,eq] at h
  rw [Pi.sub_apply,powers]
  suffices (∑ z ∈ t, wt (Green.lift_comm (Commute.one_left T)) z*z^n) =
      ∑ z ∈ t, (finrank K ((lin T).maxGenEigenspace z) : K)*z^n from by rw [← this];exact h
  apply sum_congr rfl
  intro z _
  by_cases hz : z=0
  · rw [hz,zero_pow hn.ne',mul_zero,mul_zero]
  have := e.local_finite hz
  change LinearMap.trace K ((lin T).maxGenEigenspace z) LinearMap.id * z^n = _
  rw [LinearMap.trace_id]
end R42
end
end

-- Arrays
section
noncomputable section
namespace R44
open Finset Filter Topology R42
abbrev Box (K I : Type) [NontriviallyNormedField K] := lp (fun _ : I => K) ⊤
abbrev Op (K I : Type) [NontriviallyNormedField K] := Box K I →L[K] Box K I
variable {K I J : Type} [NontriviallyNormedField K]
theorem at_most (x : Box K I) (i : I) : ‖x i‖ ≤ ‖x‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ _
theorem supremum {x : Box K I} {A : ℝ} (ha : 0 ≤ A) (e : ∀ i, ‖x i‖ ≤ A) :
    ‖x‖ ≤ A := lp.norm_le_of_forall_le ha e
theorem box_ultra [IsUltrametricDist K] : IsUltrametricDist (Box K I) := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  intro x y
  apply supremum (by positivity)
  intro i
  exact (IsUltrametricDist.norm_add_le_max (x i) (y i)).trans (max_le_max (at_most x i) (at_most y i))
def atRow (i : I) : Box K I →L[K] K := lp.evalCLM K _ _ i
theorem row_apply (i : I) (x : Box K I) : atRow i x=x i := rfl
def pack (x : I → K) {A : ℝ} (e : ∀ i, ‖x i‖ ≤ A) : Box K I :=
  ⟨x,memℓp_infty ⟨A,by rintro _ ⟨i,rfl⟩;exact e i⟩⟩
def point (K : Type) [NontriviallyNormedField K] (i : I) : Box K I := by
  classical
  exact pack (fun j => if j=i then 1 else 0) (A:=1) (by intro j;split <;> simp)
theorem point_apply [DecidableEq I] (i j : I) :
    point K i j = if j=i then 1 else 0 := by
  classical
  unfold point
  change @ite K (j=i) (Classical.propDecidable _) 1 0 = _
  by_cases h : j=i <;> simp [h]
theorem box_ext {x y : Box K I} (h : ∀ i, x i=y i) : x=y := lp.ext (funext h)
theorem op_ext {S T : Box K I →L[K] Box K J} (h : ∀ x i, S x i=T x i) : S=T :=
  ContinuousLinearMap.ext fun x => box_ext (h x)
theorem op_bound {T : Box K I →L[K] Box K J} {A : ℝ}
    (ha : 0 ≤ A) (e : ∀ (x : Box K I) (j : J), ‖T x j‖ ≤ A*‖x‖) : ‖T‖ ≤ A :=
  T.opNorm_le_bound ha (fun x => supremum (by positivity) (e x))
def create (v : I → Box K J →L[K] K) {A : ℝ} (h : 0 ≤ A)
    (e : ∀ (x : Box K J) i, ‖v i x‖ ≤ A*‖x‖) : Box K J →L[K] Box K I :=
  LinearMap.mkContinuous
    { toFun := fun x => pack (fun i => v i x) (e x)
      map_add' := fun x y => box_ext (fun i => map_add (v i) x y)
      map_smul' := fun c x => box_ext (fun i => map_smul (v i) c x) }
    A (fun x => supremum (by positivity) (e x))
end R44
end
end

-- Diagonal
section
noncomputable section
namespace R44
open Finset Filter Topology R42
variable {K I J : Type} [NontriviallyNormedField K]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace K E]
variable {T S : E →L[K] E} {a b : K}
theorem record_scale (h : Records T a) (c : K) : Records (c • T) (c*a) := by
  obtain @⟨W,_,_,_,u,v,e,rfl⟩ := h
  refine Records.via (c • u) v (fun x => congrArg (c • ·) (e x)) ?_
  rw [LinearMap.comp_smul,map_smul,smul_eq_mul]
theorem record_add (h : Records T a) (g : Records S b) : Records (T+S) (a+b) := by
  simpa only [neg_one_smul,neg_one_mul,sub_neg_eq_add] using h.sub (record_scale g (-1))
theorem record_single (f : E →L[K] K) (u : E) : Records (f.smulRight u) (f u) := by
  refine Records.via (LinearMap.toSpanSingleton K E u) f.toLinearMap (fun _ => rfl) ?_
  have e : f.toLinearMap.comp (LinearMap.toSpanSingleton K E u) = f u • LinearMap.id := by
    apply LinearMap.ext
    intro x
    change f (x • u) = f u * x
    rw [map_smul,smul_eq_mul,mul_comm]
  rw [e,map_smul,LinearMap.trace_id,Module.finrank_self,Nat.cast_one,smul_eq_mul,mul_one]
theorem record_sum (s : Finset I) (f : I → E →L[K] K) (u : I → E) :
    Records (∑ i ∈ s, (f i).smulRight (u i)) (∑ i ∈ s, f i (u i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    exact Records.via (W:=K) 0 0 (fun _ => rfl) (by simp)
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact record_add (record_single _ _) ih
theorem elementary_sum (s : Finset I) (f : I → E →L[K] K) (u : I → E) :
    Elementary (∑ i ∈ s, (f i).smulRight (u i)) := by
  let e := (Fintype.equivFin s).symm
  refine ⟨_,fun i => u (e i),fun i => f (e i),?_⟩
  rw [← sum_attach]
  exact (e.sum_comp (fun x : s => (f x).smulRight (u x))).symm
end R44
end
end

-- Truncation
section
noncomputable section
namespace R44
open Finset Filter Topology R42
variable {K I J : Type} [NontriviallyNormedField K]
def truncate (T : Op K I) (s : Finset I) : Op K I :=
  ∑ i ∈ s, ((atRow i).comp T).smulRight (point K i)
def diag (T : Op K I) (i : I) := T (point K i) i
variable {T S : Op K I} {s : Finset I} {C : ℝ}
theorem trunc_apply [DecidableEq I] (T : Op K I) (s : Finset I) (x : Box K I) (i : I) :
    truncate T s x i = if i ∈ s then T x i else 0 := by
  change atRow i (truncate T s x) = _
  rw [truncate,sum_apply,map_sum]
  simp only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,
    map_smul,smul_eq_mul,row_apply,point_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq]
theorem trunc_trace (T : Op K I) (s : Finset I) :
    Records (truncate T s) (∑ i ∈ s, diag T i) :=
  record_sum s (fun i => (atRow i).comp T) (point K)
def Tail (T : Op K I) :=
  ∀ ε : ℝ, 0 < ε → ∃ s : Finset I, ∀ i ∉ s, ∀ x : Box K I, ‖T x i‖ ≤ ε*‖x‖
theorem trunc_le (hc : 0 ≤ C) (b : ∀ i ∉ s, ∀ x : Box K I, ‖T x i‖ ≤ C*‖x‖) :
    ‖T-truncate T s‖ ≤ C := by
  classical
  apply op_bound hc
  intro x i
  change ‖T x i-truncate T s x i‖ ≤ _
  rw [trunc_apply]
  split
  · rw [sub_self,norm_zero]
    positivity
  next h => rw [sub_zero];exact b i h x
theorem Tail.approx (h : Tail T) : Approx T := by
  intro ε e
  obtain ⟨s,b⟩ := h (ε/2) (by positivity)
  exact ⟨truncate T s,elementary_sum s (fun i => (atRow i).comp T) (point K),
    (trunc_le (by positivity) b).trans_lt (half_lt_self e)⟩
theorem Tail.traced (h : Tail T) (v : ∀ i ∉ s, diag T i = 0) :
    Traced T (∑ i ∈ s, diag T i) := by
  classical
  choose r b using fun n : ℕ => h ((2:ℝ)⁻¹ ^ n) (by positivity)
  let t (n : ℕ) := s ∪ r n
  refine ⟨fun n => truncate T (t n),fun _ => ∑ i ∈ s, diag T i,
    ?_,tendsto_const_nhds,fun n => ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (2:ℝ)⁻¹ by positivity)
        (inv_lt_one_of_one_lt₀ one_lt_two))
    intro n
    rw [norm_sub_rev]
    apply trunc_le (by positivity)
    exact fun i hi => b n i (fun y => hi (mem_union_right _ y))
  have e : ∑ i ∈ s, diag T i = ∑ i ∈ t n, diag T i :=
    sum_subset subset_union_left fun i _ hi => v i hi
  rw [e]
  exact trunc_trace T _
end R44
end
end

-- Tight
section
noncomputable section
namespace R44
open Finset Filter Topology R42
variable {K I J : Type} [NontriviallyNormedField K]
variable {T S : Op K I}
def Tight (T : Op K I) :=
  ∀ ε : ℝ, 0 < ε → ∃ s : Finset I, ∀ (x : Box K I) (i : I),
    (i ∈ s → ∀ j ∈ s, x j = 0) → ‖T x i‖ ≤ ε*‖x‖
theorem Tight.outer (h : Tight T) : Tail T := by
  intro ε e
  obtain ⟨s,b⟩ := h ε e
  exact ⟨s,fun i hi x => b x i (fun l => False.elim (hi l))⟩
theorem Tight.inner (h : Tight T) {ε : ℝ} (e : 0 < ε) :
    ∃ s : Finset I, ∀ x : Box K I, (∀ j ∈ s, x j = 0) → ‖T x‖ ≤ ε*‖x‖ := by
  obtain ⟨s,b⟩ := h ε e
  exact ⟨s,fun x y => supremum (by positivity) (fun i => b x i (fun _ => y))⟩
theorem Tail.comp (h : Tail T) (S : Op K I) : Tail (T*S) := by
  intro ε e
  obtain ⟨s,b⟩ := h (ε/(‖S‖+1)) (by positivity)
  refine ⟨s,fun i hi x => (b i hi (S x)).trans ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc,mul_comm ‖x‖]
  exact mul_le_mul_of_nonneg_left ((S.le_opNorm _).trans
    (by rw [add_mul,one_mul];exact le_add_of_nonneg_right (norm_nonneg _))) e.le
theorem Tail.pow (h : Tail T) {m : ℕ} (hm : 0 < m) : Tail (T^m) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [pow_succ']
  exact h.comp _
theorem Tight.zero : Tight (0:Op K I) := by
  intro ε e
  exact ⟨∅,fun x i _ => by change ‖(0:K)‖ ≤ _;rw [norm_zero];positivity⟩
variable [IsUltrametricDist K]
theorem Tight.add (h : Tight T) (g : Tight S) : Tight (T+S) := by
  classical
  intro ε e
  obtain ⟨s,b⟩ := h ε e
  obtain ⟨t,c⟩ := g ε e
  refine ⟨s∪t,fun x i z => ?_⟩
  exact (IsUltrametricDist.norm_add_le_max (T x i) (S x i)).trans (max_le
    (b _ _ fun u j v => z (mem_union_left _ u) j (mem_union_left _ v))
    (c _ _ fun u j v => z (mem_union_right _ u) j (mem_union_right _ v)))
theorem Tight.sum (s : Finset J) (F : J → Op K I) (e : ∀ j ∈ s, Tight (F j)) :
    Tight (∑ j ∈ s, F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact Tight.zero
  | @insert j s hj ih =>
    rw [sum_insert hj]
    exact (e _ (mem_insert_self _ _)).add (ih fun _ g => e _ (mem_insert_of_mem g))
theorem Tight.limit {A : ℕ → Op K I} (h : ∀ n, Tight (A n))
    (v : Tendsto A atTop (𝓝 T)) : Tight T := by
  intro ε e
  obtain ⟨n,hn⟩ := (v.eventually (Metric.ball_mem_nhds _ e)).exists
  rw [dist_comm,dist_eq_norm] at hn
  obtain ⟨s,b⟩ := h n ε e
  refine ⟨s,fun x i c => ?_⟩
  have u := (at_most ((T-A n) x) i).trans (((T-A n).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hn.le (norm_nonneg x)))
  have y := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le u (b x i c))
  change ‖T x i-A n x i+A n x i‖ ≤ _ at y
  rwa [sub_add_cancel] at y
end R44
end
end

-- WeightedBox
section
noncomputable section
namespace R44
open Finset Filter Topology R42
variable {K I J : Type} [NontriviallyNormedField K]
structure Weight (K I : Type) [NontriviallyNormedField K] where
  val : I → K
  nz : ∀ i, val i ≠ 0
namespace Weight
variable (U : Weight K I) (V : Weight K J)
def get (x : Box K I) (i : I) := U.val i * x i
def read (i : I) : Box K I →L[K] K := U.val i • atRow i
theorem positive (i : I) : 0 < ‖U.val i‖ := norm_pos_iff.mpr (U.nz i)
theorem read_apply (i : I) (x : Box K I) : U.read i x = U.get x i := rfl
theorem size (x : Box K I) (i : I) : ‖U.get x i‖ ≤ ‖U.val i‖*‖x‖ := by
  rw [get,norm_mul]
  exact mul_le_mul_of_nonneg_left (at_most x i) (norm_nonneg _)
theorem ext {x y : Box K I} (h : ∀ i, U.get x i=U.get y i) : x=y :=
  box_ext fun i => mul_left_cancel₀ (U.nz i) (h i)
theorem vanishes {x : Box K I} : U.get x=0 ↔ x=0 := by
  constructor
  · intro h
    apply U.ext
    intro i
    rw [h]
    change (0:K)=U.val i * 0
    rw [mul_zero]
  rintro rfl
  funext i
  exact mul_zero _
theorem scale_le {A : ℝ} {i : I} {x : Box K I} :
    ‖x i‖ ≤ A ↔ ‖U.get x i‖ ≤ ‖U.val i‖*A := by
  rw [get,norm_mul,mul_le_mul_iff_right₀ (U.positive _)]
def build (x : I → K) {B : ℝ} (h : ∀ i, ‖x i‖ ≤ ‖U.val i‖*B) : Box K I :=
  pack (fun i => x i / U.val i) (A:=B) fun i => by
    rw [norm_div,div_le_iff₀' (U.positive _)]
    exact h i
theorem build_get (x : I → K) {B : ℝ} (h : ∀ i, ‖x i‖ ≤ ‖U.val i‖*B) :
    U.get (U.build x h) = x := by
  funext i
  exact mul_div_cancel₀ _ (U.nz i)
theorem get_add (x y : Box K I) (i : I) : U.get (x+y) i = U.get x i + U.get y i :=
  map_add (U.read i) x y
theorem get_smul (x : Box K I) (c : K) (i : I) : U.get (c • x) i = c * U.get x i :=
  map_smul (U.read i) c x
theorem get_zero (i : I) : U.get 0 i = 0 := map_zero (U.read i)
theorem bounded {A : ℝ} (b : 0 ≤ A) (u : I → (J → K) →ₗ[K] K)
    (e : ∀ (x : Box K J) i, ‖u i (V.get x)‖ ≤ ‖U.val i‖*(A*‖x‖)) :
    ∃ L : Box K J →L[K] Box K I, ‖L‖ ≤ A ∧
      ∀ x i, U.get (L x) i = u i (V.get x) := by
  let m (x : Box K J) := U.build (fun i => u i (V.get x)) (e x)
  have k (x : Box K J) : U.get (m x) = fun i => u i (V.get x) := U.build_get _ _
  let g : Box K J →ₗ[K] Box K I :=
    { toFun := m
      map_add' := by
        intro x y
        apply U.ext
        intro i
        rw [get_add,k,k,k]
        have h : V.get (x+y) = V.get x+V.get y := funext fun j => map_add (V.read j) x y
        simp only [h,map_add]
      map_smul' := by
        intro c x
        apply U.ext
        intro i
        rw [RingHom.id_apply,get_smul,k,k]
        have h : V.get (c • x) = c • V.get x := funext fun j => map_smul (V.read j) c x
        simp only [h,map_smul,smul_eq_mul] }
  have y (x : Box K J) (i : I) : ‖g x i‖ ≤ A*‖x‖ := by
    rw [U.scale_le]
    change ‖U.get (m x) i‖ ≤ _
    rw [k]
    exact e _ _
  exact ⟨g.mkContinuous A (fun x => supremum (by positivity) (y x)),
    op_bound b y,fun x i => congrFun (k x) i⟩
end Weight
end R44
end
end

-- Slot
section
noncomputable section
namespace R44
open Finset Filter Topology R42
variable {K I J : Type} [NontriviallyNormedField K]
structure Slot (I J : Type) where
  hit : I → J → Prop
  unique : ∀ {i j k}, hit i j → hit i k → j=k
namespace Slot
variable {H : Type} (A : Slot I J)
open Classical in
def row (i : I) : (J → K) →ₗ[K] K :=
  if e : ∃ j, A.hit i j then LinearMap.proj e.choose else 0
theorem get {i : I} {j : J} (h : A.hit i j) (x : J → K) :
    A.row i x=x j := by
  have e : ∃ k, A.hit i k := ⟨_,h⟩
  rw [row,dite_eq_left e,A.unique e.choose_spec h]
  rfl
theorem off {i : I} (h : ¬∃ j, A.hit i j) (x : J → K) : A.row i x=0 := by
  rw [row,dite_eq_right h,LinearMap.zero_apply]
theorem zero_if (i : I) (x : J → K) (h : ∀ j, A.hit i j → x j = 0) :
    A.row i x=0 := by
  by_cases e : ∃ j, A.hit i j
  · obtain ⟨j,hj⟩ := e
    rw [A.get hj,h _ hj]
  exact A.off e _
theorem compose (B : Slot J H) (C : Slot I H)
    (c : ∀ i k, C.hit i k ↔ ∃ j, A.hit i j ∧ B.hit j k)
    (i : I) (x : H → K) :
    A.row i (fun j => B.row j x) = C.row i x := by
  by_cases e : ∃ k, C.hit i k
  · obtain ⟨k,hk⟩ := e
    obtain ⟨j,hj,b⟩ := (c _ _).mp hk
    rw [A.get hj,C.get hk,B.get b]
  rw [C.off e]
  apply A.zero_if
  intro j hj
  exact B.off (fun ⟨k,hk⟩ => e ⟨k,(c _ _).mpr ⟨j,hj,hk⟩⟩) x
theorem size {U : Weight K I} {V : Weight K J} {a : I → K} {B : ℝ} (h : 0 ≤ B)
    (e : ∀ i j, A.hit i j → ‖a i‖*‖V.val j‖ ≤ ‖U.val i‖*B) (x : Box K J) (i : I) :
    ‖a i*A.row i (V.get x)‖ ≤ ‖U.val i‖*(B*‖x‖) := by
  by_cases c : ∃ j, A.hit i j
  · obtain ⟨j,hj⟩ := c
    rw [A.get hj,norm_mul]
    apply (mul_le_mul_of_nonneg_left (V.size x j) (norm_nonneg _)).trans
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (e _ _ hj) (norm_nonneg _)
  rw [A.off c,mul_zero,norm_zero]
  positivity
theorem realize {U : Weight K I} {V : Weight K J} {a : I → K} {B : ℝ} (h : 0 ≤ B)
    (e : ∀ i j, A.hit i j → ‖a i‖*‖V.val j‖ ≤ ‖U.val i‖*B) :
    ∃ T : Box K J →L[K] Box K I, ‖T‖ ≤ B ∧
      ∀ x i, U.get (T x) i = a i*A.row i (V.get x) :=
  U.bounded V h (fun i => a i • A.row i) (A.size h e)
end Slot
end R44
end
end

-- Moves
section
noncomputable section
namespace R44
open Finset Filter Topology R42
variable {K I J : Type} [NontriviallyNormedField K]
variable {T S : Op K I}
variable {U : Weight K I} {R : Slot I I} {c : K}
def Moves (U : Weight K I) (R : Slot I I) (c : K) (T : Op K I) :=
  ∀ x i, U.get (T x) i = c * R.row i (U.get x)
theorem Moves.hit (h : Moves U R c T) {i j : I} (e : R.hit i j) (x : Box K I) :
    U.get (T x) i = c*U.get x j := by rw [h,R.get e]
theorem Moves.off (h : Moves U R c T) {i : I} (e : ¬∃ j, R.hit i j) (x : Box K I) :
    U.get (T x) i = 0 := by rw [h,R.off e,mul_zero]
theorem Moves.bounded (h : Moves U R c T) {i j : I} (e : R.hit i j)
    {A : ℝ} (b : ‖c‖*‖U.val j‖ ≤ ‖U.val i‖*A) (x : Box K I) :
    ‖T x i‖ ≤ A*‖x‖ := by
  rw [U.scale_le,h.hit e,norm_mul]
  apply (mul_le_mul_of_nonneg_left (U.size x j) (norm_nonneg _)).trans
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right b (norm_nonneg _)
theorem Moves.tight (h : Moves U R c T)
    (v : ∀ ε : ℝ, 0 < ε → ∃ s : Finset I, ∀ i j, R.hit i j →
      (i ∈ s ∧ j ∈ s) ∨ ‖c‖*‖U.val j‖ ≤ ‖U.val i‖*ε) :
    Tight T := by
  intro ε e
  obtain ⟨s,b⟩ := v ε e
  refine ⟨s,fun x i y => ?_⟩
  by_cases m : ∃ j, R.hit i j
  · obtain ⟨j,hj⟩ := m
    rcases b i j hj with a|l
    · rw [U.scale_le,h.hit hj,Weight.get,y a.1 _ a.2,mul_zero,mul_zero,norm_zero]
      positivity
    exact h.bounded hj l x
  rw [U.scale_le,h.off m,norm_zero]
  positivity
theorem Moves.mul (h : Moves U R c T) {Q : Slot I I} {b : K} (k : Moves U Q b S)
    {P : Slot I I} (e : ∀ i j, P.hit i j ↔ ∃ v, R.hit i v ∧ Q.hit v j) :
    Moves U P (c*b) (T*S) := by
  intro x i
  rw [mul_apply_eq_comp,h,← R.compose Q P e]
  have y : U.get (S x) = b • (fun j => Q.row j (U.get x)) := funext (k x)
  rw [y,map_smul,smul_eq_mul,mul_assoc]
theorem Moves.diag [DecidablePred (fun i => R.hit i i)] (h : Moves U R c T) (i : I) :
    R44.diag T i=if R.hit i i then c else 0 := by
  classical
  apply mul_left_cancel₀ (U.nz i)
  change U.get _ _ = _
  split
  next e =>
    rw [h.hit e,Weight.get,point_apply,ite_eq_left rfl,mul_one,mul_comm]
  next e =>
    rw [h,R.zero_if,mul_zero,mul_zero]
    intro j hj
    have ne : j ≠ i := by rintro rfl;exact e hj
    rw [Weight.get,point_apply,ite_eq_right ne,mul_zero]
end R44
end
end

-- Slope
section
noncomputable section
namespace R44
open Finset Filter Topology R42
variable {K I J : Type} [NontriviallyNormedField K]
def Proper (w : I → ℕ) := ∀ n : ℕ, ∃ s : Finset I, ∀ i, w i ≤ n → i ∈ s
structure Slope (K I : Type) [NontriviallyNormedField K] where
  U : Weight K I
  degree : I → ℕ
  rate : ℝ
  big : 1 < rate
  norm : ∀ i, ‖U.val i‖ = rate ^ degree i
  finite : Proper degree
namespace Slope
def powers (w : I → ℕ) (h : Proper w) (a : K) (e : 1 < ‖a‖) : Slope K I where
  U := ⟨fun i => a ^ w i,fun _ => pow_ne_zero _ (norm_pos_iff.mp (zero_lt_one.trans e))⟩
  degree := w
  rate := ‖a‖
  big := e
  norm := fun _ => norm_pow _ _
  finite := h
variable (S : Slope K I) {R : Slot I I} {c : K} {n : ℕ}
theorem pos : 0 < S.rate := zero_lt_one.trans S.big
theorem shift_le (b : ‖c‖*S.rate^(2*n) ≤ 1)
    {i j : I} {m : ℕ} (e : S.degree j+m ≤ S.degree i+2*n) :
    ‖c‖*‖S.U.val j‖ ≤ ‖S.U.val i‖*(S.rate⁻¹)^m := by
  rw [S.norm,S.norm,inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos S.pos _),mul_assoc,← pow_add]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ S.big.le e) (norm_nonneg _)).trans
  rw [add_comm (S.degree i),pow_add,← mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg S.pos.le _) b
theorem exists_move (R : Slot I I) (b : ‖c‖*S.rate^(2*n) ≤ 1)
    (h : ∀ i j, R.hit i j → 2*S.degree j ≤ S.degree i+2*n) :
    ∃ T : Op K I, Moves S.U R c T ∧ Tight T ∧ ‖T‖ ≤ (S.rate⁻¹)^n := by
  have p := S.pos
  have f (i j : I) (e : R.hit i j) : S.degree j+n ≤ S.degree i+2*n := by
    have := h _ _ e
    omega
  obtain ⟨T,u,g⟩ := R.realize (U:=S.U) (V:=S.U) (a:=fun _ => c)
    (B:=(S.rate⁻¹)^n) (by positivity) (fun i j e => S.shift_le b (f _ _ e))
  change Moves S.U R c T at g
  refine ⟨T,g,g.tight ?_,u⟩
  intro ε he
  obtain ⟨m,hm⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr p.le)
    (inv_lt_one_of_one_lt₀ S.big) |>.eventually (gt_mem_nhds he)).exists
  obtain ⟨s,k⟩ := S.finite (2*m)
  refine ⟨s,fun i j e => ?_⟩
  by_cases y : S.degree j+m ≤ S.degree i+2*n
  · exact Or.inr ((S.shift_le b y).trans (mul_le_mul_of_nonneg_left hm.le (norm_nonneg _)))
  have := h _ _ e
  exact Or.inl ⟨k _ (by omega),k _ (by omega)⟩
end Slope
end R44
end
end
