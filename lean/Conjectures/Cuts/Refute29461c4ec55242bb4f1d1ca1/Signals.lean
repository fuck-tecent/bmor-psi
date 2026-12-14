import Conjectures.Cuts.Refute29461c4ec55242bb4f1d1ca1.Packet

/-! Adapted from github.com/GitDrippin/Erdos773 (Apache License 2.0, author Tyler Holland),
file Unconditional773/Signals.lean. Changes: module and visibility markers, diagnostic commands and
local irreducibility hints written with seal; modulo operators spaced; long files split. -/


/-! ## RecoveryTransform -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Recovery

/-! Finite ambiguity transforms. No identification of distinct integer translates. -/

variable {n : ℕ} {s : ℤ} {f : ℤ → ℂ}

def Supported (n : ℕ) (f : ℤ → ℂ) := ∀ x ∉ side n, f x = 0

def size (n : ℕ) (f : ℤ → ℂ) : ℝ := ∑ x ∈ side n, ‖f x‖^2

def freq (n : ℕ) (f : ℤ → ℂ) (z : ℂ) := ∑ x ∈ side n, f x*z^(-x)

def diff (f : ℤ → ℂ) (s x : ℤ) := f (x+s) * conj (f x)

def amb (n : ℕ) (f : ℤ → ℂ) (s : ℤ) (z : ℂ) := freq n (diff f s) z

def period (n : ℕ) := 10000*n

theorem period_pos (hn : 0 < n) : 0 < period n := by unfold period; omega

theorem Supported.diff (hf : Supported n f) (s : ℤ) : Supported n (Recovery.diff f s) := by
  intro x hx
  simp [Recovery.diff,hf x hx]

theorem shifted_sum {M : Type*} [AddCommMonoid M]
    {x : ℤ} (hx : x ∈ side n) (g : ℤ → M) (hg : ∀ y ∉ side n, g y = 0) :
    ∑ r ∈ side (2*n), g (x+r) = ∑ y ∈ side n, g y := by
  have he : (side n) ⊆ (side (2*n)).image (fun r => x+r) := by
    intro y hy
    have := mem_Icc.mp hx
    have := mem_Icc.mp hy
    exact mem_image.mpr ⟨y-x,mem_Icc.mpr (by omega),by omega⟩
  rw [← sum_image (f:=g) (g:=fun r => x+r) (fun _ _ _ _ he => add_left_cancel he)]
  exact (sum_subset he fun y _ hy => hg y hy).symm

theorem unaliased (hn : 0 < n) (hs : s ∈ side (2000*n)) {x y : ℤ}
    (hx : x ∈ side n) (hy : y ∈ side n) :
    (period n:ℤ) ∣ s + (-y - -x) ↔ y=x+s := by
  constructor
  · intro h
    have := mem_Icc.mp hx
    have := mem_Icc.mp hy
    have := mem_Icc.mp hs
    by_contra hne
    have h' := Int.le_of_dvd (abs_pos.mpr (show s + (-y - -x) ≠ 0 by omega))
      ((dvd_abs _ _).mpr h)
    have hlt : |s+(-y - -x)| < (period n:ℤ) := abs_lt.mpr (by unfold period; omega)
    exact hlt.not_ge h'
  · intro h
    rw [show s + (-y - -x) = 0 by omega]
    exact dvd_zero _

theorem coeff_sq (hn : 0 < n) (hf : Supported n f) (hs : s ∈ side (2000*n)) :
    ∑ z ∈ grid (period n), z^s * ((‖freq n f z‖^2:ℝ):ℂ) =
      (period n:ℂ) * ∑ x ∈ side n, diff f s x := by
  have m := period_pos hn
  have he (z : ℂ) (hz : z ∈ grid (period n)) :
      z^s * ((‖freq n f z‖^2:ℝ):ℂ) =
      ∑ x ∈ side n, ∑ y ∈ side n, (f y * conj (f x)) * z^(s+(-y - -x)) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,freq,map_sum,mul_sum,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [map_mul,zpow_add₀ (grid_ne m hz),Packet.shift_prod (grid_unit m hz)]
    ring
  rw [sum_congr rfl he,sum_comm,mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  have hh (y : ℤ) (hy : y ∈ side n) :
      ∑ z ∈ grid (period n), (f y * conj (f x)) * z^(s+(-y - -x)) =
      if y = x+s then (period n:ℂ) * diff f s x else 0 := by
    rw [← mul_sum,grid_ortho m]
    simp only [unaliased hn hs hx hy]
    split
    · rename_i h
      rw [h,diff,mul_comm]
    · rw [mul_zero]
  rw [sum_congr rfl hh,sum_ite_eq']
  split
  · rfl
  · rename_i h
    simp [diff,hf _ h]

theorem parseval (hn : 0 < n) (hf : Supported n f) :
    ∑ z ∈ grid (period n), ‖freq n f z‖^2 = (period n:ℝ)*size n f := by
  have h := coeff_sq hn hf (s:=0) (mem_Icc.mpr (by omega))
  apply Complex.ofReal_injective
  simp only [zpow_zero,one_mul,diff,add_zero,Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
  simp only [size,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_natCast,h]


def turn (z : ℂ) := z.arg / (2*Real.pi)

theorem phase_turn {z : ℂ} (hz : ‖z‖ = 1) : phase (turn z) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz,Complex.ofReal_one,one_mul] at h
  unfold phase turn
  refine Eq.trans ?_ h
  congr 1
  push_cast
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem phase_pow (u : ℝ) (a : ℤ) : phase u ^ a = phase (a*u) := by
  unfold phase
  rw [← Complex.exp_int_mul,Complex.ofReal_mul,Complex.ofReal_intCast]
  simp only [mul_assoc]

theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_ne (x : ℝ) : phase x ≠ 0 := Complex.exp_ne_zero _

end IndependentPowerAudit.Recovery

end

end

/-! ## RecoverySignal -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Recovery

/-! Integer signals and real quadratic tests. -/

open scoped RealInnerProductSpace

variable {n : ℕ} {a : Vec n} {f : ℤ → ℂ}

def signal (a : Vec n) (x : ℤ) : ℂ := (value a x:ℂ)

def twist (f : ℤ → ℂ) (ω : ℝ) (x : ℤ) := f x * phase (-ω*(x:ℝ)^2/2)

theorem signal_supp (a : Vec n) : Supported n (signal a) := by
  intro x hx
  have he : ¬(x > 0 ∧ x ≤ (n:ℤ)) := fun h => hx (mem_Icc.mpr (by omega))
  simp [signal,value,he]

theorem signal_bound {L : ℝ} (hl : 0 ≤ L) (hb : Bounded a L) (x : ℤ) :
    ‖signal a x‖ ≤ L := by
  rw [signal,Complex.norm_real,Real.norm_eq_abs,value]
  split
  · exact hb _
  · simpa using hl

theorem sum_signal {M : Type*} [AddCommMonoid M] (a : Vec n) (g : ℤ → ℂ → M)
    (hg : ∀ x, g x 0 = 0) :
    ∑ x ∈ side n, g x (signal a x) = ∑ i : Fin n, g (root i) (a i) := by
  have hj : Function.Injective (root (N:=n)) := by
    intro i j h
    unfold root at h
    exact Fin.ext (by omega)
  have hs : univ.image (root (N:=n)) ⊆ side n := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    unfold root
    exact mem_Icc.mpr (by omega)
  rw [← sum_subset hs (f:=fun x => g x (signal a x)) (by
    intro x _ hx
    have h : ¬(x > 0 ∧ x ≤ (n:ℤ)) := by
      intro h
      apply hx
      exact mem_image.mpr ⟨⟨x.toNat-1,by omega⟩,mem_univ _,by unfold root; simp; omega⟩
    simp [signal,value,h,hg]),sum_image hj.injOn]
  apply sum_congr rfl
  intro i _
  have he : value a (root i) = a i := by
    rw [value,dite_eq_left (by unfold root; omega)]
    exact congrArg a (Fin.ext (by unfold root; simp))
  rw [signal,he]

theorem signal_size (ha : Small a) : size n (signal a) ≤ n := by
  unfold size
  rw [sum_signal a (fun _ z => ‖z‖^2) (by simp)]
  rw [Small,EuclideanSpace.norm_sq_eq] at ha
  simpa using ha

theorem size_twist (n : ℕ) (f : ℤ → ℂ) (ω : ℝ) : size n (twist f ω) = size n f := by
  simp [size,twist,phase_norm]

theorem Supported.twist (hf : Supported n f) (ω : ℝ) : Supported n (Recovery.twist f ω) := by
  intro x hx
  simp [Recovery.twist,hf x hx]

theorem untwist (n : ℕ) (f : ℤ → ℂ) (s : ℤ) (ω ρ : ℝ) :
    ‖amb n f s (phase (ω*s+ρ))‖ = ‖amb n (twist f ω) s (phase ρ)‖ := by
  have he : amb n (twist f ω) s (phase ρ) =
      amb n f s (phase (ω*s+ρ)) * phase (-ω*(s:ℝ)^2/2) := by
    rw [amb,amb,freq,freq,sum_mul]
    apply sum_congr rfl
    intro x _
    simp only [diff,twist,map_mul,← phase_neg,phase_pow]
    rw [show (f (x+s)*_)*(conj (f x)*_)*_ =
      (f (x+s)*conj (f x)) * (phase (-ω*((x+s:ℤ):ℝ)^2/2) *
      phase (-(-ω*(x:ℝ)^2/2)) * phase (((-x:ℤ):ℝ)*ρ)) by ring]
    rw [← phase_add,← phase_add,mul_assoc (f (x+s)*conj (f x)),← phase_add]
    congr 2
    push_cast
    ring
  rw [he,norm_mul,phase_norm,mul_one]

theorem bias_wave (a : Vec n) (ω : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ p q c : ℝ, ‖freq n (twist (signal a) ω) z‖ = ⟪a, wave n p q c⟫ := by
  let u := freq n (twist (signal a) ω) z
  let c := -u.arg
  have he : u * Complex.exp ((c:ℂ) * Complex.I) = (‖u‖:ℂ) := by
    calc
      _ = (‖u‖:ℂ) * Complex.exp ((u.arg:ℂ)*Complex.I) *
          Complex.exp ((c:ℂ) * Complex.I) := by rw [Complex.norm_mul_exp_arg_mul_I]
      _ = _ := by rw [mul_assoc,← Complex.exp_add]; simp [c]
  refine ⟨-ω*Real.pi,-z.arg,c,?_⟩
  change ‖u‖ = _
  rw [← Complex.ofReal_re ‖u‖,← he]
  unfold u freq twist
  rw [sum_signal a (fun x w => w * phase (-ω*(x:ℝ)^2/2) * z^(-x)) (by simp),
    sum_mul,Complex.re_sum,PiLp.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  have hh := Complex.norm_mul_exp_arg_mul_I z
  rw [hz,Complex.ofReal_one,one_mul] at hh
  have hp : phase (-ω*(root i:ℝ)^2/2) * z^(-root i) * Complex.exp ((c:ℂ)*Complex.I) =
      Complex.exp (((-ω*Real.pi*((i.val:ℝ)+1)^2 + -z.arg*((i.val:ℝ)+1) + c:ℝ):ℂ)*Complex.I) := by
    conv_lhs => arg 1; arg 2; rw [← hh,← Complex.exp_int_mul]
    rw [phase,← Complex.exp_add,← Complex.exp_add]
    unfold root
    push_cast
    congr 1
    ring
  rw [mul_assoc,mul_assoc,← mul_assoc (phase _),hp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.exp_ofReal_mul_I_re,Real.inner_apply]
  simp [wave]


end IndependentPowerAudit.Recovery

end

end

/-! ## RecoveryGram -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Recovery

/-! Common tests produce many pairs with several simultaneous large correlations. -/

variable {ι X : Type}

def dot (s : Finset X) (u v : X → ℂ) := ∑ x ∈ s, u x * conj (v x)

theorem dot_self (s : Finset X) (v : X → ℂ) :
    dot s v v = ((∑ x ∈ s, ‖v x‖^2:ℝ):ℂ) := by
  simp only [dot,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_sum]

theorem norm_dot_self (s : Finset X) (v : X → ℂ) :
    ‖dot s v v‖ = ∑ x ∈ s, ‖v x‖^2 := by
  rw [dot_self,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

theorem dot_cs (s : Finset X) (u v : X → ℂ) :
    ‖dot s u v‖^2 ≤ ‖dot s u u‖ * ‖dot s v v‖ := by
  rw [norm_dot_self,norm_dot_self,dot]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans ?_
  simp only [norm_mul,Complex.norm_conj]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem dot_left (s : Finset X) (I : Finset ι) (u : ι → X → ℂ) (v : X → ℂ)
    (c : ι → ℂ) :
    dot s (fun x => ∑ i ∈ I, c i*u i x) v = ∑ i ∈ I, c i*dot s (u i) v := by
  simp only [dot,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem dot_right (s : Finset X) (I : Finset ι) (u : X → ℂ) (v : ι → X → ℂ)
    (c : ι → ℂ) :
    dot s u (fun x => ∑ i ∈ I, c i*v i x) = ∑ i ∈ I, conj (c i)*dot s u (v i) := by
  simp only [dot,map_sum,map_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring

theorem align_value (z : ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧ c*z = (‖z‖:ℂ) := by
  let c := Complex.exp (-(z.arg:ℂ)*Complex.I)
  have hc : ‖c‖ = 1 := by simp [c,Complex.norm_exp]
  refine ⟨c,hc,?_⟩
  calc
    _ = c*((‖z‖:ℂ)*Complex.exp ((z.arg:ℂ)*Complex.I)) := by rw [Complex.norm_mul_exp_arg_mul_I]
    _ = _ := by rw [mul_left_comm]; simp [c,← Complex.exp_add]

theorem gram_lower (s : Finset X) (I : Finset ι) (u : ι → X → ℂ) (v : X → ℂ) :
    (∑ i ∈ I, ‖dot s (u i) v‖)^2 ≤ (∑ p ∈ I ×ˢ I, ‖dot s (u p.1) (u p.2)‖)*‖dot s v v‖ := by
  choose c hc he using fun i => align_value (dot s (u i) v)
  let w := fun x => ∑ i ∈ I, c i*u i x
  have h1 : ‖dot s w v‖ = ∑ i ∈ I, ‖dot s (u i) v‖ := by
    unfold w
    rw [dot_left]
    simp_rw [he]
    rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [← h1]
  refine (dot_cs s w v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  unfold w
  rw [dot_left,sum_product]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul,hc,one_mul,dot_right]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul,Complex.norm_conj,hc,one_mul]

structure Test (ι : Type) where
  X : Type
  s : Finset X
  u : ι → X → ℂ
  v : X → ℂ

namespace Test

def response (A : Test ι) (i : ι) := ‖dot A.s (A.u i) A.v‖
def cross (A : Test ι) (i j : ι) := ‖dot A.s (A.u i) (A.u j)‖
def mass (A : Test ι) := ‖dot A.s A.v A.v‖

def prod (A B : Test ι) : Test ι where
  X := A.X × B.X
  s := A.s ×ˢ B.s
  u i x := A.u i x.1 * B.u i x.2
  v x := A.v x.1 * B.v x.2

theorem dot_prod {Y : Type} (s : Finset X) (t : Finset Y) (u v : X → ℂ) (w z : Y → ℂ) :
    dot (s ×ˢ t) (fun x => u x.1 * w x.2) (fun x => v x.1 * z x.2) =
      dot s u v * dot t w z := by
  rw [dot,dot,dot,sum_product,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [map_mul]; ring

theorem response_prod (A B : Test ι) (i : ι) :
    (A.prod B).response i = A.response i * B.response i := by
  simp only [response,prod,dot_prod,norm_mul]

theorem cross_prod (A B : Test ι) (i j : ι) :
    (A.prod B).cross i j = A.cross i j * B.cross i j := by
  simp only [cross,prod,dot_prod,norm_mul]

theorem mass_prod (A B : Test ι) : (A.prod B).mass = A.mass*B.mass := by
  simp only [mass,prod,dot_prod,norm_mul]

theorem lower (I : Finset ι) (A : Test ι) :
    (∑ i ∈ I, A.response i)^2 ≤ (∑ p ∈ I ×ˢ I, A.cross p.1 p.2)*A.mass :=
  gram_lower _ _ _ _

end Test



namespace Test

open Classical

variable {I : Finset ι} {Y N : ℝ}

theorem average_arith {A B X : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hn : 0 < N) (hy : 20000 ≤ Y)
    (hl : (A*(N/Y)^4)^2 ≤ X*(5*N)^4)
    (hu : X ≤ A^2*(N^4/Y^10) + B*(5*N)^4) :
    A^2 ≤ Y^10*B := by
  have hy' : 0 < Y := by linarith
  have hq : 400000 ≤ Y^2 := by nlinarith only [hy]
  have he := hl.trans (mul_le_mul_of_nonneg_right hu (by positivity))
  field_simp at he
  linarith only [he,mul_le_mul_of_nonneg_right hq (sq_nonneg A),
    mul_nonneg (show 0 ≤ Y^10 by positivity) hb,sq_nonneg A]

theorem plentiful (A : Test ι) (hn : 0 < N) (hy : 20000 ≤ Y)
    (hm : A.mass ≤ (5*N)^4) (hr : ∀ i ∈ I, (N/Y)^4 ≤ A.response i)
    (hu : ∀ i ∈ I, ∀ j ∈ I, A.cross i j ≤ (5*N)^4) :
    ∃ J ⊆ I ×ˢ I, (I.card:ℝ)^2 ≤ Y^10*J.card ∧
      ∀ p ∈ J, N^4/Y^10 ≤ A.cross p.1 p.2 := by
  let P := fun p : ι × ι => N^4/Y^10 ≤ A.cross p.1 p.2
  let J := (I ×ˢ I).filter P
  refine ⟨J,filter_subset _ _,?_,fun p hp => (mem_filter.mp hp).2⟩
  have h1 := sum_le_sum hr
  rw [sum_const,nsmul_eq_mul] at h1
  have hl := (pow_le_pow_left₀ (by positivity) h1 2).trans (lower I A)
  have h2 := hl.trans (mul_le_mul_of_nonneg_left hm
    (sum_nonneg fun _ _ => norm_nonneg _))
  refine average_arith (by positivity) (by positivity) hn hy h2 ?_
  have he (p : ι × ι) (hp : p ∈ I ×ˢ I) :
      A.cross p.1 p.2 ≤ N^4/Y^10 + if P p then (5*N)^4 else 0 := by
    split
    · obtain ⟨hi,hj⟩ := mem_product.mp hp
      exact le_add_of_nonneg_of_le (by positivity) (hu _ hi _ hj)
    · rename_i h
      rw [add_zero]
      exact le_of_not_ge h
  have hh := sum_le_sum he
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    card_product,Nat.cast_mul,← sq] at hh
  exact hh

end Test


end IndependentPowerAudit.Recovery

end

end

/-! ## RecoveryBias -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Recovery

/-! The last Parseval step in Q8 for ordinary quadratic waves. -/

open scoped RealInnerProductSpace
variable {n : ℕ} {a : Vec n} {f : ℤ → ℂ} {z : ℂ}

theorem amb_supp (hf : Supported n f) (z : ℂ) :
    Supported (2*n) (fun s => amb n f s z) := by
  intro s hs
  change amb n f s z = 0
  unfold amb freq
  refine sum_eq_zero fun x hx => ?_
  have hout : x+s ∉ side n := by
    have := mem_Icc.mp hx
    intro hh
    have := mem_Icc.mp hh
    exact hs (mem_Icc.mpr (by omega))
  simp [diff,hf _ hout]

theorem amb_product (hf : Supported n f) (w : ℂ) (hz : ‖z‖ = 1) :
    freq (2*n) (fun s => amb n f s w) z =
      freq n f z * conj (freq (2*n) (fun x => f x * conj (w^(-x))) z) := by
  have hs : side n ⊆ side (2*n) := by
    intro x hx
    have := mem_Icc.mp hx
    exact mem_Icc.mpr (by omega)
  rw [freq,freq,freq,← sum_subset hs (f:=fun x => f x*conj (w^(-x))*z^(-x))
    (by intro x _ hx; simp [hf x hx]),map_sum,mul_sum]
  simp_rw [amb,freq,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [← shifted_sum hx (fun y => f y * z^(-y) * conj (f x * conj (w^(-x)) * z^(-x)))
    (by intro y hy; simp [hf y hy])]
  refine sum_congr rfl fun r _ => ?_
  rw [diff,map_mul,map_mul,starRingEnd_self_apply,
    show -r = -(x+r) - -x by omega,Packet.shift_prod hz]
  ring

theorem energy_le (hn : 0 < n) (hf : Supported n f) (hb : size n f ≤ n)
    {B : ℝ} (h : ∀ z : ℂ, ‖z‖ = 1 → ‖freq n f z‖ ≤ B) (hz : ‖z‖ = 1) :
    ∑ s ∈ side (2*n), ‖amb n f s z‖^2 ≤ B^2*n := by
  let g := fun x => f x * conj (z^(-x))
  have h2 : 0 < 2*n := by omega
  have hs : side n ⊆ side (2*n) := by
    intro x hx
    have := mem_Icc.mp hx
    exact mem_Icc.mpr (by omega)
  have hg : Supported (2*n) g := by
    intro x hx
    simp [g,hf x (fun h' => hx (hs h'))]
  have he : size (2*n) g = size n f := by
    rw [size,size,← sum_subset hs (f:=fun x => ‖g x‖^2) (by intro x _ hx; simp [g,hf x hx])]
    simp [g,norm_mul,norm_zpow,hz]
  have hm := period_pos h2
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm : (0:ℝ) < period (2*n))
  rw [← show size (2*n) (fun s => amb n f s z) =
    ∑ s ∈ side (2*n), ‖amb n f s z‖^2 from rfl,← parseval h2 (amb_supp hf z)]
  calc
    _ ≤ ∑ u ∈ grid (period (2*n)), B^2 * ‖freq (2*n) g u‖^2 := by
      refine sum_le_sum fun u hu => ?_
      have h1 := grid_unit hm hu
      rw [amb_product hf z h1,norm_mul,Complex.norm_conj,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h _ h1) _) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum,parseval h2 hg,he,mul_left_comm]
      gcongr

theorem linear_energy_le (hn : 0 < n) (ha : Small a) {B : ℝ}
    (h : ∀ p q c, ⟪a,wave n p q c⟫ ≤ B) (ω ρ : ℝ) :
    ∑ s ∈ side (2*n), ‖amb n (signal a) s (phase (ω*s+ρ))‖^2 ≤ B^2*n := by
  simp_rw [untwist]
  refine energy_le hn ((signal_supp a).twist ω) (by rw [size_twist]; exact signal_size ha)
    (fun z hz => ?_) (phase_norm ρ)
  obtain ⟨p,q,c,he⟩ := bias_wave a ω hz
  rw [he]
  exact h p q c


end IndependentPowerAudit.Recovery

end

end

/-! ## RecoverySlot -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Recovery

/-! Encoding all four slots in a single padded integer interval. -/

variable {n : ℕ} {Y : ℝ} {a : Vec n} {f : ℤ → ℂ} {s t : ℤ} {z w : ℂ}

def Input (n : ℕ) (f : ℤ → ℂ) : Prop :=
  Supported (2*n) f ∧ size (2*n) f ≤ 5*n

theorem signal_amb (a : Vec n) (s : ℤ) (z : ℂ) :
    amb (2*n) (signal a) s z = amb n (signal a) s z := by
  have hs : side n ⊆ side (2*n) := by
    intro x hx
    have := mem_Icc.mp hx
    exact mem_Icc.mpr (by omega)
  exact (sum_subset hs (fun x _ hx => by simp [(signal_supp a).diff s x hx])).symm

theorem input_signal (ha : Small a) : Input n (signal a) := by
  have hs : side n ⊆ side (2*n) := by
    intro x hx
    have := mem_Icc.mp hx
    exact mem_Icc.mpr (by omega)
  refine ⟨fun x hx => signal_supp a x (fun h => hx (hs h)),?_⟩
  rw [size,← sum_subset hs (f:=fun x => ‖signal a x‖^2)
    (by intro x _ hx; simp [signal_supp a x hx])]
  exact (signal_size ha).trans (by linarith [Nat.cast_nonneg (α:=ℝ) n])

theorem input_real (hn : 0 < n) {w : ℤ → ℝ} (hw : ∀ x, |w x| ≤ 1)
    (hs : ∀ x ∉ side (2*n), w x = 0) : Input n (fun x => (w x:ℂ)) := by
  refine ⟨fun x hx => by simp [hs x hx],?_⟩
  have hh (x : ℤ) (_ : x ∈ side (2*n)) : ‖(w x:ℂ)‖^2 ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hw x) 2
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul,side_card]
  push_cast
  linarith only [show (1:ℝ) ≤ n by exact_mod_cast hn]

def pairAmp (n : ℕ) (f : ℤ → ℂ) (s t : ℤ) (z w : ℂ) :=
  ‖amb (2*n) f (s-t) (z/w)‖

def Hit (n : ℕ) (f : ℤ → ℂ) (Y : ℝ) (s : ℤ) (z : ℂ) : Prop :=
  s ∈ side (4*n) ∧ z ∈ grid (100*n) ∧ (n:ℝ)/Y ≤ ‖amb (2*n) f s z‖

theorem hit_of_amp (hn : 0 < n) (hy : 0 < Y) (hf : Input n f)
    (hz : z ∈ grid (100*n)) (hp : (n:ℝ)/Y ≤ ‖amb (2*n) f s z‖) :
    Hit n f Y s z := by
  refine ⟨?_,hz,hp⟩
  by_contra hh
  have he := amb_supp hf.1 z s (by rw [show 2*(2*n) = 4*n by omega]; exact hh)
  simp only [he,norm_zero] at hp
  exact (by positivity : 0 < (n:ℝ)/Y).not_ge hp

theorem grid_ratio (hn : 0 < n) (hz : z ∈ grid (100*n)) (hw : w ∈ grid (100*n)) :
    z/w ∈ grid (100*n) := by
  have hm : 0 < 100*n := by omega
  rw [grid_mem hm,div_pow,(grid_mem hm).mp hz,(grid_mem hm).mp hw,div_one]

theorem near_of_chord {x : ℝ} (h : 4*|x-round x| ≤ 0) : NearZ x 0 :=
  ⟨round x,by linarith only [h]⟩

theorem turn_ratio (hn : 0 < n) (hz : z ∈ grid (100*n)) (hw : w ∈ grid (100*n)) :
    NearZ (turn z-turn w-turn (z/w)) 0 := by
  have hm : 0 < 100*n := by omega
  have he (x y : ℝ) : phase (x-y) = phase x / phase y := by
    rw [phase,phase,phase,Complex.ofReal_sub,sub_mul,Complex.exp_sub]
  have hp := phase_chord (turn z-turn w-turn (z/w))
  rw [he,he,phase_turn (grid_unit hm hz),phase_turn (grid_unit hm hw),
    phase_turn (grid_unit hm (grid_ratio hn hz hw)),div_self (grid_ne hm (grid_ratio hn hz hw)),
    sub_self,norm_zero] at hp
  exact near_of_chord hp

def atom (f : ℤ → ℂ) (s : ℤ) (z : ℂ) (x : ℤ) := f (x+s)*z^(-x)

theorem dot_atom (hf : Input n f) (ht : t ∈ side (4*n))
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖dot (side (6*n)) (atom f s z) (atom f t w)‖ = pairAmp n f s t z w := by
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have hq : z/w ≠ 0 := div_ne_zero hz0 hw0
  have he (x : ℤ) :
      atom f s z x * conj (atom f t w x) =
        diff f (s-t) (x+t) * (z/w)^(-(x+t)) * (z/w)^t := by
    rw [mul_assoc,← zpow_add₀ hq,show -(x+t)+t = -x by omega,
      atom,atom,diff,show x+t+(s-t)=x+s by omega,map_mul,div_zpow]
    have hu : 1 = w^(-x)*conj (w^(-x)) := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_zpow,hw]; simp
    have hc : conj (w^(-x)) = (w^(-x))⁻¹ := by
      exact eq_inv_of_mul_eq_one_right hu.symm
    rw [hc,div_eq_mul_inv]
    ring
  have hi : side (2*n) ⊆ (side (6*n)).image (fun x => x+t) := by
    intro y hy
    have := mem_Icc.mp hy
    have := mem_Icc.mp ht
    exact mem_image.mpr ⟨y-t,mem_Icc.mpr (by omega),by omega⟩
  rw [dot,sum_congr rfl (fun x _ => he x),← sum_mul,norm_mul,norm_zpow,norm_div,hz,hw,
    div_one,one_zpow,mul_one]
  rw [← sum_image (f:=fun y => diff f (s-t) y * (z/w)^(-y)) (g:=fun x => x+t)
    (fun _ _ _ _ he => add_right_cancel he)]
  exact congrArg (fun a : ℂ => ‖a‖)
    (sum_subset hi (fun y _ hy => by simp [hf.1.diff (s-t) y hy])).symm


end IndependentPowerAudit.Recovery

end

end

/-! ## RecoveryLists -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Recovery

/-! Global Parseval control of all four lists. -/

open Classical
variable {n : ℕ} {Y : ℝ} {f : ℤ → ℂ} {s : ℤ} {z : ℂ}

def hits (n : ℕ) (f : ℤ → ℂ) (Y : ℝ) (s : ℤ) :=
  (grid (100*n)).filter fun z => Hit n f Y s z

theorem mem_hits : z ∈ hits n f Y s ↔ Hit n f Y s z :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.2.1,h⟩⟩

theorem diff_total (hf : Input n f) :
    ∑ s ∈ side (4*n), size (2*n) (diff f s) ≤ (5*(n:ℝ))^2 := by
  have h0 : 0 ≤ size (2*n) f := by unfold size; positivity
  refine le_trans ?_ (pow_le_pow_left₀ h0 hf.2 2)
  conv_lhs => rw [show 4*n = 2*(2*n) by omega]
  unfold size
  rw [sum_comm,sq,sum_mul]
  refine le_of_eq (sum_congr rfl fun x hx => ?_)
  simp only [diff,norm_mul,Complex.norm_conj,mul_pow]
  rw [← sum_mul,shifted_sum hx (fun y => ‖f y‖^2) (by intro y hy; simp [hf.1 y hy]),mul_comm]

theorem hits_parseval (hn : 0 < n) (hf : Input n f) (hy : 0 < Y) (s : ℤ) :
    ((hits n f Y s).card:ℝ)*((n:ℝ)/Y)^2 ≤
      20000*n*size (2*n) (diff f s) := by
  have hs : hits n f Y s ⊆ grid (period (2*n)) := by
    intro z hz
    have he := (grid_mem (by omega : 0 < 100*n)).mp (mem_hits.mp hz).2.1
    rw [grid_mem (period_pos (by omega)),show period (2*n) = 100*n*200 by unfold period; omega,
      pow_mul,he,one_pow]
  have h (z : ℂ) (hz : z ∈ hits n f Y s) :
      ((n:ℝ)/Y)^2 ≤ ‖freq (2*n) (diff f s) z‖^2 :=
    pow_le_pow_left₀ (by positivity) (mem_hits.mp hz).2.2 _
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum h).trans ((sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => sq_nonneg _)).trans_eq ?_)
  rw [parseval (by omega) (hf.1.diff s),period]
  push_cast
  ring


theorem hits_total (hn : 0 < n) (hy : 0 < Y) (hf : Input n f) :
    ∑ s ∈ side (4*n), ((hits n f Y s).card:ℝ) ≤ 500000*n*Y^2 := by
  have hh := sum_le_sum (s:=side (4*n)) (fun s _ => hits_parseval hn hf hy s)
  rw [← sum_mul,← mul_sum] at hh
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((n:ℝ)/Y)^2)
  refine hh.trans ((mul_le_mul_of_nonneg_left (diff_total hf) (by positivity)).trans_eq ?_)
  field_simp
  ring

def Over (n : ℕ) (f : ℤ → ℂ) (Y : ℝ) (s : ℤ) :=
  Y^60 < ((hits n f (Y^12) s).card:ℝ)

def bad_shifts (n : ℕ) (f : ℤ → ℂ) (Y : ℝ) :=
  (side (4*n)).filter fun s => Over n f Y s

theorem over_mem (hy : 0 < Y) (h : Over n f Y s) : s ∈ bad_shifts n f Y := by
  have hh : 0 < (hits n f (Y^12) s).card := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < Y^60) h.le)
  obtain ⟨z,hz⟩ := card_pos.mp hh
  exact mem_filter.mpr ⟨(mem_hits.mp hz).1,h⟩

theorem bad_count (hn : 0 < n) (hy : 0 < Y) (hf : Input n f) :
    ((bad_shifts n f Y).card:ℝ)*Y^36 ≤ 500000*n := by
  have hh : ((bad_shifts n f Y).card:ℝ)*Y^60 ≤
      ∑ s ∈ side (4*n), ((hits n f (Y^12) s).card:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    rw [bad_shifts,sum_filter]
    refine sum_le_sum fun s _ => ?_
    split
    · rename_i h
      unfold Over at h
      exact h.le
    · exact Nat.cast_nonneg _
  apply le_of_mul_le_mul_right _ (by positivity : 0 < Y^24)
  rw [mul_assoc,← pow_add,show 36+24=(60:ℕ) by decide]
  refine hh.trans ((hits_total hn (by positivity : 0 < Y^12) hf).trans_eq ?_)
  rw [← pow_mul]


end IndependentPowerAudit.Recovery

end

end
