import Conjectures.Goldbach.TgfqtLong.ChainMaps

/-!
# Finite reduction of the alternating trace

Work with sequences of controlled growth modulo negligible errors. Approximate
chain identities give a finite matrix representing all positive powers in the limit.
-/

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.EvalSum.Tail

variable {p : ℕ} [Fact p.Prime]

def moderate (f : ℕ → ℂ_[p]) :=
  ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, ‖f n‖ ≤ (n:ℝ)^k

def negligible (f : ℕ → ℂ_[p]) :=
  ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ‖f n‖ * (n:ℝ)^k ≤ 1

variable {f g : ℕ → ℂ_[p]}

theorem moderate.const (a : ℂ_[p]) : moderate (fun _ => a) := by
  refine ⟨1,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖a‖)] with n hn
  rwa [pow_one]

theorem moderate.add (hf : moderate f) (hg : moderate g) : moderate (f+g) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  refine ⟨max k l, ?_⟩
  filter_upwards [hk,hl,eventually_ge_atTop 1] with n hn hn' h1
  have h1' : (1:ℝ) ≤ n := by exact_mod_cast h1
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (hn.trans (pow_le_pow_right₀ h1' (le_max_left ..)))
      (hn'.trans (pow_le_pow_right₀ h1' (le_max_right ..))))

theorem moderate.mul (hf : moderate f) (hg : moderate g) : moderate (f*g) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  refine ⟨k+l, ?_⟩
  filter_upwards [hk,hl] with n hn hn'
  rw [Pi.mul_apply,norm_mul,pow_add]
  exact mul_le_mul hn hn' (norm_nonneg _) (by positivity)

def slow (p : ℕ) [Fact p.Prime] : Subalgebra ℂ_[p] (ℕ → ℂ_[p]) :=
  { add_mem' ha hb := moderate.add ha hb
    carrier := {f | moderate f}
    mul_mem' ha hb := moderate.mul ha hb
    algebraMap_mem' x := moderate.const x }

theorem negligible.add (hf : negligible f) (hg : negligible g) : negligible (f+g) := by
  intro k
  filter_upwards [hf k,hg k] with n hn hn'
  apply le_trans (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _)
    (by positivity : 0 ≤ (n:ℝ)^k))
  rw [max_mul_of_nonneg _ _ (by positivity),max_le_iff]
  exact ⟨hn,hn'⟩

theorem negligible.mul (hf : moderate f) (hg : negligible g) : negligible (f*g) := by
  obtain ⟨l,hl⟩ := hf
  intro k
  filter_upwards [hl,hg (l+k)] with n hn hn'
  rw [Pi.mul_apply,norm_mul,mul_comm ‖f n‖,mul_assoc]
  rw [pow_add] at hn'
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (by positivity))
    (norm_nonneg _)).trans hn'

def tiny (p : ℕ) [Fact p.Prime] : Ideal (slow p) :=
  { add_mem' ha hb := negligible.add ha hb
    carrier := {f | negligible f.val}
    zero_mem' := fun _ => Eventually.of_forall fun _ => by simp
    smul_mem' f _ hg := negligible.mul f.property hg }

theorem tiny_proper (p : ℕ) [Fact p.Prime] : tiny p ≠ ⊤ := by
  intro h
  have hn : negligible (fun _ => (1:ℂ_[p])) := show (1:slow p) ∈ tiny p from by rw [h];trivial
  obtain ⟨n,h1,h2⟩ := ((hn 1).and (eventually_ge_atTop 2)).exists
  rw [pow_one,norm_one,one_mul] at h1
  exact (by exact_mod_cast (show 1 < n by omega) : (1:ℝ) < n).not_ge h1

def pack (f : ℕ → ℂ_[p]) (h : moderate f) : slow p := ⟨f,h⟩

def limitIdeal (p : ℕ) [Fact p.Prime] : Ideal (slow p) :=
  Classical.choose (Ideal.exists_le_maximal _ (tiny_proper p))

theorem tiny_le (p : ℕ) [Fact p.Prime] : tiny p ≤ limitIdeal p :=
  (Classical.choose_spec (Ideal.exists_le_maximal _ (tiny_proper p))).2

instance (p : ℕ) [Fact p.Prime] : (limitIdeal p).IsMaximal :=
  (Classical.choose_spec (Ideal.exists_le_maximal _ (tiny_proper p))).1

abbrev LimitField (p : ℕ) [Fact p.Prime] := (slow p) ⧸ limitIdeal p

noncomputable instance limitField (p : ℕ) [Fact p.Prime] : Field (LimitField p) :=
  Ideal.Quotient.field _

def asLimit (p : ℕ) [Fact p.Prime] : slow p →ₐ[ℂ_[p]] LimitField p :=
  Ideal.Quotient.mkₐ _ _

theorem limit_eq (u v : slow p) (h : negligible (fun n => u.val n - v.val n)) :
    asLimit p u = asLimit p v := by
  rw [← sub_eq_zero,← map_sub,asLimit,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem]
  exact tiny_le p (show u-v ∈ tiny p from h)

theorem limit_const (u : slow p) (x : ℂ_[p]) (h : negligible (fun n => u.val n - x)) :
    asLimit p u = algebraMap ℂ_[p] (LimitField p) x :=
  (limit_eq u (algebraMap ℂ_[p] _ x) h).trans ((asLimit p).commutes x)

end TgfqtLongProof.EvalSum.Tail
end

section

open Finset Filter Dwork
open scoped Classical
noncomputable section
namespace TgfqtLongProof.EvalSum.Tail

variable {p : ℕ} [Fact p.Prime]

variable {I : Type} {w : I → PosReal}

variable {s : ℕ → ℂ_[p]} {m : ℕ}
abbrev Mat (p m : ℕ) [Fact p.Prime] := Matrix (Fin m) (Fin m) ℂ_[p]

structure Approx (s : ℕ → ℂ_[p]) (m : ℕ) where
  h : ℕ
  M : ℕ → ℕ → Mat p m
  grow : ∀ n i j, moderate fun z => M n z i j
  law : ∀ a b, h ≤ a → h ≤ b → ∀ i j,
    negligible fun z => M (a+b) z i j - (M a z * M b z) i j
  tr : ∀ n, h ≤ n → negligible fun z => Matrix.trace (M n z) - s n

namespace Approx
variable (A : Approx s m)

def all (n : ℕ) : Matrix (Fin m) (Fin m) (slow p) :=
  fun i j => pack (fun z => A.M n z i j) (A.grow n i j)

def readAt (p : ℕ) [Fact p.Prime] (n : ℕ) : slow p →+* ℂ_[p] :=
  (Pi.evalRingHom _ n).comp (slow p).val.toRingHom

theorem open_at (n z : ℕ) :
    (readAt p z).mapMatrix (A.all n) = A.M n z := by
  ext
  rfl

def V (n : ℕ) : Matrix (Fin m) (Fin m) (LimitField p) :=
  (asLimit p).toRingHom.mapMatrix (A.all n)

theorem multiply : after A.V A.h := by
  intro a b ha hb
  rw [V,V,V,← map_mul]
  ext i j
  apply limit_eq
  have hh (z : ℕ) : ((A.all a * A.all b) i j).val z = (A.M a z * A.M b z) i j := by
    change ((readAt p z).mapMatrix (A.all a * A.all b)) i j = _
    rw [map_mul,A.open_at,A.open_at]
  simp_rw [hh]
  exact A.law a b ha hb i j

theorem identify :
    ∀ᶠ n in atTop, Matrix.trace (A.V n) = algebraMap ℂ_[p] (LimitField p) (s n) := by
  filter_upwards [eventually_ge_atTop A.h] with n hn
  have hm (R : Type) [CommSemiring R] (f : slow p →+* R) :
      f (Matrix.trace (A.all n)) = Matrix.trace (f.mapMatrix (A.all n)) := by
    rw [RingHom.mapMatrix_apply]
    simpa only [pow_one] using trace_of_map f (A.all n) 1
  rw [V,← hm]
  apply limit_const
  have he (z : ℕ) : (Matrix.trace (A.all n)).val z = Matrix.trace (A.M n z) := by
    change readAt p z _ = _
    rw [hm,A.open_at]
  simp_rw [he]
  exact A.tr n hn

include A in
theorem represents (hs : Qualified s) : Crystalline.Represents (fun n => Crystalline.emb p (s n)) p m :=
  hs.semigroup A.multiply A.identify

end Approx

end TgfqtLongProof.EvalSum.Tail

end

end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

namespace Wide
open Narrow

variable {r l : Radius}

variable (h : l.r ≤ r.r) (hp : r.r^2 ≤ l.r^Q) (s m u v : Index I) (hq : p ≤ Q)

include hp hq in
theorem space {L : ℕ} (hm : p * total m ≤ Q * L) :
    ‖column p r Q s m u‖ ≤ r.r^L * (rad p l u).1 := by
  rw [column]
  split
  next he =>
    rw [norm_basic]
    have hh := congrArg total he.choose_spec
    simp only [total_add,total_nsmul] at hh
    have hq0 := (Fact.out : p.Prime).pos.trans_le hq
    have hu : r.r ≤ l.r^Q := le_trans (le_self_pow₀ r.hi.le (by decide : 2 ≠ 0)) hp
    have hr := r.pos
    have hl := l.pos
    change r.r^(p * total _) ≤ r.r^L * l.r^(p * total u)
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hq0.ne').mp
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul, mul_comm (p*total u),pow_mul l.r]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r.pos.le hu (p*total u))
      (pow_nonneg r.pos.le _))
    rw [← pow_add]
    apply pow_le_pow_right₀ r.hi.le
    have h1 := Nat.mul_le_mul_left p (show Q * total he.choose ≤ total u + total m by omega)
    rw [mul_add,mul_left_comm] at h1
    rw [mul_comm _ Q,mul_left_comm Q p, mul_comm _ Q]
    rw [mul_left_comm] at h1
    omega
  next => rw [norm_zero];exact mul_nonneg (pow_nonneg r.pos.le _) (rad p l u).2.le

def spanOp (hp : r.r^2 ≤ l.r^Q) (s m : Index I) (hq : p ≤ Q) : Grows p I l r :=
  WeightedC0.mkCLM (column p r Q s m) _ (pow_nonneg r.pos.le (total m))
    (fun x => space hp s m x hq (Nat.mul_le_mul_right _ hq))

theorem spanOp_basic : spanOp hp s m hq (basic p l u) = column p r Q s m u :=
  extend_basis _ _ _ _

theorem spanOp_pre : (spanOp hp s m hq).comp (includeMap p I h) = drop r s m hq := by
  apply on_basis
  intro x
  change spanOp hp s m hq (includeMap p I h (basic p r x)) =
    drop r s m hq (basic p r x)
  rw [inc_basic,spanOp_basic,drop_basic]

theorem spanOp_bound {k : ℕ} (he : p * total m ≤ Q * k) : ‖spanOp hp s m hq‖ ≤ r.r^k := by
  have ha : spanOp hp s m hq =
      WeightedC0.mkCLM _ _ (pow_nonneg r.pos.le _) (fun x => space hp s m x hq he) := by
    apply on_basis
    intro x
    exact (spanOp_basic _ _ _ _ _).trans (extend_basis _ _ _ _).symm
  rw [ha]
  exact WeightedC0.norm_mkCLM_le ..

theorem spanOp_entry :
    matrixEntry (spanOp hp s m hq) v u = if u+m = Q • v + s then 1 else 0 := by
  change spanOp hp s m hq (basic p l u) v = _
  rw [spanOp_basic,column_apply _ _ _ _ _ ((Fact.out : p.Prime).pos.trans_le hq)]

theorem spanOp_nuc : IsNuclear (spanOp hp s m hq) := by
  have hr := r.pos
  have hl := l.pos
  refine IsNuclear.of_tendsto_row_bound (b:=fun v => r.r^(2*total m) / r.r^(total v))
    (fun _ => by positivity) ?_ ?_
  · intro i j
    rw [spanOp_entry]
    split
    next he =>
      have hh := congrArg total he
      simp only [total_add,total_nsmul] at hh
      have hp0 : 1 ≤ p := (Fact.out : p.Prime).pos
      have hq0 := Nat.lt_of_lt_of_le (show 0 < p from hp0) hq
      have hv : p+1 ≤ 2*Q := by omega
      have h1 := Nat.mul_le_mul_left (p+1) (show Q*total i ≤ total j + total m by omega)
      have h2 := Nat.mul_le_mul_right (total m) hv
      have h3 := Nat.mul_le_mul_right (total j) (show p+1 ≤ 2*p by omega)
      change ‖(1:ℂ_[p])‖ * (r.r^(p * total i) / l.r^(p * total j)) ≤ _
      rw [norm_one,one_mul,div_le_div_iff₀ (by positivity) (by positivity),← pow_add]
      apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hq0.ne').mp
      rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm (p*total j),pow_mul l.r]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        hp (p*total j)) (pow_nonneg hr.le _))
      rw [← pow_mul,← pow_add]
      apply pow_le_pow_right₀ r.hi.le
      have ha : (p * total i + total i) * Q = (p+1)*(Q*total i) := by ring
      have hb : (2 * total m)*Q = 2*Q*total m := by ring
      rw [ha,hb,← mul_assoc 2 p]
      rw [mul_add] at h1
      rw [add_comm _ (2*p*total j)]
      exact h1.trans (Nat.add_le_add h3 h2)
    next =>
      rw [norm_zero,zero_mul]
      positivity
  · have ho : Tendsto (fun n : ℕ => r.r⁻¹ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ r.hi)
    simpa only [Function.comp_def,inv_pow,← div_eq_mul_inv,mul_zero]
      using (ho.comp (total_tendsto I)).const_mul (r.r^(2*total m))

end Wide
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

namespace Wide
open Narrow

variable {r l : Radius}

variable (e : Expansion p I r) (hp : r.r^2 ≤ l.r^Q)
    (s : Index I) (hq : p ≤ Q)

def transfer (hp : r.r^2 ≤ l.r^Q) (s : Index I) (hq : p ≤ Q) (j : e.J) : Grows p I l r :=
  e.a j • spanOp hp s (e.m j) hq

theorem transfer_sum (he : e.fits Q) : Summable (transfer e hp s hq) := by
  apply Summable.of_norm_bounded e.decay
  intro j
  rw [transfer,norm_smul]
  exact mul_le_mul_of_nonneg_left (spanOp_bound _ _ _ _ (he j)) (norm_nonneg _)

theorem before (h : l.r ≤ r.r) (he : e.fits Q) :
    (∑' j, transfer e hp s hq j).comp (includeMap p I h) = e.act s hq := by
  rw [tsum_then _ _ (transfer_sum _ _ _ _ he),Expansion.act]
  exact tsum_congr fun j => by
    rw [transfer,ContinuousLinearMap.smul_comp,spanOp_pre,Expansion.elem]

theorem transfer_nuc (he : e.fits Q) :
    IsNuclear (∑' j, transfer e hp s hq j) :=
  tsum_nuc (fun _ => (spanOp_nuc ..).smul _) (transfer_sum _ _ _ _ he)

theorem operator_exists (h : l.r ≤ r.r) {d : ℕ} (hd : 0 < d)
    (he : e.fits (p^d)) (T : Finset I) (hp : r.r^2 ≤ l.r^(p^d)) :
    ∃ G : Finset I → Grows p I l r, (∀ S, IsNuclear (G S)) ∧
      ∀ S, (G S).comp (includeMap p I h) = Reduction.L hd T e S := by
  refine ⟨fun S => ((p:ℂ_[p])^(d*(Fintype.card I - S.card))) •
    ∑' j, transfer e hp (digit (p^d) T S) (p_le p hd) j,
    fun S => (transfer_nuc _ _ _ _ he).smul _,fun S => ?_⟩
  rw [ContinuousLinearMap.smul_comp,before _ _ _ _ h he]
  rfl

open Reduction

theorem many (h : l.r ≤ r.r) {d : ℕ} (hd : 0 < d) (ho : Odd p) (T : Finset I)
    [Fintype J] {a : J → FF p d 1} {W : J → Index I}
    (he : e.realizes d (fun j => lift p d 1 (a j)) W) :
    ∃ N : ℕ, 0 < N ∧ ∀ n, N ≤ n →
      ∃ G : Finset I → Grows p I l r, (∀ S, IsNuclear (G S)) ∧
        ∀ S, (G S).comp (includeMap p I h) = (L hd T e S)^n := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (r.r^2) l.hi
  refine ⟨m+1, Nat.succ_pos _,fun n hn => ?_⟩
  have hn' : 0 < n := Nat.lt_of_succ_le (le_trans (Nat.succ_le_succ (Nat.zero_le m)) hn)
  have hp' : r.r^2 ≤ l.r^(p^(d*n)) :=
    hm.le.trans (pow_le_pow_right₀ l.hi.le
      (le_trans ((Nat.le_of_lt (Nat.lt_of_succ_le hn)).trans (Nat.le_mul_of_pos_left n hd))
        (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le))
  obtain ⟨f,hf,hf'⟩ := he.iterate ho (fun j _ hn => fixed_base hd hn (a j)) hd hn'
  obtain ⟨G,hg,hg'⟩ := operator_exists f h (Nat.mul_pos hd hn') hf.1 T hp'
  refine ⟨G,hg, fun S => ?_⟩
  rw [hg',L,L,hf',smul_pow,← pow_mul]
  congr 2
  ring

end Wide
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

namespace Wide
open Narrow

variable {r l : Radius}

def controlled (F : Op p I r) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ l : Radius, ∀ h : l.r ≤ r.r, ∀ x,
    ‖includeMap p I h (F x)‖ ≤ C * ‖includeMap p I h x‖

variable (e : Expansion p I r) (h : l.r ≤ r.r)

def trim (h : l.r ≤ r.r) : Expansion p I l where
  J := e.J
  a := e.a
  m := e.m
  c := e.c
  decay := Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _)
    (pow_nonneg l.pos.le _)) (fun _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    l.pos.le h _) (norm_nonneg _)) e.decay

variable (s : Index I) (hq : p ≤ Q) (hf : e.fits Q)
include hf

theorem act_nat :
    (includeMap p I h).comp (e.act s hq) =
      ((trim e h).act s hq).comp (includeMap p I h) := by
  rw [Expansion.act,Expansion.act,then_tsum _ _ (e.op_sum s hq hf),
    tsum_then _ _ ((trim e h).op_sum s hq hf)]
  refine tsum_congr fun j => ?_
  change (includeMap p I h).comp (e.a j • drop r s (e.m j) hq) =
    (e.a j • drop l s (e.m j) hq).comp (includeMap p I h)
  rw [ContinuousLinearMap.comp_smul,ContinuousLinearMap.smul_comp]
  congr 1
  apply on_basis
  intro x
  change includeMap p I h (drop r s (e.m j) hq (basic p r x)) =
    drop l s (e.m j) hq (includeMap p I h (basic p r x))
  rw [inc_basic,drop_basic,drop_basic,column,column]
  split
  · rw [inc_basic]
  · rw [map_zero]

theorem norm_trim : ‖(trim e h).act s hq‖ ≤ ∑' j, ‖e.a j‖ * r.r^e.c j := by
  have hg (j : e.J) : ‖(trim e h).elem s hq j‖ ≤ ‖e.a j‖ * r.r^e.c j := by
    change ‖e.a j • drop l s (e.m j) hq‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((drop_norm _ _ _ hq (hf j)).trans
      (pow_le_pow_left₀ l.pos.le h _)) (norm_nonneg (e.a j))
  have hb := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hg e.decay
  exact (norm_tsum_le_tsum_norm hb).trans (hb.tsum_le_tsum hg e.decay)

theorem act_ctrl : controlled (e.act s hq) := by
  refine ⟨∑' j, ‖e.a j‖ * r.r^e.c j,
    tsum_nonneg (fun j => mul_nonneg (norm_nonneg _) (pow_nonneg r.pos.le _)),fun a ha x => ?_⟩
  rw [← ContinuousLinearMap.comp_apply,act_nat _ _ _ _ hf,ContinuousLinearMap.comp_apply]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (norm_trim e ha s hq hf) (norm_nonneg _))

omit hf

theorem controlled.smul {f : Op p I r} (h : controlled f) (a : ℂ_[p]) :
    controlled (a • f) := by
  obtain ⟨C,hC,hf⟩ := h
  refine ⟨‖a‖*C,by positivity,fun s hs x => ?_⟩
  rw [smul_apply,map_smul,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf _ _ _) (norm_nonneg _)

theorem controlled.pow {f : Op p I r} (h : controlled f) (n : ℕ) :
    controlled (f^n) := by
  obtain ⟨C,hC,hf⟩ := h
  refine ⟨C^n,by positivity,fun s hs x => ?_⟩
  induction n with
  | zero => rw [pow_zero,pow_zero,one_mul]; exact le_rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_assoc]
    exact (hf _ _ _).trans (mul_le_mul_of_nonneg_left ih hC)

end Wide
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

namespace Wide
open Narrow

variable {r l : Radius}

open TgfqtLongProof.EvalSum.Action Reduction
variable [Fintype J] {a b : J → ℂ_[p]} {W : J → Index I} {d : ℕ}
variable {T S : Finset I} {e : Expansion p I r} {i : I}

theorem isometry {z : Op p I r} (hz : ‖z‖ < ‖dworkGamma p‖) (x : TSeries p I r) :
    ‖NormedSpace.exp z x‖ = ‖x‖ := by
  let : NormOneClass (Op p I r) := op_one _ _ _
  let : IsUltrametricDist (Op p I r) := op_ultra _ _ _
  have he : ‖1 - NormedSpace.exp z‖ < 1 := by
    rw [NormedSpace.exp_eq_tsum ℂ_[p]]
    change ‖1 - ∑' k, expTerm p z k‖ < 1
    rw [(exp_sum hz).tsum_eq_zero_add,show expTerm p z 0 = 1 from by simp [expTerm],
      sub_add_cancel_left,norm_neg]
    apply lt_of_le_of_lt _ (stretch_bound hz)
    apply IsUltrametricDist.norm_tsum_le_of_forall_le
    intro i
    refine (exp_bound p z _).trans ?_
    exact pow_le_of_le_one (mul_nonneg (stretch_pos p).le (norm_nonneg _))
      (stretch_bound hz).le (by omega)
  by_cases hx : x = 0
  · simp [hx]
  have ha : ‖x - NormedSpace.exp z x‖ < ‖x‖ :=
    (ContinuousLinearMap.le_opNorm (1 - NormedSpace.exp z) x).trans_lt
      (mul_lt_of_lt_one_left (norm_pos_iff.mpr hx) he)
  have hb : ‖NormedSpace.exp z x - x‖ < ‖x‖ := by rw [norm_sub_rev];exact ha
  have h1 := WeightedC0.norm_add_le_max (NormedSpace.exp z x - x) x
  have h2 := WeightedC0.norm_add_le_max (x - NormedSpace.exp z x) (NormedSpace.exp z x)
  rw [sub_add_cancel,max_eq_right hb.le] at h1
  rw [sub_add_cancel,le_max_iff] at h2
  exact h1.antisymm (h2.resolve_left ha.not_ge)

variable (ha : supported p r W univ a) (hb : near r a b W)
include ha hb
theorem iso_low {U : (Op p I r)ˣ} (hu : U.val = NormedSpace.exp (adjust r a b W))
    (h : l.r ≤ r.r) (x : TSeries p I r) :
    ‖includeMap p I h (U.val x)‖ = ‖includeMap p I h x‖ := by
  rw [hu,← ContinuousLinearMap.comp_apply,← exp_nat h ha hb,
    ContinuousLinearMap.comp_apply,isometry (adjust_small (supp_less ha h) (near_less hb h))]

theorem bound_twist {U : (Op p I r)ˣ} (hu : U.val = NormedSpace.exp (adjust r a b W))
    {F Z : Op p I r} (hf : F * U.val = U.val * Z) (hz : controlled Z) :
    controlled F := by
  obtain ⟨C,hC,hZ⟩ := hz
  refine ⟨C,hC,fun s hs x => ?_⟩
  obtain ⟨y,rfl⟩ : ∃ y, x = U.val y := by
    refine ⟨(U⁻¹).val x,?_⟩
    change x = (U.val * (U⁻¹).val) x
    rw [Units.mul_inv]
    rfl
  change ‖includeMap p I hs ((F * U.val) y)‖ ≤ _
  rw [hf,ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,iso_low ha hb hu,iso_low ha hb hu]
  exact hZ _ _ _

end Wide
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

namespace Wide
open Narrow

variable {r l : Radius}

open TgfqtLongProof.EvalSum.Action Reduction
variable [Fintype J] {a b : J → ℂ_[p]} {W : J → Index I} {d : ℕ}
variable {T S : Finset I} {e : Expansion p I r} {i : I}

variable (h : l.r ≤ r.r)

theorem plain_nat (b : J → ℂ_[p]) (W : J → Index I) (T : Finset I) (i : I) :
    (Action.plain l T b W i).comp (includeMap p I h) = (includeMap p I h).comp (Action.plain r T b W i) := by
  rw [Action.plain,Action.plain,ContinuousLinearMap.add_comp,ContinuousLinearMap.comp_add,
      map_after_sum,map_before_sum]
  congr 1
  · apply on_basis
    intro u
    change shiftE p l T i (includeMap p I h (basic p r u)) =
      includeMap p I h (shiftE p r T i (basic p r u))
    simp only [shiftE,inc_basic,add_apply,smul_apply,one_apply_eq_self,
      E_basic,map_add,map_smul]
  · refine sum_congr rfl fun j _ => ?_
    simp only [point,ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul,move_nat]

theorem down_nat (i : I) :
    (down p l i).comp (includeMap p I h) = (includeMap p I h).comp (down p r i) := by
  apply on_basis
  intro u
  change down p l i (includeMap p I h (basic p r u)) = includeMap p I h (down p r i (basic p r u))
  rw [inc_basic,down_basis,down_basis,inc_basic]

theorem natural (b : J → ℂ_[p]) (W : J → Index I) (T : Finset I)
    (c : Finset I → I → ℂ_[p]) (U S : Finset I) :
    (chainMap l b W T c U S).comp (includeMap p I h) =
      (includeMap p I h).comp (chainMap r b W T c U S) := by
  rw [chainMap,chainMap,map_after_sum,map_before_sum]
  refine sum_congr rfl fun j _ => ?_
  split
  · rw [ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul,simple,simple]
    split
    · rw [plain_nat]
    · rw [ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_assoc,plain_nat,
        ← ContinuousLinearMap.comp_assoc,down_nat,ContinuousLinearMap.comp_assoc,
        ContinuousLinearMap.mul_def]
  · simp

theorem cover {M N : Grows p I l r} (he : M.comp (includeMap p I h) = N.comp (includeMap p I h)) :
    M = N := by
  apply on_basis
  intro u
  change M (basic p l u) = N (basic p l u)
  rw [← inc_basic h]
  exact DFunLike.congr_fun he _

end Wide
end TgfqtLongProof.EvalSum
end

section

open Finset Filter Dwork
open scoped Classical
noncomputable section
namespace TgfqtLongProof.EvalSum.Tail

variable {p : ℕ} [Fact p.Prime]

variable {I : Type} {w : I → PosReal}
variable {J A : Type} {w' : J → PosReal}
open Reduction

variable [Fintype A] [DecidableEq A]
variable {D : A → A → Maps p w w} {δ : A → A → Maps p w' w'}
    {t : A} {R : Maps p w' w} {b : ℕ} {G F : A → Maps p w w'}

structure Patch (p : ℕ) [Fact p.Prime] (w : I → PosReal) (w' : J → PosReal) (A : Type) (b : ℕ) where
  H : A → A → Maps p w' w
  P : Maps p w' (bands b)
  B : Maps p (bands b) w

namespace Patch

variable (m : Patch p w w' A b)

def pro (X : Maps p w w') := (m.P.comp X).comp m.B

def error (R : Maps p w' w) (D : A → A → Maps p w w)
    (δ : A → A → Maps p w' w') (t i : A) : Maps p w' w :=
  R - ((∑ j, ((D i j).comp (m.H j i) + (m.H i j).comp (δ j i))) +
    if i = t then m.B.comp m.P else 0)

theorem splitting (R : Maps p w' w) (D : A → A → Maps p w w)
    (δ : A → A → Maps p w' w') (t i : A) :
    R = m.error R D δ t i + ((∑ j, ((D i j).comp (m.H j i) + (m.H i j).comp (δ j i))) +
      if i = t then m.B.comp m.P else 0) := (sub_add_cancel _ _).symm

variable (hc : ∀ i j, (δ i j).comp (G j) = (G i).comp (D i j))

include hc in
theorem on_image (R : Maps p w' w) (t i : A) :
    R.comp (G i) = (m.error R D δ t i).comp (G i) +
      ((∑ j, ((D i j).comp ((m.H j i).comp (G i)) +
       ((m.H i j).comp (G j)).comp (D j i))) +
      if i = t then m.B.comp (m.P.comp (G t)) else 0) := by
  conv_lhs => lhs; rw [m.splitting R D δ t i]
  rw [ContinuousLinearMap.add_comp,ContinuousLinearMap.add_comp,map_after_sum]
  congr 1
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    simp only [ContinuousLinearMap.add_comp,ContinuousLinearMap.comp_assoc,hc]
  · split
    next h => rw [h,ContinuousLinearMap.comp_assoc]
    next => rw [ContinuousLinearMap.zero_comp]

include hc in
theorem supertrace (R : Maps p w' w) (hn : ∀ i, IsNuclear (G i))
    {σ : A → ℂ_[p]} (hs : ∀ i j, D i j = 0 ∨ σ i = -σ j) (ht : σ t = 1) :
    (∑ i, σ i * nuclearTrace ((G i).comp R)) =
      (∑ i, σ i * nuclearTrace ((m.error R D δ t i).comp (G i))) +
      Matrix.trace (toMat (m.pro (G t))) := by
  let f (i j : A) := σ i * nuclearTrace ((D i j).comp ((m.H j i).comp (G i)))
  have hn' (i j : A) := (hn j).comp_left (m.H i j)
  have hx (i j : A) : σ i * nuclearTrace (((m.H i j).comp (G j)).comp (D j i)) = -f j i := by
    rw [nuclearTrace_comp_comm (hn' i j) _]
    rcases hs j i with h|h
    · simp [f,h,nuclearTrace_zero]
    · simp [f,h]
  have hp (i : A) : IsNuclear (if i = t then m.B.comp (m.P.comp (G t)) else 0) := by
    split
    · exact ((hn _).comp_left _).comp_left _
    · exact IsNuclear.zero
  have he (i : A) : σ i * nuclearTrace ((G i).comp R) =
      σ i * nuclearTrace ((m.error R D δ t i).comp (G i)) +
      ((∑ j, (f i j - f j i)) +
       if i = t then Matrix.trace (toMat (m.pro (G t))) else 0) := by
    have hu (j : A) := ((hn' j i).comp_left (D i j)).add ((hn' i j).comp_right (D j i))
    rw [nuclearTrace_comp_comm (hn i) _, m.on_image hc R t i,
      nuclearTrace_add ((hn i).comp_left _) ((sum_nuc hu _).add (hp i)),
      nuclearTrace_add (sum_nuc hu _) (hp i),trace_sum hu, mul_add,mul_add,mul_sum]
    congr 1
    congr 1
    · refine sum_congr rfl fun j _ => ?_
      rw [nuclearTrace_add ((hn' j i).comp_left _) ((hn' i j).comp_right _),
        mul_add,hx,sub_eq_add_neg]
    · split
      next hi =>
        subst i
        rw [ht,one_mul,← nuclearTrace_comp_comm ((hn t).comp_left m.P) _,finite_trace]
        rfl
      next => simp [nuclearTrace_zero]
  simp_rw [he]
  simp only [sum_add_distrib,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
  rw [sum_comm (f:=f), sub_self,zero_add]

end Patch

end TgfqtLongProof.EvalSum.Tail

end

end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.EvalSum.Tail

variable {p : ℕ} [Fact p.Prime]

variable {I : Type} {w : I → PosReal}
variable {J A : Type} {w' : J → PosReal}
open Reduction

variable [Fintype A] [DecidableEq A]
variable {D : A → A → Maps p w w} {δ : A → A → Maps p w' w'}
    {t : A} {R : Maps p w' w} {b : ℕ} {G F : A → Maps p w w'}

namespace Patch
variable (m : Patch p w w' A b)

theorem law_error (R : Maps p w' w)
    (hc : ∀ i j, (δ i j).comp (G j) = (G i).comp (D i j))
    (hf : ∀ j, δ j t = 0)
    (X : Maps p w w') :
    m.pro ((G t).comp (R.comp X)) - m.pro (G t) * m.pro X =
      m.pro ((G t).comp ((m.error R D δ t t).comp X)) +
      ∑ j, ((((m.P.comp (δ t j)).comp (G j)).comp (m.H j t)).comp X).comp m.B := by
  unfold pro
  conv_lhs =>
    lhs; lhs; rhs; rhs; lhs; rw [m.splitting R D δ t t]
  simp only [hf,ContinuousLinearMap.comp_zero,add_zero,ite_true,ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_add,map_before_sum,map_after_sum,
    ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_assoc, add_sub_assoc,
    sub_self]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [← ContinuousLinearMap.comp_assoc (G t),← hc]
  simp only [ContinuousLinearMap.comp_assoc]

omit [Fintype A] [DecidableEq A] in
theorem pro_entry (X : Maps p (bands b) (bands b)) (i j : Fin b) :
    ‖toMat X i j‖ ≤ ‖X‖ := by
  simpa only [toMat,bands,PosReal.one,div_one,mul_one] using weighted_matrixEntry_le_norm X i j

omit [Fintype A] [DecidableEq A] in
theorem mat_sub (X Y : Maps p (bands b) (bands b)) (i j : Fin b) :
    toMat (X-Y) i j = toMat X i j - toMat Y i j := rfl

end Patch

end TgfqtLongProof.EvalSum.Tail
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.EvalSum.Tail

variable {p : ℕ} [Fact p.Prime]

variable {I : Type} {w : I → PosReal}

def quick (f : ℕ → ℝ) := ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, f n * (n:ℝ)^k ≤ 1

def mild (f : ℕ → ℝ) := ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, f n ≤ (n:ℝ)^k

variable {f g : ℕ → ℝ}

theorem quick.dom (hf : quick f) (hg : ∀ z, g z ≤ f z) : quick g := by
  intro k
  filter_upwards [hf k] with n h
  exact (mul_le_mul_of_nonneg_right (hg n) (by positivity)).trans h

theorem mild.dom (hf : mild f) (hg : ∀ z, g z ≤ f z) : mild g := by
  obtain ⟨k,hk⟩ := hf
  exact ⟨k,hk.mono fun z hz => (hg z).trans hz⟩

theorem quick.scale (hf : quick f) (a : ℝ) (ha : 0 ≤ a) : quick (fun n => a * f n) := by
  intro k
  filter_upwards [hf (k+1),tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop a)]
    with n hn h
  rw [mul_assoc]
  rcases le_total 0 (f n) with he|he
  · rw [pow_succ,← mul_assoc,mul_comm _ (n:ℝ)] at hn
    exact (mul_le_mul_of_nonneg_right h (mul_nonneg he (by positivity))).trans hn
  · exact (mul_nonpos_of_nonneg_of_nonpos ha
      (mul_nonpos_of_nonpos_of_nonneg he (by positivity))).trans zero_le_one

theorem quick.add (hf : quick f) (hg : quick g) : quick (fun z => f z + g z) := by
  intro k
  filter_upwards [hf.scale 2 (by norm_num) k,hg.scale 2 (by norm_num) k] with n h h'
  linarith

theorem mild.scale (hf : mild f) (a : ℝ) (ha : 0 ≤ a) : mild (fun n => a * f n) := by
  obtain ⟨k,hk⟩ := hf
  refine ⟨k+1,?_⟩
  filter_upwards [hk,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop a)]
    with n hn h
  rw [pow_succ']
  exact (mul_le_mul_of_nonneg_left hn ha).trans (mul_le_mul_of_nonneg_right h (by positivity))

variable {E : Type} [SeminormedAddCommGroup E]
theorem quick.plus {F G : ℕ → E} (hf : quick fun z => ‖F z‖) (hg : quick fun z => ‖G z‖) :
    quick (fun z => ‖F z + G z‖) :=
  (hf.add hg).dom fun _ => norm_add_le _ _

theorem quick.finite {A : Type} (s : Finset A) {F : A → ℕ → E}
    (h : ∀ i, quick fun z => ‖F i z‖) :
    quick fun z => ‖∑ i ∈ s, F i z‖ := by
  induction s using Finset.induction_on with
  | empty => exact fun k => Eventually.of_forall fun z => by simp
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).plus ih

end TgfqtLongProof.EvalSum.Tail
end

section

open Finset Filter Dwork
open scoped Classical
noncomputable section
namespace TgfqtLongProof.EvalSum.Tail

variable {p : ℕ} [Fact p.Prime]

variable {I : Type} {w : I → PosReal}
variable {J A : Type} {w' : J → PosReal}
open Reduction

variable [Fintype A] [DecidableEq A]
variable {D : A → A → Maps p w w} {δ : A → A → Maps p w' w'}
    {t : A} {R : Maps p w' w} {b : ℕ} {G F : A → Maps p w w'}

variable {m : ℕ → Patch p w w' A b}

structure Precise (R : Maps p w' w) (D : A → A → Maps p w w) (δ : A → A → Maps p w' w')
    (t : A) (m : ℕ → Patch p w w' A b) : Prop where
  err : ∀ i, quick (fun z => ‖(m z).error R D δ t i‖)
  rel : quick (fun z => ‖(m z).P‖ * ‖(m z).error R D δ t t‖ * ‖(m z).B‖)
  bdry : ∀ j, quick (fun z => ‖(m z).P.comp (δ t j)‖ * ‖(m z).H j t‖ * ‖(m z).B‖)

namespace Precise
variable (hm : Precise R D δ t m)

include hm in
theorem tr (hc : ∀ i j, (δ i j).comp (G j) = (G i).comp (D i j))
    (hn : ∀ i, IsNuclear (G i))
    {σ : A → ℂ_[p]} (hs : ∀ i j, D i j = 0 ∨ σ i = -σ j) (ht : σ t = 1) :
    negligible (fun z => Matrix.trace (toMat ((m z).pro (G t))) -
      ∑ i, σ i * nuclearTrace ((G i).comp R)) := by
  change quick fun z => ‖_‖
  have he (z : ℕ) : Matrix.trace (toMat ((m z).pro (G t))) -
      (∑ i, σ i * nuclearTrace ((G i).comp R)) =
      -∑ i, σ i * nuclearTrace (((m z).error R D δ t i).comp (G i)) := by
    rw [(m z).supertrace hc _ hn hs ht]; abel
  simp_rw [he,norm_neg]
  refine quick.finite (F:=fun i z =>
    σ i * nuclearTrace (((m z).error R D δ t i).comp (G i))) _ fun i => ?_
  refine ((hm.err i).scale (‖σ i‖ * ‖G i‖) (by positivity)).dom fun z => ?_
  rw [norm_mul,mul_assoc, mul_comm ‖G i‖]
  exact mul_le_mul_of_nonneg_left ((norm_nuclearTrace_le _).trans
    (ContinuousLinearMap.opNorm_comp_le ..)) (norm_nonneg _)

include hm in
theorem law (hc : ∀ i j, (δ i j).comp (G j) = (G i).comp (D i j))
    (hf : ∀ j, δ j t = 0)
    (X : Maps p w w') (i j : Fin b) :
    negligible (fun z => toMat ((m z).pro ((G t).comp (R.comp X))) i j -
      (toMat ((m z).pro (G t)) * toMat ((m z).pro X)) i j) := by
  change quick fun z => ‖_‖
  simp_rw [← toMat_mul,← Patch.mat_sub,(m _).law_error R hc hf X]
  refine quick.dom ?_ (fun z => Patch.pro_entry _ i j)
  apply quick.plus
  · refine (hm.rel.scale (‖G t‖*‖X‖) (by positivity)).dom fun z => ?_
    dsimp only [Patch.pro]
    apply le_trans (ContinuousLinearMap.opNorm_comp_le ..)
    apply le_trans (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le ..) (norm_nonneg _))
    calc
      _ ≤ (‖(m z).P‖ * (‖G t‖ * (‖(m z).error R D δ t t‖ * ‖X‖))) * ‖(m z).B‖ := by
        gcongr
        exact (ContinuousLinearMap.opNorm_comp_le ..).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le ..) (norm_nonneg _))
      _ = _ := by ring
  · refine quick.finite (F:=fun a z =>
      (((((m z).P.comp (δ t a)).comp (G a)).comp ((m z).H a t)).comp X).comp (m z).B)
        _ fun a => ?_
    refine ((hm.bdry a).scale (‖G a‖*‖X‖) (by positivity)).dom fun z => ?_
    calc
      _ ≤ ‖(m z).P.comp (δ t a)‖ * ‖G a‖ * ‖(m z).H a t‖ * ‖X‖ * ‖(m z).B‖ := by
        iterate 3
          apply le_trans (ContinuousLinearMap.opNorm_comp_le ..)
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact ContinuousLinearMap.opNorm_comp_le ..
      _ = _ := by ring

end Precise

end TgfqtLongProof.EvalSum.Tail

end

end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.EvalSum.Tail

variable {p : ℕ} [Fact p.Prime]

variable {I : Type} {w : I → PosReal}
variable {J A : Type} {w' : J → PosReal}
open Reduction

variable [Fintype A] [DecidableEq A]
variable {D : A → A → Maps p w w} {δ : A → A → Maps p w' w'}
    {t : A} {R : Maps p w' w} {b : ℕ} {G F : A → Maps p w w'}

variable {m : ℕ → Patch p w w' A b}

structure Lifts (R : Maps p w' w) (D : A → A → Maps p w w) (δ : A → A → Maps p w' w')
    (t : A) (m : ℕ → Patch p w w' A b) (s : ℕ → ℂ_[p])
    (σ : A → ℂ_[p]) (h : ℕ) where
  G : ℕ → A → Maps p w w'
  nuc : ∀ n, h ≤ n → ∀ i, IsNuclear (G n i)
  inter : ∀ n, h ≤ n → ∀ i j, (δ i j).comp (G n j) = (G n i).comp (D i j)
  mult : ∀ a c, h ≤ a → h ≤ c → G (a+c) t = (G a t).comp (R.comp (G c t))
  grow : ∀ n, mild fun z => ‖(m z).pro (G n t)‖
  tr : ∀ n, h ≤ n → s n = ∑ i, σ i * nuclearTrace ((G n i).comp R)

variable {σ : A → ℂ_[p]} {s : ℕ → ℂ_[p]} {h : ℕ}

def Lifts.approx (l : Lifts R D δ t m s σ h) (hm : Precise R D δ t m)
    (hf : ∀ j, δ j t = 0) (hs : ∀ i j, D i j = 0 ∨ σ i = -σ j) (ht : σ t = 1) :
    Approx s b where
  h := h
  M n z := toMat ((m z).pro (l.G n t))
  grow n i j := (l.grow n).dom fun z => Patch.pro_entry _ i j
  law := by
    intro a c ha hc i j
    rw [l.mult a c ha hc]
    exact hm.law (l.inter a ha) hf _ _ _
  tr := by
    intro n hn
    rw [l.tr n hn]
    exact hm.tr (l.inter n hn) (l.nuc n hn) hs ht

theorem Precise.represents (hm : Precise R D δ t m) (hq : Qualified s)
    (hf : ∀ j, δ j t = 0) (hs : ∀ i j, D i j = 0 ∨ σ i = -σ j) (ht : σ t = 1)
    (l : Lifts R D δ t m s σ h) :
    Crystalline.Represents (fun n => Crystalline.emb p (s n)) p b :=
  (l.approx hm hf hs ht).represents hq

end TgfqtLongProof.EvalSum.Tail
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

namespace Wide
open Narrow

variable {r l : Radius}

open TgfqtLongProof.EvalSum.Action Reduction
variable [Fintype J] {a b : J → ℂ_[p]} {W : J → Index I} {d : ℕ}
variable {T S : Finset I} {e : Expansion p I r} {i : I}

open Tail

variable {k : ℕ} (h : l.r ≤ r.r)

abbrev Stage (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] (r l : Radius) (k : ℕ) :=
  Patch p (rad p l (I:=I)) (rad p r (I:=I)) (Finset I) k

variable {m : ℕ → Stage p I r l k}

def Taper (h : l.r ≤ r.r) (m : ℕ → Stage p I r l k) :=
  ∀ X : Grows p I l r, controlled (X.comp (includeMap p I h)) →
    mild (fun z => ‖(m z).pro X‖)

theorem taper (B : ℕ → Maps p (bands k) (rad p r (I:=I)))
    (u : ℕ → Radius) (g : ∀ z, (u z).r ≤ r.r)
    (P : ∀ z, Maps p (rad p (u z) (I:=I)) (bands k))
    (hb : ∀ z, (m z).B = (includeMap p I h).comp (B z))
    (hp : ∀ z, (m z).P = (P z).comp (includeMap p I (g z)))
    (size : mild (fun z => ‖P z‖ * ‖(includeMap p I (g z)).comp (B z)‖)) : Taper h m := by
  rintro X ⟨C,hC,hx⟩
  refine (size.scale C hC).dom fun z => ?_
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [Patch.pro,hb,hp]
  simp only [ContinuousLinearMap.comp_apply]
  apply le_trans ((P z).le_opNorm _)
  have hg := hx (u z) (g z) (B z v)
  have hu := ((includeMap p I (g z)).comp (B z)).le_opNorm v
  rw [ContinuousLinearMap.comp_apply] at hg hu
  refine le_trans (mul_le_mul_of_nonneg_left
    (hg.trans (mul_le_mul_of_nonneg_left hu hC)) (norm_nonneg _)) ?_
  apply le_of_eq
  ring

def HasReduction (h : l.r ≤ r.r) (b : J → ℂ_[p]) (W : J → Index I) (T : Finset I) (k : ℕ) :=
  ∃ (c : Finset I → I → ℂ_[p]) (m : ℕ → Stage p I r l k), Taper h m ∧
    Precise (includeMap p I h) (chainMap l b W T c) (chainMap r b W T c) univ m

end Wide
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

namespace Wide
open Narrow

variable {r l : Radius}

open TgfqtLongProof.EvalSum.Action Reduction
variable [Fintype J] {a b : J → ℂ_[p]} {W : J → Index I} {d : ℕ}
variable {T S : Finset I} {e : Expansion p I r} {i : I}

open Tail

variable {k : ℕ} (h : l.r ≤ r.r)

variable {m : ℕ → Stage p I r l k} {U : (Op p I r)ˣ} {V : (Op p I l)ˣ}

theorem gauge_lift (hu : V.val.comp (includeMap p I h) = (includeMap p I h).comp U.val)
    {F Z : Op p I r} (hz : F * U.val = U.val * Z) (n : ℕ)
    {G : Grows p I l r} (hg : G.comp (includeMap p I h) = Z^n)
    (hn : IsNuclear G) :
    ∃ X : Grows p I l r, IsNuclear X ∧ X.comp (includeMap p I h) = F^n := by
  refine ⟨U.val.comp (G.comp (V⁻¹).val), (hn.comp_right _).comp_left _,?_⟩
  apply U.isUnit.mul_left_inj.mp
  rw [(SemiconjBy.pow_right hz.symm n).symm,ContinuousLinearMap.mul_def,
    ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_assoc,← hu,
    ContinuousLinearMap.comp_assoc,ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (V⁻¹).val,← ContinuousLinearMap.mul_def (V⁻¹).val V.val,
    Units.inv_mul,← hg]
  rfl

theorem mat_comm {A : Type} {δ φ : A → A → Op p I r} {F Z : A → Op p I r}
    (U : (Op p I r)ˣ) (hz : ∀ i, F i * U.val = U.val * Z i)
    (hd : ∀ i j, δ i j * U.val = U.val * φ i j)
    (hc : ∀ i j, φ i j * Z j = Z i * φ i j) (i j : A) :
    δ i j * F j = F i * δ i j := by
  apply U.isUnit.mul_left_inj.mp
  rw [mul_assoc,hz,← mul_assoc,hd,mul_assoc,hc,← mul_assoc,← hz,mul_assoc,← hd,mul_assoc]

theorem cross_step {X Y : Grows p I l r} {F G δ : Op p I r} {D : Op p I l}
    (hx : X.comp (includeMap p I h) = F) (hy : Y.comp (includeMap p I h) = G)
    (hd : D.comp (includeMap p I h) = (includeMap p I h).comp δ)
    (hc : δ * G = F * δ) : δ.comp Y = X.comp D := by
  apply cover h
  rw [ContinuousLinearMap.comp_assoc,hy,ContinuousLinearMap.comp_assoc,hd,
    ← ContinuousLinearMap.comp_assoc,hx]
  exact hc

theorem cross_mul {X Y Z : Grows p I l r} {F : Op p I r} {u v : ℕ}
    (hx : X.comp (includeMap p I h) = F^(u+v))
    (hy : Y.comp (includeMap p I h) = F^u) (hz : Z.comp (includeMap p I h) = F^v) :
    X = Y.comp ((includeMap p I h).comp Z) := by
  apply cover h
  rw [hx,pow_add,ContinuousLinearMap.comp_assoc,ContinuousLinearMap.comp_assoc,hz,
    ← ContinuousLinearMap.comp_assoc,hy,ContinuousLinearMap.mul_def]

end Wide
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

namespace Wide
open Narrow

variable {r l : Radius}

open TgfqtLongProof.EvalSum.Action Reduction
variable [Fintype J] {a b : J → ℂ_[p]} {W : J → Index I} {d : ℕ}
variable {T S : Finset I} {e : Expansion p I r} {i : I}

open Tail

variable {k : ℕ} (h : l.r ≤ r.r)

variable {m : ℕ → Stage p I r l k} {U : (Op p I r)ˣ} {V : (Op p I l)ˣ}

variable {c : Finset I → I → ℂ_[p]}

def weight (p : ℕ) [Fact p.Prime] (S : Finset I) : ℂ_[p] :=
  (-1:ℂ_[p])^(Fintype.card I) * (-1:ℂ_[p])^S.card

theorem compress {s : ℕ → ℂ_[p]} {F : Finset I → Op p I r} {N : ℕ}
    (hs : Qualified s)
    (hl : ∀ n, N ≤ n → ∃ G : Finset I → Grows p I l r, (∀ i, IsNuclear (G i)) ∧
        ∀ i, (G i).comp (includeMap p I h) = (F i)^n)
    (hc : ∀ i j, chainMap r b W T c i j * F j = F i * chainMap r b W T c i j)
    (ht : ∀ n, N ≤ n → s n = ∑ i, weight p i * nuclearTrace (F i ^ n))
    (hf : controlled (F univ))
    (hp : Taper h m)
    (hm : Precise (includeMap p I h) (chainMap l b W T c) (chainMap r b W T c) univ m) :
    Crystalline.Represents (fun n => Crystalline.emb p (s n)) p k := by
  have h1 (j : Finset I) : chainMap r b W T c j univ = 0 := by
    apply (degree j univ).resolve_right
    have hh := card_le_univ j
    rw [card_univ]
    omega
  have h2 (i j : Finset I) : chainMap l b W T c i j = 0 ∨ weight p i = -weight p j := by
    exact (sign_table b W l T c i j).imp_right fun h' => by rw [weight,weight,h',mul_neg]
  have h3 : weight p (univ : Finset I) = 1 := by rw [weight,card_univ,← mul_pow]; simp
  let G : ℕ → Finset I → Grows p I l r :=
    fun n => if hn : N ≤ n then (hl n hn).choose else fun _ => 0
  have hG (n : ℕ) (hn : N ≤ n) : (∀ i, IsNuclear (G n i)) ∧
        ∀ i, (G n i).comp (includeMap p I h) = (F i)^n := by
    simp only [G,dite_eq_left hn]
    exact (hl n hn).choose_spec
  refine hm.represents hs h1 h2 h3 (h:=N)
    ⟨G,fun n hn => (hG n hn).1,?_,?_,?_,?_⟩
  · intro n hn i j
    exact cross_step h ((hG n hn).2 i) ((hG n hn).2 j) (natural h b W T c _ _)
      (SemiconjBy.pow_right (hc i j) n)
  · intro u v hu hv
    exact cross_mul h ((hG (u+v) (hu.trans (Nat.le_add_right ..))).2 _)
      ((hG u hu).2 _) ((hG v hv).2 _)
  · intro n
    apply hp
    by_cases hn : N ≤ n
    · rw [(hG n hn).2]
      exact hf.pow n
    · simp only [G,dite_eq_right hn,ContinuousLinearMap.zero_comp]
      exact ⟨0,le_rfl,fun _ _ _ => by simp⟩
  · intro n hn
    simp_rw [(hG n hn).2]
    exact ht n hn

end Wide
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

namespace Wide
open Narrow

variable {r l : Radius}

open TgfqtLongProof.EvalSum.Action Reduction
variable [Fintype J] {a b : J → ℂ_[p]} {W : J → Index I} {d : ℕ}
variable {T S : Finset I} {e : Expansion p I r} {i : I}

open Tail

variable {k : ℕ} (h : l.r ≤ r.r)

variable {m : ℕ → Stage p I r l k} {U : (Op p I r)ˣ} {V : (Op p I l)ˣ}

open Crystalline

theorem reduce (ho : Odd p) (hd : 0 < d) {x : J → FF p d 1}
    (hw : ∀ j, good p r (total (W j)))
    (hb : near r (fun j => lift p d 1 (x j)) b W)
    (hm : HasReduction h b W T k) :
    Represents (fun n => (-1:ℂ)^(Fintype.card I) * emb p (twisted x W T n)) p k := by
  let a := fun j => lift p d 1 (x j)
  have ha : supported p r W univ a := ⟨fun _ _ => lift_bound _,fun j _ => hw j⟩
  obtain ⟨e,he,hc⟩ := all_comm ho hd x hw
  obtain ⟨c,m,hp,hm⟩ := hm
  obtain ⟨U,hU⟩ := is_unit ha hb
  obtain ⟨V,hV⟩ := is_unit (supp_less ha h) (near_less hb h)
  have hu : V.val.comp (includeMap p I h) = (includeMap p I h).comp U.val := by
    rw [hV,hU]
    exact exp_nat h ha hb
  obtain ⟨N,hN,hn⟩ := many e h hd ho T he
  let F := fun i => U.val * L hd T e i * (U⁻¹).val
  have hf (i) : F i * U.val = U.val * L hd T e i := by
    rw [show F i = _ from rfl,mul_assoc,Units.inv_mul,mul_one]
  have hd' (i j) : chainMap r b W T c i j * U.val = U.val * arrow p a W r T c i j := by
    rw [hU]
    exact intertwines ha hb T c i j
  have hg (n : ℕ) (hn' : N ≤ n) :
      ∃ G : Finset I → Grows p I l r, (∀ i, IsNuclear (G i)) ∧
        ∀ i, (G i).comp (includeMap p I h) = (F i)^n := by
    obtain ⟨G,hg,hg'⟩ := hn n hn'
    choose X hx hy using fun i => gauge_lift h hu (hf i) n (hg' i) (hg i)
    exact ⟨X,hx,hy⟩
  have hf' (i) : IsNuclear (F i) :=
    (((e.act_nuc _ _ he.1).smul _).comp_left U.val).comp_right (U⁻¹).val
  have hfull := compress h (mixed ho hd x W T) hg
      (mat_comm U hf hd' (hc T c)) (hf:=bound_twist ha hb hU (hf univ)
        ((act_ctrl e _ _ he.1).smul _)) (hp:=hp) (hm:=hm)
  suffices hh : ∀ n, N ≤ n → (-1:ℂ_[p])^(Fintype.card I) * twisted x W T n =
      ∑ i, weight p i * nuclearTrace (F i ^ n) by
    simpa only [map_mul,map_pow,map_neg,map_one] using hfull hh
  intro n hn'
  have hn0 := hN.trans_le hn'
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
  rw [trace_formula x W T ho hd he hn0,frob_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [conjugate_trace U (hf i) (hf' i),← mul_assoc]
  rfl

end Wide
end TgfqtLongProof.EvalSum
end
