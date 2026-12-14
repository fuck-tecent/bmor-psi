import Conjectures.Goldbach.TgfqtShort.TraceSeries

/-
Finite matrix approximations to the required p-adic series.

Traces of products of Frobenius matrices are encoded with a cyclic time index.
We pass to signed permutation invariants, retaining multiplicities for the
derivative of the local factor. Bounds on the resulting determinants are
uniform in the finite truncations.
-/

noncomputable section
namespace TgfqtShortProof

open Dwork Finset Filter
open scoped Classical Topology BigOperators
section

variable {p : ℕ} [Fact p.Prime]
variable {I : Type} [Fintype I] [DecidableEq I]

section

variable {A : Type} [CommRing A]

def finiteZeta (M : Matrix I I A) : PS A :=
  (1 - (PowerSeries.X : PS A) • M.map PowerSeries.C).det

theorem finiteZeta_zero (M : Matrix I I A) :
    PowerSeries.constantCoeff (finiteZeta M) = 1 := by
  rw [finiteZeta,RingHom.map_det,map_sub,map_one]
  have h : (PowerSeries.constantCoeff.mapMatrix)
      ((PowerSeries.X : PS A) • M.map PowerSeries.C) = 0 := by
    ext i j
    simp [smul_eq_mul]
  rw [h,sub_zero,Matrix.det_one]

theorem matrixZeta (M : Matrix I I A) :
    IsZeta (fun k => -(M^k).trace) (finiteZeta M) := by
  refine ⟨finiteZeta_zero _,?_⟩
  rw [finiteZeta,X_mul_derivative_det_one_sub_X_smul]
  congr 1
  ext i
  rw [map_neg,PowerSeries.coeff_mk,logs_coeff]
  split <;> simp

def minorValue (M : Matrix I I A) (S : Finset I) :=
  (M.submatrix (Subtype.val : S → I) Subtype.val).det

theorem finiteZeta_sum (M : Matrix I I A) :
    finiteZeta M = ∑ S : Finset I,
      (PowerSeries.X:PS A)^S.card * PowerSeries.C ((-1)^S.card * minorValue M S) := by
  rw [finiteZeta,det_one_sub_smul_eq_sum_minors]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Matrix.submatrix_map,minorValue,map_mul,map_pow,map_neg,map_one,RingHom.map_det,
    RingHom.mapMatrix_apply,neg_pow,mul_assoc,mul_left_comm]

theorem finiteZeta_coeff (M : Matrix I I A) (k : ℕ) :
    PowerSeries.coeff k (finiteZeta M) =
      ∑ S : Finset I, if S.card = k then (-1)^k * minorValue M S else 0 := by
  rw [finiteZeta_sum,map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [PowerSeries.coeff_X_pow_mul',PowerSeries.coeff_C]
  by_cases he : S.card = k
  · simp [he]
  split_ifs <;> first | rfl | omega
end

theorem weighted_det {w b : I → ℝ} {R : ℝ} (hw : ∀ i, 0 < w i)
    (hb : ∀ i, 0 ≤ b i) (hr : 0 < R) {M : Matrix I I ℂ_[p]}
    (he : ∀ i j, ‖M i j‖ * R * w i ≤ b i * w j) :
    ‖M.det‖ * R^Fintype.card I ≤ ∏ i, b i := by
  rw [Matrix.det_apply']
  refine norm_sum_mul_le (by positivity) (Finset.prod_nonneg (fun i _ => hb i)) ?_
  intro σ _
  rw [norm_mul,norm_sign_cast,one_mul,norm_prod]
  apply le_of_mul_le_mul_right _ (Finset.prod_pos (s:=univ) (fun i _ => hw i))
  have hh := Finset.prod_le_prod₀ (s:=univ)
    (fun i _ => mul_nonneg (mul_nonneg (norm_nonneg _) hr.le) (hw (σ i)).le)
    (fun i _ => he (σ i) i)
  simp only [Finset.prod_mul_distrib,Equiv.prod_comp σ w,Equiv.prod_comp σ b,Finset.prod_const,
    card_univ] at hh
  exact hh

theorem finiteZeta_cap {w : I → ℝ} {R : ℝ} (hw : ∀ i, 0 < w i)
    (hr : 1 ≤ R) {M : Matrix I I ℂ_[p]} {S : Finset I}
    (he : ∀ i j, ‖M i j‖ * R * w i ≤ (if i ∈ S then R^2 else 1) * w j) :
    capSeries (finiteZeta M) R (R^(2*S.card)) := by
  have hR := zero_lt_one.trans_le hr
  intro k
  dsimp only
  rw [finiteZeta_coeff]
  refine norm_sum_mul_le (by positivity) (by positivity) fun T _ => ?_
  split
  · rename_i ht
    subst k
    rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    have hd := weighted_det (I:=T) (w:=fun i => w i.val)
      (b:=fun i => if i.val ∈ S then R^2 else 1)
      (M:=M.submatrix (Subtype.val : T → I) Subtype.val)
      (fun i => hw i) (fun _ => by split <;> positivity) hR (fun i j => he i j)
    rw [Fintype.card_coe,← Finset.prod_subtype T (fun i => Iff.rfl) (fun i => if i ∈ S then R^2 else 1),
      ← Finset.prod_filter,Finset.prod_const,← pow_mul] at hd
    exact hd.trans (pow_le_pow_right₀ hr (Nat.mul_le_mul_left 2 (Finset.card_le_card
      (fun i hi => (mem_filter.mp hi).2))))
  · rw [norm_zero,zero_mul]
    positivity

end

section

variable {p : ℕ} [Fact p.Prime]
variable {I : Type} [Fintype I] [DecidableEq I]

variable {d : ℕ}

def sampleZeta {A : Type} [CommRing A] (F : PS A) (d : ℕ) : PS A :=
  PowerSeries.mk (fun n => PowerSeries.coeff (d*n) F)

theorem sample_logs {A : Type} [Field A] [CharZero A]
    {F : PS A} {U V : ℕ → A} (h : IsZeta U F) (hd : 1 ≤ d)
    (h0 : ∀ k, ¬ d ∣ k → U k = 0) (hdv : ∀ k, 1 ≤ k → U (d*k) = d * V k) :
    IsZeta V (sampleZeta F d) := by
  apply IsZeta.of_coeff
  · rw [sampleZeta,PowerSeries.coeff_mk,mul_zero,PowerSeries.coeff_zero_eq_constantCoeff,h.1]
  intro k
  have he := congrArg (PowerSeries.coeff (d*k)) h.2
  rw [euler_derivative,logs_mul_coeff,Nat.cast_mul,mul_assoc] at he
  simp only [sampleZeta,PowerSeries.coeff_mk]
  apply mul_left_cancel₀ (show (d:A) ≠ 0 by exact_mod_cast (by omega : d ≠ 0))
  rw [he,Finset.mul_sum]
  have hs : ∑ i ∈ Icc 1 (d*k), U i * PowerSeries.coeff (d*k-i) F =
      ∑ i ∈ (Icc 1 (d*k)).filter (fun i => d ∣ i), U i * PowerSeries.coeff (d*k-i) F := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni => ?_
    rw [h0 i (fun hdi => hni (mem_filter.mpr ⟨hi,hdi⟩)),zero_mul]
  rw [hs]
  symm
  refine Finset.sum_bij (fun i _ => d*i) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd h1,Nat.mul_le_mul_left d h2⟩,
      dvd_mul_right _ _⟩
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left hd h
  · intro i hi
    obtain ⟨hi,⟨j,rfl⟩⟩ := mem_filter.mp hi
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    exact ⟨j,mem_Icc.mpr ⟨Nat.pos_of_ne_zero (by intro h; simp [h] at h1),
      le_of_mul_le_mul_left h2 hd⟩,rfl⟩
  · intro i hi
    rw [hdv i (mem_Icc.mp hi).1,Nat.mul_sub,mul_assoc]

theorem sample_cap {F : PS ℂ_[p]} {R : ℝ} {L : ℕ} (hr : 1 ≤ R)
    {m : ℕ} (hm : m ≤ d*L) (h : capSeries F R (R^m)) :
    capSeries (sampleZeta F d) (R^d) ((R^d)^L) := by
  intro k
  simp only [sampleZeta,PowerSeries.coeff_mk,← pow_mul]
  exact (h (d*k)).trans (pow_le_pow_right₀ hr hm)

theorem signed_trace_zeta (M : Matrix I I ℂ_[p]) (hd : 1 ≤ d) {T : ℕ → ℂ_[p]}
    (h0 : ∀ k, ¬ d ∣ k → (M^k).trace = 0) (hdv : ∀ k, 1 ≤ k → (M^(d*k)).trace = d * T k) :
    IsZeta (fun k => -T k) (sampleZeta (finiteZeta M) d) := by
  apply sample_logs (matrixZeta M) hd
  · intro k hk
    simp [h0 k hk]
  intro k hk
  rw [hdv k hk,mul_neg]

end

section

variable {p : ℕ} [Fact p.Prime]
variable {I : Type} [Fintype I] [DecidableEq I]

section

variable {A : Type} [Monoid A]

def forward (F : ℕ → A) : ℕ → A
  | 0 => 1
  | n+1 => F n * forward F n

theorem forward_add (F : ℕ → A) (k n : ℕ) :
    forward F (k+n) = forward (fun i => F (k+i)) n * forward F k := by
  induction n with
  | zero => simp [forward]
  | succ n ih => rw [← Nat.add_assoc,forward,ih,forward,mul_assoc]

theorem forward_rep (F : ℕ → A) (d : ℕ) (h : ∀ j, F (d+j) = F j) (s : ℕ) :
    forward F (d*s) = (forward F d)^s := by
  induction s with
  | zero => simp [forward]
  | succ s ih =>
    rw [Nat.mul_succ, Nat.add_comm,forward_add,funext h,ih,pow_succ]

end

variable {d : ℕ} [NeZero d] {R : Type} [CommRing R]

def cycleMatrix (F : ZMod d → Matrix I I R) :
    Matrix (ZMod d × I) (ZMod d × I) R :=
  Matrix.of fun i j => if i.1 = j.1+1 then F j.1 i.2 j.2 else 0

theorem cycleMatrix_pow (F : ZMod d → Matrix I I R) (n : ℕ)
    (i j : I) (a b : ZMod d) :
    (cycleMatrix F ^ n) (a,i) (b,j) =
      if a = b + (n : ZMod d) then forward (fun k => F (b+k)) n i j else 0 := by
  induction n generalizing i a with
  | zero =>
    by_cases h : a = b <;> simp [h,forward,Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply,Fintype.sum_prod_type,
      Finset.sum_eq_single_of_mem (b+n) (mem_univ _)]
    · simp only [ih,ite_true]
      simp only [cycleMatrix,Matrix.of_apply,ite_mul,zero_mul]
      rw [Nat.cast_succ,← add_assoc,forward,Matrix.mul_apply,Finset.sum_ite_irrel,Finset.sum_const_zero]
    intro c _ hc
    exact Finset.sum_eq_zero fun k _ => by rw [ih,ite_eq_right hc,mul_zero]

theorem cycle_shift (F : ZMod d → Matrix I I R) {n : ℕ}
    (hn : d ∣ n) (b : ZMod d) :
    (forward (fun k => F (b+k)) n).trace = (forward (fun k => F k) n).trace := by
  have hs (a : ZMod d) : (forward (fun k => F (a+1+k)) n).trace =
      (forward (fun k => F (a+k)) n).trace := by
    cases n with
    | zero => rfl
    | succ n =>
      have hv : a+1+n = a := by
        rw [add_assoc,add_comm 1,← Nat.cast_succ,(ZMod.natCast_eq_zero_iff _ _).mpr hn,add_zero]
      rw [forward,hv,Matrix.trace_mul_comm]
      conv_rhs => rw [Nat.add_comm n 1,forward_add]
      simp only [Nat.cast_add,Nat.cast_one,← add_assoc,forward,
        Nat.cast_zero,add_zero,mul_one]
  have he (m : ℕ) : (forward (fun k => F ((m:ZMod d)+k)) n).trace =
      (forward (fun k => F k) n).trace := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ,hs,ih]
  simpa only [ZMod.natCast_zmod_val] using he b.val

theorem cycle_trace (F : ZMod d → Matrix I I R) (n : ℕ) :
    (cycleMatrix F ^ n).trace =
      if d ∣ n then (d:R) * (forward (fun k => F k) n).trace else 0 := by
  rw [Matrix.trace,Fintype.sum_prod_type]
  simp only [Matrix.diag_apply,cycleMatrix_pow]
  split
  · rename_i hn
    have he := (ZMod.natCast_eq_zero_iff n d).mpr hn
    simp only [he,add_zero]
    change (∑ b : ZMod d, (forward (fun k => F (b+k)) n).trace) = _
    simp only [cycle_shift _ hn,Finset.sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  · rename_i hn
    have he := (ZMod.natCast_eq_zero_iff n d).not.mpr hn
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun i _ =>
      ite_eq_right (fun hh => he (add_left_cancel (hh.symm.trans (add_zero b).symm)))

end

section

variable {p : ℕ} [Fact p.Prime]
variable {I : Type} [Fintype I] [DecidableEq I]

variable {d : ℕ} [NeZero d]

def phaseBound (F : ZMod d → Matrix I I ℂ_[p]) (R : ℝ) (L : ℕ) : Prop :=
  ∃ (w : I → ℝ) (S : Finset I), (∀ i, 0 < w i) ∧ 2*S.card ≤ L ∧
    ∀ b i j, ‖F b i j‖ * R * w i ≤ (if i ∈ S then R^2 else 1) * w j

theorem phaseZeta {F : ZMod d → Matrix I I ℂ_[p]} {R : ℝ} {L : ℕ}
    (hr : 1 ≤ R) (hb : phaseBound F R L) :
    ∃ G : PS ℂ_[p], IsZeta (fun s => -(forward (fun k => F k) (d*s)).trace) G ∧
      capSeries G (R^d) ((R^d)^L) := by
  refine ⟨sampleZeta (finiteZeta (cycleMatrix F)) d,
    signed_trace_zeta _ (NeZero.pos d) ?_ ?_,?_⟩
  · intro k hk
    rw [cycle_trace,ite_eq_right hk]
  · intro k _
    rw [cycle_trace,ite_eq_left (dvd_mul_right _ _)]
  obtain ⟨w,S,hw,hS,h⟩ := hb
  let U := (univ : Finset (ZMod d)) ×ˢ S
  have hU : 2*U.card ≤ d*L := by
    dsimp only [U]
    rw [card_product,card_univ,ZMod.card,mul_left_comm]
    exact Nat.mul_le_mul_left _ hS
  refine sample_cap hr hU (finiteZeta_cap (w:=fun x => w x.2) (S:=U) (fun x => hw x.2) hr ?_)
  rintro ⟨a,i⟩ ⟨b,j⟩
  simp only [cycleMatrix,Matrix.of_apply,U,mem_product,mem_univ,true_and]
  split
  · exact h b i j
  rw [norm_zero,zero_mul,zero_mul]
  exact mul_nonneg (by split <;> positivity) (hw j).le

end

/- Encode finite sums and products with their transition data. -/

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

structure Batch (J R : Type) where
  α : Type
  s : Finset α
  a : α → R
  v : α → Lattice J

namespace Batch

def atom (v : Lattice J) (a : R) : Batch J R := ⟨Unit, univ, fun _ => a, fun _ => v⟩

def zero (J R : Type) [Zero R] : Batch J R :=
  ⟨Unit,∅,fun _ => 0,fun _ => 0⟩

def sum {I : Type} (s : Finset I) (B : I → Batch J R) : Batch J R :=
  ⟨Σ i, (B i).α,s.sigma (fun i => (B i).s),fun u => (B u.1).a u.2,fun u => (B u.1).v u.2⟩

def map {S : Type} (B : Batch J R) (f : R → S) : Batch J S := ⟨B.α,B.s,f ∘ B.a,B.v⟩

def joint [Mul R] (A B : Batch J R) (r : ℕ) : Batch J R :=
  ⟨A.α × B.α, A.s ×ˢ B.s,fun u => A.a u.1 * B.a u.2,fun u => r • A.v u.1 + B.v u.2⟩

def entry [Fintype J] [AddCommMonoid R] (A : Batch J R) (q : ℕ) (i j : Lattice J) :=
  ∑ u ∈ A.s, if q • i = j + A.v u then A.a u else 0

def fold [Monoid R] (B : ℕ → Batch J R) (p : ℕ) : ℕ → Batch J R
  | 0 => atom 0 1
  | n+1 => (B n).joint (fold B p n) (p^n)

section Eval
variable [Fintype J] [Semiring R] [Algebra ℂ_[p] R]

def value (A : Batch J R) (z : J → ℂ_[p]) : R :=
  ∑ u ∈ A.s, monValue (A.v u) z • A.a u

theorem value_atom (z : J → ℂ_[p]) (v : Lattice J) (a : R) :
    (atom v a).value z = monValue v z • a := by simp [atom,value]

theorem value_sum {I : Type} (s : Finset I) (B : I → Batch J R) (z : J → ℂ_[p]) :
    (sum s B).value z = ∑ i ∈ s, (B i).value z := by
  rw [value,sum,Finset.sum_sigma]
  rfl

theorem value_joint (A B : Batch J R) (r : ℕ) (z : J → ℂ_[p]) :
    (A.joint B r).value z = A.value (fun j => z j ^ r) * B.value z := by
  simp only [joint,value,Finset.sum_product,Finset.sum_mul]
  simp only [Finset.mul_sum,monValue_add,monValue_pow,smul_mul_assoc,mul_smul_comm,mul_smul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem value_fold (B : ℕ → Batch J R) (n : ℕ) (z : J → ℂ_[p]) :
    (fold B p n).value z = forward (fun k => (B k).value (fun j => z j^(p^k))) n := by
  induction n with
  | zero => simp [fold,forward,value_atom,monValue]
  | succ n ih => rw [fold,value_joint,ih,forward]

end Eval

end Batch

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable [Fintype J]

structure Gate (J : Type) where
  ok : Lattice J → Prop
  first : ok 0
  plus : ∀ {a b}, ok a → ok b → ok (a+b)
  scale : ∀ {a} {n : ℕ}, 0 < n → (ok (n • a) ↔ ok a)
  bound : ℕ

def checkMask (A : Finset J) (i : Lattice J) := ∀ j ∈ A, 0 < i j

def Gate.window (G : Gate J) (A : Finset J) : Finset (Lattice J) :=
  (Finset.Iic (fun _ => G.bound)).filter (fun i => G.ok i ∧ height i ≤ G.bound ∧ checkMask A i)

theorem in_window {G : Gate J} {A : Finset J} {i : Lattice J} :
    i ∈ G.window A ↔ G.ok i ∧ height i ≤ G.bound ∧ checkMask A i := by
  rw [Gate.window,Finset.mem_filter,Finset.mem_Iic]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  exact fun j => (Finset.single_le_sum (f:=i) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans h.2.1

def Batch.fits (G : Gate J) (B : Batch J R) : Prop :=
  ∀ u ∈ B.s, G.ok (B.v u) ∧ height (B.v u) ≤ G.bound

theorem Batch.fold_support [Monoid R] {G : Gate J} {B : ℕ → Batch J R}
    {q : ℕ} (hq : 2 ≤ q) (hB : ∀ i, (B i).fits G) (n : ℕ) :
    ∀ u ∈ (fold B q n).s, G.ok ((fold B q n).v u) ∧
      height ((fold B q n).v u) ≤ (q^n-1)*G.bound := by
  induction n with
  | zero =>
    intro u _
    exact ⟨G.first,by simp [fold,atom,height_zero]⟩
  | succ n ih =>
    simp only [fold,joint]
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain ⟨h1,h2⟩ := hB n a ha
    obtain ⟨h3,h4⟩ := ih b hb
    have hpos : 1 ≤ q^n := one_le_pow₀ (by omega)
    refine ⟨G.plus ((G.scale hpos).mpr h1) h3,?_⟩
    rw [height_add,height_smul]
    refine (Nat.add_le_add (Nat.mul_le_mul_left _ h2) h4).trans ?_
    rw [← Nat.add_mul, pow_succ]
    exact Nat.mul_le_mul_right _ (by have := Nat.mul_le_mul_left (q^n) hq; omega)

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable [Fintype J] [Semiring R]
variable {G : Gate J} {A : Finset J} {r q : ℕ}

theorem relay (a b : R) {i j u v : Lattice J} (hr : 0 < r)
    (hj : j ∈ G.window A) (hv : G.ok v ∧ height v ≤ (r-1)*G.bound) :
    (∑ k ∈ G.window A, (if q • i = k + u then a else 0) *
      (if r • k = j + v then b else 0)) =
        if (r*q) • i = j + (r • u + v) then a*b else 0 := by
  let k := q • i - u
  rw [Finset.sum_eq_single k]
  · have he : q • i = k+u ∧ r • k = j+v ↔ (r*q) • i = j + (r • u + v) := by
      rw [balance_lattice hr]
      exact and_iff_right rfl
    rw [ite_mul,mul_ite,zero_mul,mul_zero]
    simp only [← ite_and]
    exact if_congr he rfl rfl
  · intro l _ hl
    by_cases h : q • i = l+u
    · have he : k = l := by dsimp only [k]; rw [h,add_tsub_cancel_right]
      exact False.elim (hl he.symm)
    rw [ite_eq_right h,zero_mul]
  · intro h
    suffices hn : ¬ r • k = j+v by rw [ite_eq_right hn,mul_zero]
    intro hv'
    apply h
    obtain ⟨h1,h2,h3⟩ := in_window.mp hj
    refine in_window.mpr ⟨(G.scale hr).mp (by rw [hv']; exact G.plus h1 hv.1),?_,?_⟩
    · have ht := congrArg height hv'
      rw [height_smul,height_add] at ht
      apply le_of_mul_le_mul_left _ hr
      rw [ht]
      refine (Nat.add_le_add h2 hv.2).trans_eq ?_
      conv_lhs => lhs; rw [← one_mul G.bound]
      rw [← Nat.add_mul,show 1+(r-1) = r by omega]
    intro t ht
    have hc := congrFun hv' t
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul] at hc
    exact Nat.pos_of_ne_zero fun hk => by
      have := h3 t ht
      rw [hk,mul_zero] at hc
      omega

namespace Batch

def transfer (G : Gate J) (A : Finset J) (q : ℕ) (B : Batch J R) :
    Matrix (G.window A) (G.window A) R := Matrix.of fun i j => B.entry q i.val j.val

theorem entry_joint (B C : Batch J R) (i j : Lattice J) (hr : 0 < r)
    (hj : j ∈ G.window A) (hv : ∀ u ∈ C.s, G.ok (C.v u) ∧ height (C.v u) ≤ (r-1)*G.bound) :
    (∑ k ∈ G.window A, B.entry q i k * C.entry r k j) = (B.joint C r).entry (r*q) i j := by
  unfold entry
  simp only [joint,Finset.sum_product,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v h => relay (q:=q) (i:=i) (u:=B.v u)
    (v:=C.v v) (B.a u) (C.a v) hr hj (hv v h)

theorem transfer_joint (B C : Batch J R) (hr : 0 < r)
    (hv : ∀ u ∈ C.s, G.ok (C.v u) ∧ height (C.v u) ≤ (r-1)*G.bound) :
    transfer G A q B * transfer G A r C = transfer G A (r*q) (B.joint C r) := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k : G.window A, B.entry q i.val k.val * C.entry r k.val j.val) = _
  rw [← Finset.sum_subtype (G.window A) (fun _ => Iff.rfl)
    (fun k => B.entry q i.val k * C.entry r k j.val)]
  exact entry_joint B C _ _ hr j.property hv

theorem transfer_fold {B : ℕ → Batch J R} (hq : 2 ≤ q) (h : ∀ i, (B i).fits G) (n : ℕ) :
    forward (fun k => transfer G A q (B k)) n = transfer G A (q^n) (fold B q n) := by
  induction n with
  | zero =>
    ext i j
    rw [forward, Matrix.one_apply]
    simp only [transfer,fold,entry,atom,Matrix.of_apply,pow_zero,one_smul,add_zero,
      Subtype.val_inj,Fintype.sum_unique]
  | succ n ih =>
    rw [forward,ih,fold,pow_succ]
    exact transfer_joint _ _ (one_le_pow₀ (show 1 ≤ q by omega)) (fold_support hq h n)

end Batch

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable {d s : ℕ}

def allLift (x : FExt p d s) : ℂ_[p] := teichLift p x.1

theorem sum_allLift (hd : 1 ≤ d) (hs : 1 ≤ s) (k : ℕ) :
    (∑ x : FExt p d s, allLift x ^ k) =
      if p^(d*s)-1 ∣ k then (if 0 < k then -1 else 0) + ((p^(d*s) : ℕ) : ℂ_[p]) else 0 := by
  have he : (∑ x ∈ univ.erase (0 : FExt p d s), allLift x ^ k) =
      ∑ u : (FExt p d s)ˣ, unitLift u ^ k := by
    symm
    refine Finset.sum_bij (fun u _ => u.val) (fun u _ =>
      mem_erase.mpr ⟨u.ne_zero,mem_univ _⟩) (fun _ _ _ _ h => Units.ext h) ?_ (fun _ _ => rfl)
    exact fun a ha => ⟨Units.mk0 _ (mem_erase.mp ha).1,mem_univ _,rfl⟩
  rw [← Finset.add_sum_erase _ _ (mem_univ 0),he,sum_unitLift hd hs]
  have hz : allLift (0 : FExt p d s) = 0 := teichLift_zero
  have hq : 1 ≤ p^(d*s) := le_trans (by decide) (field_ge hd hs)
  rw [hz,Nat.cast_sub hq,Nat.cast_one]
  by_cases hk : k = 0
  · simp [hk]
  rw [zero_pow hk,zero_add,ite_eq_left (Nat.pos_of_ne_zero hk)]
  rw [sub_eq_neg_add]

variable [Fintype J]

def maskCoeff (A : Finset J) (Q : ℂ_[p]) := (-1:ℂ_[p]) ^ A.card * Q^(Fintype.card J - A.card)

theorem sum_liftMon (hd : 1 ≤ d) (hs : 1 ≤ s) (v : Lattice J) :
    (∑ x : J → FExt p d s, monValue v (fun j => allLift (x j))) =
      ∑ A : Finset J, if (∀ j, p^(d*s)-1 ∣ v j) ∧ checkMask A v then
        maskCoeff A ((p^(d*s) : ℕ) : ℂ_[p]) else 0 := by
  unfold monValue
  rw [← Fintype.prod_sum (fun j (a : FExt p d s) => allLift a ^ v j)]
  simp_rw [sum_allLift hd hs]
  by_cases h : ∀ j, p^(d*s)-1 ∣ v j
  · simp only [h,ite_true,implies_true,true_and]
    rw [Finset.prod_add (fun j => if 0 < v j then (-1:ℂ_[p]) else 0) (fun _ => ((p^(d*s) : ℕ) : ℂ_[p])),Finset.powerset_univ]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hm : checkMask A v
    · rw [ite_eq_left hm]
      rw [prod_congr (s₂:=A) (g:=fun _ => (-1:ℂ_[p])) rfl (fun j hj => ite_eq_left (hm j hj))]
      simp [maskCoeff,card_sdiff_of_subset (subset_univ A)]
    rw [ite_eq_right hm]
    unfold checkMask at hm
    push Not at hm
    obtain ⟨j,hj,hj'⟩ := hm
    rw [Finset.prod_eq_zero hj (ite_eq_right (not_lt.mpr hj')),zero_mul]
  simp only [h,false_and,ite_false,Finset.sum_const_zero]
  push Not at h
  obtain ⟨j,hj⟩ := h
  exact Finset.prod_eq_zero (mem_univ j) (ite_eq_right hj)

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable [Fintype J] {G : Gate J} {A : Finset J} {Q : ℕ}

theorem diag_exists (hQ : 2 ≤ Q) (v : Lattice J)
    (h : G.ok v ∧ height v ≤ (Q-1)*G.bound) (hv : ∀ j, Q-1 ∣ v j) :
    (fun j => v j / (Q-1)) ∈ G.window A ↔ checkMask A v := by
  let i := fun j => v j / (Q-1)
  have hr : 0 < Q-1 := by omega
  have he : (Q-1) • i = v := by
    ext j
    exact Nat.mul_div_cancel' (hv j)
  have hb : height i ≤ G.bound := by
    apply le_of_mul_le_mul_left _ hr
    rw [← height_smul,he]
    exact h.2
  rw [in_window]
  have ho : G.ok i := (G.scale hr).mp (by rw [he]; exact h.1)
  change G.ok i ∧ height i ≤ G.bound ∧ checkMask A i ↔ checkMask A v
  rw [and_iff_right ho,and_iff_right hb,← he]
  simp [checkMask,Nat.mul_pos_iff_of_pos_left hr]

variable [Semiring R]

theorem diag_batch (hQ : 2 ≤ Q) (v : Lattice J) (a : R)
    (h : G.ok v ∧ height v ≤ (Q-1)*G.bound) :
    (∑ i ∈ G.window A, if Q • i = i+v then a else 0) =
      if (∀ j, Q-1 ∣ v j) ∧ checkMask A v then a else 0 := by
  simp_rw [diagonal_condition hQ]
  by_cases hv : ∀ j, Q-1 ∣ v j
  · simp only [and_iff_left hv,and_iff_right hv]
    rw [Finset.sum_ite_eq]
    exact if_congr (diag_exists hQ v h hv) rfl rfl
  simp only [hv,and_false,false_and,ite_false,Finset.sum_const_zero]

theorem Batch.transfer_trace (hQ : 2 ≤ Q) (B : Batch J R)
    (h : ∀ u ∈ B.s, G.ok (B.v u) ∧ height (B.v u) ≤ (Q-1)*G.bound) :
    (transfer G A Q B).trace = ∑ u ∈ B.s,
      if (∀ j, Q-1 ∣ B.v u j) ∧ checkMask A (B.v u) then B.a u else 0 := by
  change (∑ i : G.window A, B.entry Q i.val i.val) = _
  rw [← Finset.sum_subtype (G.window A) (fun _ => Iff.rfl) (fun i => B.entry Q i i)]
  unfold entry
  rw [Finset.sum_comm]
  exact sum_congr rfl (fun u hu => diag_batch hQ _ _ (h u hu))

variable {d s : ℕ} [Algebra ℂ_[p] R]

theorem Batch.sum_mask (hd : 1 ≤ d) (hs : 1 ≤ s) (B : Batch J R)
    (h : ∀ u ∈ B.s, G.ok (B.v u) ∧ height (B.v u) ≤ (p^(d*s)-1)*G.bound) :
    (∑ x : J → FExt p d s, B.value (fun j => allLift (x j))) =
      ∑ A, maskCoeff A ((p^(d*s) : ℕ) : ℂ_[p]) • (transfer G A (p^(d*s)) B).trace := by
  unfold value
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul,sum_liftMon hd hs, Finset.sum_smul,
    transfer_trace (field_ge (p:=p) hd hs) B h,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun u _ => ?_
  split <;> simp

theorem Batch.sum_forward (hd : 1 ≤ d) (hs : 1 ≤ s) {B : ℕ → Batch J R}
    (h : ∀ i, (B i).fits G) :
    (∑ x : J → FExt p d s,
      forward (fun k => (B k).value (fun j => allLift (x j)^(p^k))) (d*s)) =
      ∑ A, maskCoeff A ((p^(d*s) : ℕ) : ℂ_[p]) •
        (forward (fun k => transfer G A p (B k)) (d*s)).trace := by
  have hp := (Fact.out (p:=p.Prime)).two_le
  simp_rw [← value_fold, transfer_fold hp h]
  exact sum_mask hd hs _ (fold_support hp h _)

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable {I H : Type} [Fintype I] [Fintype H] [Semiring R]

def collapse (M : Matrix H H (Matrix I I R)) : Matrix (H × I) (H × I) R :=
  Matrix.of fun x y => M x.1 y.1 x.2 y.2

theorem collapse_mul (M N : Matrix H H (Matrix I I R)) :
    collapse (M*N) = collapse M * collapse N := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [collapse,Matrix.of_apply,Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type]

theorem collapse_trace (M : Matrix H H (Matrix I I R)) :
    (collapse M).trace = M.trace.trace := by
  simp only [Matrix.trace,Matrix.diag_apply,collapse,Matrix.of_apply,Fintype.sum_prod_type,Matrix.sum_apply]
  rw [Finset.sum_comm]

variable [DecidableEq I] [DecidableEq H]

theorem collapse_forward (F : ℕ → Matrix H H (Matrix I I R)) (n : ℕ) :
    collapse (forward F n) = forward (fun k => collapse (F k)) n := by
  induction n with
  | zero =>
    ext ⟨i,a⟩ ⟨j,b⟩
    by_cases h : i = j <;> simp [collapse,forward,Matrix.one_apply,h]
  | succ n ih => rw [forward,forward,collapse_mul,ih]

theorem forward_smul {S : Type} [CommSemiring S] [Algebra S R] (c : S) (F : ℕ → R) (n : ℕ) :
    forward (fun i => c • F i) n = c^n • forward F n := by
  induction n with
  | zero => simp [forward]
  | succ n ih =>
    rw [forward,forward,ih,smul_mul_assoc,mul_smul_comm,smul_smul,pow_succ']

variable [Fintype J] {d s : ℕ} {G : Gate J}

def Batch.phase (G : Gate J) (A : Finset J) (B : Batch J (Matrix I I ℂ_[p])) :=
  ((p:ℂ_[p])^(Fintype.card J - A.card)) • collapse (transfer G A p B)

theorem Batch.sum_trace (hd : 1 ≤ d) (hs : 1 ≤ s) {B : ℕ → Batch J (Matrix I I ℂ_[p])}
    (h : ∀ i, (B i).fits G) :
    (∑ x : J → FExt p d s,
      (forward (fun k => (B k).value (fun j => allLift (x j)^(p^k))) (d*s)).trace) =
      ∑ A, (-1:ℂ_[p])^A.card * (forward (fun k => phase G A (B k)) (d*s)).trace := by
  rw [← Matrix.trace_sum, sum_forward hd hs h,Matrix.trace_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp only [phase,forward_smul,← collapse_forward,Matrix.trace_smul,collapse_trace,smul_eq_mul,
    maskCoeff,Nat.cast_pow,← pow_mul,mul_assoc]
  rw [Nat.mul_comm (Fintype.card J - A.card),Nat.mul_assoc]

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

def orderBound (a : ℂ_[p]) (c : ℝ) : Prop := ‖a‖ ≤ (p:ℝ)^(-c)

theorem prime_real_lower (p : ℕ) [Fact p.Prime] : 1 < (p:ℝ) := by
  exact_mod_cast (Fact.out (p:=p.Prime)).one_lt

theorem prime_real_pos (p : ℕ) [Fact p.Prime] : 0 < (p:ℝ) :=
  zero_lt_one.trans (prime_real_lower p)

namespace orderBound

variable {x y : ℂ_[p]} {u v : ℝ}

theorem mono (h : orderBound x u) (hc : v ≤ u) : orderBound x v :=
  le_trans h (Real.rpow_le_rpow_of_exponent_le (prime_real_lower p).le (neg_le_neg hc))

theorem zero (c : ℝ) : orderBound (0 : ℂ_[p]) c := by
  unfold orderBound
  rw [norm_zero]
  positivity

theorem at_zero (h : ‖x‖ ≤ 1) : orderBound x 0 := by simpa [orderBound]

theorem one : orderBound (1 : ℂ_[p]) 0 := at_zero (le_of_eq norm_one)

theorem intCast (n : ℤ) : orderBound (n : ℂ_[p]) 0 :=
  at_zero (norm_intCast_padicComplex_le_one n)

theorem prime_pow (k : ℕ) : orderBound ((p : ℂ_[p])^k) k := by
  unfold orderBound
  rw [norm_pow,norm_p_padicComplex,Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_natCast,inv_pow]

theorem prime_inv : orderBound (p : ℂ_[p])⁻¹ (-1) := by
  simp [orderBound,norm_p_padicComplex]

theorem mul (hx : orderBound x u) (hy : orderBound y v) : orderBound (x*y) (u+v) := by
  unfold orderBound at *
  rw [norm_mul,neg_add,Real.rpow_add (prime_real_pos p)]
  exact mul_le_mul hx hy (norm_nonneg _) (by positivity)

theorem sum {I : Type} {s : Finset I} {f : I → ℂ_[p]}
    (h : ∀ i ∈ s, orderBound (f i) u) : orderBound (∑ i ∈ s, f i) u :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) h

end orderBound

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable [Fintype J]

def cost (p : ℕ) (v : Lattice J) := (height v:ℝ)/(6*((p:ℝ)-1))

def Envelope (F : (J → ℂ_[p]) → ℂ_[p]) (c : ℝ) : Prop :=
  ∃ B : Batch J ℂ_[p], (∀ z, F z = B.value z) ∧
    ∀ i ∈ B.s, orderBound (B.a i) (c + cost p (B.v i))

namespace Envelope

variable {F H : (J → ℂ_[p]) → ℂ_[p]} {c u : ℝ}

theorem congr (h : Envelope F c) (e : ∀ z, H z = F z) : Envelope H c :=
  (funext e).symm ▸ h

theorem single {v : Lattice J} {a : ℂ_[p]} (h : orderBound a (c + cost p v)) :
    Envelope (fun z => monValue v z * a) c :=
  ⟨.atom v a,fun z => by rw [Batch.value_atom,smul_eq_mul],fun _ _ => h⟩

theorem const {a : ℂ_[p]} (h : orderBound a c) :
    Envelope (fun _ : J → ℂ_[p] => a) c := by
  apply congr (F:=fun z => monValue (0 : Lattice J) z * a)
  · exact single (by simpa [cost,height_zero] using h)
  intro z
  simp [monValue]

theorem zero (c : ℝ) : Envelope (fun _ : J → ℂ_[p] => (0:ℂ_[p])) c :=
  const (orderBound.zero _)

theorem one : Envelope (fun _ : J → ℂ_[p] => (1:ℂ_[p])) 0 :=
  const orderBound.one

theorem mul (hF : Envelope F c) (hH : Envelope H u) :
    Envelope (fun z => F z * H z) (c+u) := by
  obtain ⟨B,hB,hb⟩ := hF
  obtain ⟨C,hC,hc⟩ := hH
  refine ⟨B.joint C 1,fun z => by simp [Batch.value_joint,hB,hC],?_⟩
  rintro ⟨i,j⟩ h
  obtain ⟨hi,hj⟩ := mem_product.mp h
  apply ((hb i hi).mul (hc j hj)).mono
  simp only [Batch.joint,one_smul,cost,height_add,Nat.cast_add]
  exact le_of_eq (by ring)

theorem scale {a : ℂ_[p]} (h : Envelope F c) (ha : orderBound a u) :
    Envelope (fun z => a * F z) (u+c) := (const ha).mul h

theorem sum {I : Type} (s : Finset I) (f : I → (J → ℂ_[p]) → ℂ_[p])
    (h : ∀ i ∈ s, Envelope (f i) c) : Envelope (fun z => ∑ i ∈ s, f i z) c := by
  let _ : Nonempty (Batch J ℂ_[p]) := ⟨Batch.zero _ _⟩
  unfold Envelope at h
  choose! B hB hb using h
  refine ⟨Batch.sum s B,fun z => ?_,?_⟩
  · rw [Batch.value_sum]
    exact Finset.sum_congr rfl (fun i hi => hB i hi z)
  rintro ⟨i,j⟩ h
  obtain ⟨hi,hj⟩ := mem_sigma.mp h
  exact hb i hi j hj

theorem prod {I : Type} (s : Finset I) (f : I → (J → ℂ_[p]) → ℂ_[p]) (w : I → ℝ)
    (h : ∀ i ∈ s, Envelope (f i) (w i)) :
    Envelope (fun z => ∏ i ∈ s, f i z) (∑ i ∈ s, w i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (one (p:=p) (J:=J))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi,Finset.prod_insert hi]
    exact (h _ (mem_insert_self _ _)).mul (ih fun j hj => h _ (mem_insert_of_mem hj))

end Envelope

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable {I : Type} [Fintype J] [Fintype I] [DecidableEq I]

def certifies (B : Batch J (Matrix I I ℂ_[p])) (u : I → I → ℝ) :=
  ∀ k ∈ B.s, ∀ i j, orderBound (B.a k i j) (u i j + cost p (B.v k))

def Batch.matrix (T : I → I → Batch J ℂ_[p]) : Batch J (Matrix I I ℂ_[p]) :=
  Batch.sum univ (fun i => Batch.sum univ (fun j =>
    (T i j).map (fun a => Matrix.single i j a)))

theorem Batch.value_matrix (T : I → I → Batch J ℂ_[p]) (z : J → ℂ_[p]) (i j : I) :
    (matrix T).value z i j = (T i j).value z := by
  simp only [matrix,value_sum,Matrix.sum_apply]
  rw [Finset.sum_eq_single_of_mem i (mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem j (mem_univ _)]
    · simp [value,map,Matrix.sum_apply]
    intro b _ hb
    simp [value,map,Matrix.sum_apply,hb]
  intro a _ ha
  simp [value,map,Matrix.sum_apply,ha]

theorem matrix_envelope {F : (J → ℂ_[p]) → Matrix I I ℂ_[p]} {u : I → I → ℝ}
    (h : ∀ i j, Envelope (fun z => F z i j) (u i j)) :
    ∃ B : Batch J (Matrix I I ℂ_[p]), (∀ z, F z = B.value z) ∧ certifies B u := by
  unfold Envelope at h
  choose T ht hT using h
  refine ⟨Batch.matrix T,fun z => ?_,?_⟩
  · ext i j
    rw [Batch.value_matrix]
    exact ht i j z
  rintro ⟨i,j,k⟩ h i' j'
  have hk : k ∈ (T i j).s := (mem_sigma.mp (mem_sigma.mp h).2).2
  change orderBound (Matrix.single i j ((T i j).a k) i' j') (u i' j' + cost p ((T i j).v k))
  rw [Matrix.single_apply]
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    exact hT i j k hk
  exact orderBound.zero _

end

/- Bound the cost of a matrix row by its weight. -/

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable {I : Type} [Fintype J] [Fintype I] [DecidableEq I]

def charge (p : ℕ) (T e : I → ℝ) (i j : I) :=
  e i + ((p:ℝ) * T i - T j) / ((p:ℝ) - 1)

def rowHeight (T : I → ℝ) (i : Lattice J) (a : I) := T a + (height i : ℝ) / 6

omit [Fact p.Prime] in
theorem row_cost {i j v : Lattice J} (h : p • i = j + v) :
    cost p v = ((p:ℝ)*((height i:ℝ)/6) - (height j:ℝ)/6) / ((p:ℝ)-1) := by
  have hw := congrArg height h
  rw [height_smul,height_add] at hw
  have he : (p:ℝ)*(height i:ℝ) = (height j:ℝ) + (height v:ℝ) := by exact_mod_cast hw
  unfold cost
  rw [← div_div]
  rw [show (p:ℝ)*((height i:ℝ)/6) = ((p:ℝ)*(height i:ℝ))/6 by ring,he]
  ring

variable {T e : I → ℝ} {B : Batch J (Matrix I I ℂ_[p])} {G : Gate J} {A : Finset J}

omit [Fintype I] [DecidableEq I] in
theorem transfer_order (h : certifies B (charge p T e)) (i j : Lattice J) (a b : I) :
    orderBound (B.entry p i j a b)
      (e a + ((p:ℝ)*rowHeight T i a - rowHeight T j b) / ((p:ℝ) - 1)) := by
  rw [Batch.entry,Matrix.sum_apply]
  refine orderBound.sum fun u hu => ?_
  split
  · rename_i hv
    apply (h u hu a b).mono
    rw [row_cost hv,charge,rowHeight,rowHeight]
    exact le_of_eq (by ring)
  exact orderBound.zero _

theorem phase_order (h : certifies B (charge p T e))
    (i j : G.window A × I) :
    orderBound (B.phase G A i j)
      ((Fintype.card J - A.card : ℕ) + e i.2 +
        ((p:ℝ)*rowHeight T i.1.val i.2 - rowHeight T j.1.val j.2) / ((p:ℝ) - 1)) := by
  simp only [Batch.phase,Matrix.smul_apply,smul_eq_mul,collapse,Matrix.of_apply,Batch.transfer,add_assoc]
  exact (orderBound.prime_pow _).mul (transfer_order h _ _ _ _)

def phaseWeight (p : ℕ) (H : ℝ) := (p:ℝ)^(H/((p:ℝ)-1))

theorem weight_step {H K E r t : ℝ} {x : ℂ_[p]}
    (hx : orderBound x (E + ((p:ℝ)*H-K)/((p:ℝ)-1))) (hl : r ≤ H+E+t) :
    ‖x‖ * (p:ℝ)^r * phaseWeight p H ≤ (p:ℝ)^t * phaseWeight p K := by
  have hp := prime_real_pos p
  have hp' := sub_pos.mpr (prime_real_lower p)
  unfold phaseWeight
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx
    (by positivity : 0 ≤ (p:ℝ)^r)) (by positivity)) ?_
  rw [← Real.rpow_add hp,← Real.rpow_add hp,← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le (prime_real_lower p).le
  have he : ((p:ℝ)*H-K)/((p:ℝ)-1) = H + H/((p:ℝ)-1) - K/((p:ℝ)-1) := by
    field_simp
    ring
  linarith

def rowSet (G : Gate J) (A : Finset J) (T e : I → ℝ) (r : ℝ) : Finset (G.window A × I) :=
  univ.filter fun i => rowHeight T i.1.val i.2 + ((Fintype.card J - A.card : ℕ) + e i.2) < r

variable {d : ℕ}

theorem phase_ready (B : ZMod d → Batch J (Matrix I I ℂ_[p]))
    (h : ∀ b, certifies (B b) (charge p T e)) {r : ℝ} (he : ∀ i, -r ≤ T i + e i) :
    phaseBound (fun b => (B b).phase G A) ((p:ℝ)^r) (2 * (rowSet G A T e r).card) := by
  have hp := prime_real_pos p
  refine ⟨fun i => phaseWeight p (rowHeight T i.1.val i.2), rowSet G A T e r,
    fun _ => Real.rpow_pos_of_pos hp _,le_rfl,?_⟩
  intro b i j
  have hx := phase_order (h b) i j
  split
  · rw [← Real.rpow_mul_natCast hp.le]
    apply weight_step hx
    unfold rowHeight
    have hs : 0 ≤ ((Fintype.card J - A.card : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith [he i.2,Nat.cast_nonneg (α:=ℝ) (height i.1.val)]
  rename_i hh
  simp only [rowSet,mem_filter,mem_univ,true_and,not_lt] at hh
  simpa only [Real.rpow_zero] using weight_step hx (t:=0) (r:=r) (by rw [add_zero]; exact hh)

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

def capTerm (T : ℕ → ℂ_[p]) (r : ℝ) (L : ℕ) : Prop :=
  ∃ (U V : ℕ → ℂ_[p]) (G H : PS ℂ_[p]),
    (∀ i, 1 ≤ i → T i = U i - V i) ∧ IsZeta U G ∧ IsZeta V H ∧
      capSeries G r (r^L) ∧ capSeries H r (r^L)

theorem null_isZeta {R : Type} [CommRing R] : IsZeta (fun _ => 0) (1:PS R) := by
  have he : logs (fun _ => (0:R)) = 0 := by
    ext i
    simp [logs_coeff]
  exact ⟨map_one _, by simp [he]⟩

theorem one_cap (p : ℕ) [Fact p.Prime] {r : ℝ} (hr : 1 ≤ r) (L : ℕ) :
    capSeries (1 : PS ℂ_[p]) r (r^L) := by
  intro i
  have h1 : 1 ≤ r^L := one_le_pow₀ hr
  by_cases hi : i = 0
  · simpa [hi] using h1
  simpa [PowerSeries.coeff_one,hi] using (zero_le_one.trans h1)

namespace capTerm

variable {r : ℝ} {L M : ℕ} {T S : ℕ → ℂ_[p]}

theorem zero (hr : 1 ≤ r) : capTerm (fun _ => (0:ℂ_[p])) r 0 :=
  ⟨_,_,_,_,fun _ _ => (sub_zero _).symm,null_isZeta,null_isZeta,
    one_cap _ hr _,one_cap _ hr _⟩

theorem of_zeta (hr : 1 ≤ r) {G : PS ℂ_[p]} (h : IsZeta T G) (hg : capSeries G r (r^L)) :
    capTerm T r L :=
  ⟨_,_,_,_,fun _ _ => (sub_zero _).symm,h,null_isZeta,hg,one_cap _ hr _⟩

theorem congr (h : capTerm T r L) (e : ∀ i, 1 ≤ i → S i = T i) : capTerm S r L := by
  obtain ⟨U,V,G,H,ht,h⟩ := h
  exact ⟨U,V,G,H,fun i hi => (e i hi).trans (ht i hi),h⟩

theorem neg (h : capTerm T r L) : capTerm (fun i => -T i) r L := by
  obtain ⟨U,V,G,H,ht,hg,hh,hG,hH⟩ := h
  exact ⟨V,U,H,G,fun i hi => by simp only [ht i hi,neg_sub],hh,hg,hH,hG⟩

theorem add (hr : 1 ≤ r) (h : capTerm T r L) (h' : capTerm S r M) :
    capTerm (fun i => T i + S i) r (L+M) := by
  obtain ⟨U,V,G,H,ht,hg,hh,hG,hH⟩ := h
  obtain ⟨U',V',G',H',hs,hg',hh',hG',hH'⟩ := h'
  have hr0 := zero_lt_one.trans_le hr
  refine ⟨_,_,_,_,fun i hi => ?_,hg.mul hg',hh.mul hh',?_,?_⟩
  · simp only [ht i hi,hs i hi,sub_add_sub_comm]
  · rw [pow_add]; exact hG.mul hr0 hG'
  · rw [pow_add]; exact hH.mul hr0 hH'

theorem mono (hr : 1 ≤ r) (h : capTerm T r L) (hle : L ≤ M) : capTerm T r M := by
  obtain ⟨U,V,G,H,ht,hg,hh,hG,hH⟩ := h
  have he := pow_le_pow_right₀ hr hle
  exact ⟨U,V,G,H,ht,hg,hh, fun i => (hG i).trans he,fun i => (hH i).trans he⟩

end capTerm

variable {r : ℝ} {L : ℕ} {T : ℕ → ℂ_[p]}

theorem capTerm.sum {I : Type} (s : Finset I) (S : I → ℕ → ℂ_[p]) (l : I → ℕ)
    (hr : 1 ≤ r) (h : ∀ i ∈ s, capTerm (S i) r (l i)) :
    capTerm (fun k => ∑ i ∈ s, S i k) r (∑ i ∈ s, l i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero (p:=p) hr)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add hr (h _ (mem_insert_self i _)) (ih fun _ hj => h _ (mem_insert_of_mem hj))

theorem capTerm.sign (h : capTerm T r L) (k : ℕ) :
    capTerm (fun i => (-1:ℂ_[p])^k * T i) r L := by
  induction k with
  | zero => simpa
  | succ k ih =>
    simpa only [pow_succ',neg_mul,one_mul] using ih.neg

theorem capTerm.limit {U : ℕ → ℕ → ℂ_[p]} (h : ∀ N, capTerm (U N) r L)
    (ht : ∀ i, 1 ≤ i → Tendsto (fun N => U N i) atTop (𝓝 (T i))) :
    capped T r (r^L) := by
  unfold capTerm at h
  choose S V G H hs hG hH hg hh using h
  exact ⟨S,V,fun i hi => by simpa only [fun N => hs N i hi] using ht i hi,
    fun N => ⟨_,_,hG N,hH N,hg N,hh N⟩⟩

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable {I : Type} [Fintype J] [Fintype I] [DecidableEq I]
variable {d : ℕ} [NeZero d]

def openGate (J : Type) (b : ℕ) : Gate J :=
  ⟨fun _ => True,trivial,fun _ _ => trivial,fun _ => Iff.rfl,b⟩

theorem finite_bound {V : Type} [Fintype V] (B : V → Batch J R) :
    ∃ m, ∀ v, (B v).fits (openGate J m) := by
  refine ⟨univ.sup (fun v => (B v).s.sup (fun i => height ((B v).v i))),?_⟩
  intro v i hi
  exact ⟨trivial, (le_sup (f:=fun i => height ((B v).v i)) hi).trans (le_sup
    (f:=fun w => (B w).s.sup (fun i => height ((B w).v i))) (mem_univ v))⟩

def paramTrace (F : ZMod d → (J → ℂ_[p]) → Matrix I I ℂ_[p]) (s : ℕ) :=
  ∑ x : J → FExt p d s, (forward
    (fun k => F k (fun j => allLift (x j)^(p^k))) (d*s)).trace

def paramCost (G : Gate J) (T e : I → ℝ) (r : ℝ) :=
  ∑ A : Finset J, 2 * (rowSet G A T e r).card

theorem param_bound {F : ZMod d → (J → ℂ_[p]) → Matrix I I ℂ_[p]}
    {r : ℝ} (hr : 0 ≤ r) {T e : I → ℝ} (he : ∀ i, -r ≤ T i + e i)
    (hF : ∀ b i j, Envelope (fun z => F b z i j) (charge p T e i j)) :
    ∃ m : ℕ, capTerm (paramTrace F) (((p:ℝ)^r)^d) (paramCost (openGate J m) T e r) := by
  have hr1 : 1 ≤ (p:ℝ)^r := Real.one_le_rpow (prime_real_lower p).le hr
  have hr2 : 1 ≤ ((p:ℝ)^r)^d := one_le_pow₀ hr1
  choose B hB hb using (fun b => matrix_envelope (hF b))
  obtain ⟨m,hm⟩ := finite_bound B
  let G := openGate J m
  let U := fun (A : Finset J) (s : ℕ) =>
    (forward (fun k => (B (k:ZMod d)).phase G A) (d*s)).trace
  have hc (A : Finset J) : capTerm (U A) (((p:ℝ)^r)^d) (2 * (rowSet G A T e r).card) := by
    obtain ⟨Z,hZ,hcap⟩ := phaseZeta hr1 (phase_ready (G:=G) (A:=A) B hb he)
    exact (capTerm.of_zeta hr2 hZ hcap).neg.congr (fun i _ => (neg_neg _).symm)
  refine ⟨m,capTerm.congr (capTerm.sum univ (fun A i => (-1:ℂ_[p])^(A : Finset J).card * U A i)
    (fun A => 2 * (rowSet G A T e r).card) hr2 (fun A _ => (hc A).sign A.card)) ?_⟩
  intro i hi
  simp only [paramTrace,hB]
  exact Batch.sum_trace (NeZero.pos d) hi (fun k => hm k)

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable {I V : Type} [Fintype I] [Fintype V]

theorem inject_sum_le (f : I → V) (hf : Function.Injective f)
    (g : V → ℝ) (hg : ∀ v, 0 ≤ g v) :
    (∑ i, g (f i)) ≤ ∑ v, g v := by
  rw [← Finset.sum_image hf.injOn]
  exact sum_le_univ_sum_of_nonneg hg

theorem box_product (f : I → J → V) (hf : Function.Injective f) [Fintype J]
    (w : J → V → ℝ) (hw : ∀ j v, 0 ≤ w j v) :
    (∑ i, ∏ j, w j (f i j)) ≤ ∏ j, ∑ v, w j v := by
  rw [Fintype.prod_sum]
  exact inject_sum_le f hf (fun g => ∏ j, w j (g j)) fun _ => prod_nonneg fun _ _ => hw _ _

theorem geom_fin {z : ℝ} (hz : 0 ≤ z) (hlt : z < 1) (k : ℕ) :
    (∑ i : Fin k, z^i.val) ≤ 1/(1-z) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => z^i)]
  simpa using geom_sum_Ico_le_of_lt_one (m:=0) (n:=k) hz hlt

def decay (t : ℝ) := (16:ℝ)^(-t)

theorem decay_pos (t : ℝ) : 0 < decay t := by unfold decay; positivity

theorem decay_add (a b : ℝ) : decay (a+b) = decay a * decay b := by
  simp only [decay,neg_add,Real.rpow_add (by norm_num : (0:ℝ)<16)]

theorem decay_antitone : Antitone decay := fun _ _ h =>
  Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg h)

theorem decay_zero : decay 0 = 1 := by simp [decay]

theorem decay_one : decay 1 = 1/16 := by norm_num [decay,Real.rpow_neg (by norm_num : (0:ℝ)≤16)]

theorem decay_mul (a : ℝ) (k : ℕ) : decay (a*k) = decay a ^ k := by
  rw [decay,← neg_mul,Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤16)]
  rfl

omit [Fintype I] in
theorem decay_sum (s : Finset I) (f : I → ℝ) :
    decay (∑ i ∈ s, f i) = ∏ i ∈ s, decay (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [decay_zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,decay_add,ih]

theorem sixth_small : decay (1/6) ≤ 16/25 := by
  apply le_of_pow_le_pow_left₀ (n:=6) (by norm_num) (by norm_num)
  rw [← decay_mul]
  norm_num [decay_one]

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable [Fintype J] (G : Gate J)

abbrev MaskSpace (G : Gate J) := Σ A : Finset J, ↥(G.window A)

def maskBox (x : MaskSpace G) (j : J) : Bool × Fin (G.bound+1) :=
  (decide (j ∈ x.1),⟨x.2.val j - (if j ∈ x.1 then 1 else 0),by
    have h : x.2.val j ≤ G.bound :=
      (Finset.single_le_sum (f:=x.2.val) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
        (in_window.mp x.2.property).2.1
    omega⟩)

theorem maskBox_inj : Function.Injective (maskBox G) := by
  rintro ⟨A,i⟩ ⟨B,j⟩ h
  have he : A = B := by
    ext t
    simpa [maskBox] using congrArg Prod.fst (congrFun h t)
  subst B
  suffices ht : i = j by rw [ht]
  apply Subtype.ext
  ext t
  have hv := congrArg (fun x => x.2.val) (congrFun h t)
  simp only [maskBox] at hv
  by_cases ht : t ∈ A
  · have hi := (in_window.mp i.property).2.2 t ht
    have hj := (in_window.mp j.property).2.2 t ht
    rw [ite_eq_left ht] at hv
    omega
  simpa [ht] using hv

def maskWeight {b : ℕ} (u : Bool × Fin b) :=
  decay (if u.1 then 1/6 else 1) * decay (1/6)^u.2.val

theorem maskWeight_le (b : ℕ) : (∑ x : Bool × Fin b, maskWeight x) ≤ 2 := by
  let z := decay (1/6)
  have hz : 0 ≤ z := (decay_pos _).le
  have h1 : z ≤ 16/25 := sixth_small
  have h2 : z < 1 := by linarith
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [maskWeight,ite_true,Bool.false_eq_true,ite_false,← Finset.mul_sum,← add_mul,decay_one]
  refine (mul_le_mul_of_nonneg_left (geom_fin hz h2 _) (by have := decay_pos (1/6); positivity)).trans ?_
  rw [← mul_div_assoc,mul_one]
  exact (div_le_iff₀ (by linarith : 0 < 1-z)).mpr (by change z+_ ≤ _; linarith)

def paramWeight (A : Finset J) (i : Lattice J) :=
  (height i:ℝ)/6+((Fintype.card J-A.card:ℕ):ℝ)

theorem maskWeight_eq (A : Finset J) (i : G.window A) :
    (∏ j, maskWeight (maskBox G ⟨A,i⟩ j)) = decay (paramWeight A i.val) := by
  have hw (j : J) : maskWeight (maskBox G ⟨A,i⟩ j) =
      decay ((i.val j:ℝ)/6 + if j ∈ A then 0 else 1) := by
    simp only [maskWeight,maskBox,decide_eq_true_eq,← decay_mul,← decay_add]
    congr 1
    split
    · rename_i h
      rw [Nat.cast_sub ((in_window.mp i.property).2.2 j h)]
      push_cast
      ring
    simp only [tsub_zero]
    ring
  simp_rw [hw]
  rw [← decay_sum,Finset.sum_add_distrib,← Finset.sum_div]
  congr 1
  simp [paramWeight,height]
  simp_rw [← ite_not (_ ∈ A),← Finset.sum_filter,← Finset.sdiff_eq_filter]
  simp [card_sdiff_of_subset (subset_univ A)]

theorem mask_weight_total :
    (∑ A : Finset J, ∑ i : G.window A, decay (paramWeight A i.val)) ≤ (2:ℝ)^Fintype.card J := by
  have h := box_product (maskBox G) (maskBox_inj G) (fun _ => maskWeight)
    (fun j u => mul_nonneg (decay_pos _).le (pow_nonneg (decay_pos _).le _))
  rw [Fintype.sum_sigma] at h
  simp only [maskWeight_eq,Finset.prod_const,card_univ] at h
  exact h.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ =>
    mul_nonneg (decay_pos _).le (pow_nonneg (decay_pos _).le _)) (maskWeight_le _) _)

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable {I : Type} [Fintype I] [Fintype J]

def stateWeight (T e : I → ℝ) := ∑ i, decay (T i + e i)

theorem stateWeight_nn (T e : I → ℝ) : 0 ≤ stateWeight T e :=
  sum_nonneg fun _ _ => (decay_pos _).le

theorem rowSet_card (G : Gate J) (A : Finset J) (T e : I → ℝ) (r : ℝ) :
    ((rowSet G A T e r).card:ℝ) * decay r ≤
      (∑ j : G.window A, decay (paramWeight A j.val)) * stateWeight T e := by
  let w := fun i : G.window A × I => decay (paramWeight A i.1.val) * decay (T i.2 + e i.2)
  calc
    _ = ∑ _ ∈ rowSet G A T e r, decay r := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ rowSet G A T e r, w i := by
      refine sum_le_sum fun i hi => ?_
      have h := (mem_filter.mp hi).2
      unfold w
      rw [← decay_add]
      apply decay_antitone
      unfold rowHeight at h
      unfold paramWeight
      linarith
    _ ≤ ∑ i, w i := sum_le_univ_sum_of_nonneg fun _ =>
      mul_nonneg (decay_pos _).le (decay_pos _).le
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [w,← Finset.mul_sum,← Finset.sum_mul,stateWeight]

theorem paramCost_weight (G : Gate J) (T e : I → ℝ) (r : ℝ) :
    (paramCost G T e r : ℝ) * decay r ≤
      2 * 2^Fintype.card J * stateWeight T e := by
  unfold paramCost
  push_cast
  rw [Finset.sum_mul]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  have h := sum_le_sum (s:=univ) fun A _ => rowSet_card G A T e r
  conv_rhs at h => rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_right (mask_weight_total G) (stateWeight_nn _ _))) (by norm_num)

theorem paramCost_le (G : Gate J) (T e : I → ℝ) (r : ℝ) :
    (paramCost G T e r : ℝ) ≤ 2 * 2^Fintype.card J * (16:ℝ)^r * stateWeight T e := by
  apply le_of_mul_le_mul_right _ (decay_pos r)
  refine (paramCost_weight G T e r).trans_eq ?_
  have h : (16:ℝ)^r * decay r = 1 := by
    rw [decay,← Real.rpow_add (by norm_num : (0:ℝ)<16),add_neg_cancel,Real.rpow_zero]
  linear_combination -2 * (2:ℝ)^Fintype.card J * stateWeight T e * h

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

def realCap (T : ℕ → ℂ_[p]) (R L : ℝ) : Prop :=
  ∃ n : ℕ, (n:ℝ) ≤ L ∧ capTerm T R n

variable {T U : ℕ → ℂ_[p]} {a b c : ℝ}

namespace realCap

theorem mono (ht : realCap T a b) (h : b ≤ c) : realCap T a c := by
  obtain ⟨n,hn,ht⟩ := ht
  exact ⟨n,hn.trans h,ht⟩

theorem congr (ht : realCap T a b) (h : ∀ i, 1 ≤ i → U i = T i) : realCap U a b := by
  obtain ⟨n,hn,ht⟩ := ht
  exact ⟨n,hn,ht.congr h⟩

theorem sign (ht : realCap T a b) (k : ℕ) :
    realCap (fun i => (-1:ℂ_[p])^k * T i) a b := by
  obtain ⟨n,hn,ht⟩ := ht
  exact ⟨n,hn,ht.sign k⟩

theorem sum {I : Type} (s : Finset I) (S : I → ℕ → ℂ_[p]) (l : I → ℝ)
    (hr : 1 ≤ a) (h : ∀ i ∈ s, realCap (S i) a (l i)) :
    realCap (fun k => ∑ i ∈ s, S i k) a (∑ i ∈ s, l i) := by
  unfold realCap at h
  choose! L hL ht using h
  exact ⟨∑ i ∈ s, L i, by rw [Nat.cast_sum]; exact sum_le_sum hL,capTerm.sum s S L hr ht⟩

theorem limit {S : ℕ → ℕ → ℂ_[p]} (hr : 1 ≤ a) (h : ∀ N, realCap (S N) a b)
    (ht : ∀ i, 1 ≤ i → Tendsto (fun N => S N i) atTop (𝓝 (T i))) :
    capped T a (a^⌊b⌋₊) := by
  refine capTerm.limit (U:=S) (fun N => ?_) ht
  obtain ⟨n,hn,hu⟩ := h N
  exact hu.mono hr (Nat.le_floor hn)

end realCap

variable {I : Type} [Fintype I] [DecidableEq I] [Fintype J] {d : ℕ} [NeZero d]

theorem param_real {F : ZMod d → (J → ℂ_[p]) → Matrix I I ℂ_[p]}
    {r : ℝ} (hr : 0 ≤ r) {T e : I → ℝ} (he : ∀ i, -r ≤ T i + e i)
    (hF : ∀ b i j, Envelope (fun z => F b z i j) (charge p T e i j)) :
    realCap (paramTrace F) (((p:ℝ)^r)^d)
      (2 * 2^Fintype.card J * (16:ℝ)^r * stateWeight T e) := by
  obtain ⟨m,hm⟩ := param_bound hr he hF
  exact ⟨_,paramCost_le (openGate J m) T e r,hm⟩

end

/- Record a word by the multiplicities of its letters. -/

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable {I : Type} [DecidableEq I] {k : ℕ}

def frequency (x : Fin k → I) (i : I) : Fin (k+1) :=
  ⟨Fintype.card {a // x a = i},Nat.lt_succ_of_le
    ((Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin]))⟩

abbrev Occupied (I : Type) [DecidableEq I] (k : ℕ) :=
  ↥(Set.range (frequency (I:=I) (k:=k)))

def occupy (x : Fin k → I) : Occupied I k := ⟨frequency x,x,rfl⟩

def word (w : Occupied I k) : Fin k → I := Classical.choose w.property

theorem occupy_word (w : Occupied I k) : occupy (word w) = w :=
  Subtype.ext (Classical.choose_spec w.property)

theorem occupy_same {x y : Fin k → I} (h : occupy x = occupy y) :
    ∃ σ : Equiv.Perm (Fin k), x ∘ σ = y := by
  have hc (i : I) : Fintype.card {a // y a = i} = Fintype.card {a // x a = i} :=
    congrArg (fun w : Occupied I k => (w.val i).val) h.symm
  let e := fun i => Fintype.equivOfCardEq (hc i)
  exact ⟨Equiv.ofFiberEquiv e,funext (Equiv.ofFiberEquiv_map e)⟩

theorem occupy_shift (x : Fin k → I) (σ : Equiv.Perm (Fin k)) :
    occupy (x ∘ σ) = occupy x := by
  apply Subtype.ext
  ext i
  change Fintype.card {a // (x ∘ σ) a = i} = Fintype.card {a // x a = i}
  exact Fintype.card_congr (σ.subtypeEquiv (fun _ => Iff.rfl))

theorem word_shift (x : Fin k → I) : ∃ σ : Equiv.Perm (Fin k), word (occupy x) ∘ σ = x :=
  occupy_same (occupy_word _)

def pack (T : I → ℝ) (w : Occupied I k) := ∑ i, T (word w i)

theorem pack_occupy (T : I → ℝ) (x : Fin k → I) : pack T (occupy x) = ∑ i, T (x i) := by
  obtain ⟨σ,hσ⟩ := word_shift x
  unfold pack
  rw [← Equiv.sum_comp σ (fun j => T (word (occupy x) j))]
  exact Finset.sum_congr rfl fun i _ => congrArg T (congrFun hσ i)

theorem prod_frequency [Fintype I] {S : Type} [CommMonoid S] (f : I → S) (x : Fin k → I) :
    (∏ j, f (x j)) = ∏ i, f i ^ (frequency x i).val := by
  rw [← Fintype.prod_fiberwise x (fun j => f (x j))]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_congr rfl (g:=fun _ => f i) (fun u _ => congrArg f u.property)]
  rw [prod_const,card_univ]
  rfl

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}

def slotWeight (t : ℝ) := decay t / 4

def eulerWeight (T e : I → ℝ) := ∏ i, (1 - slotWeight (T i + e i))⁻¹

theorem packed_weight (T e : I → ℝ) (x : Occupied I k) :
    decay (pack T x + pack e x) =
      (4:ℝ)^k * ∏ i, slotWeight (T i + e i)^(x.val i).val := by
  let w := fun i => slotWeight (T i + e i)
  have hp := prod_frequency w (word x)
  have hw : frequency (word x) = x.val := congrArg Subtype.val (occupy_word x)
  rw [hw] at hp
  change _ = (4:ℝ)^k * ∏ i, w i^(x.val i).val
  unfold pack
  rw [← hp,← Finset.sum_add_distrib,decay_sum]
  simp only [w,slotWeight,Finset.prod_div_distrib,Finset.prod_const,card_univ,Fintype.card_fin]
  field_simp

theorem pack_state_le (T e : I → ℝ) (k : ℕ) (h : ∀ i, slotWeight (T i + e i) < 1) :
    stateWeight (pack T : Occupied I k → ℝ) (pack e) ≤ 4^k * eulerWeight T e := by
  let w := fun i => slotWeight (T i + e i)
  have hw (i : I) : 0 ≤ w i := div_nonneg (decay_pos _).le (by norm_num)
  unfold stateWeight
  simp_rw [packed_weight,← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (box_product (fun i : Occupied I k => i.val) Subtype.val_injective
    (fun i j => w i^j.val) (fun i _ => pow_nonneg (hw i) _)).trans ?_
  exact Finset.prod_le_prod₀ (fun i _ => sum_nonneg (fun _ _ => pow_nonneg (hw i) _))
    (fun i _ => by simpa only [one_div] using geom_fin (hw i) (h i) (k+1))

omit [Fintype I] in
theorem pack_lower (T e : I → ℝ) (t : ℝ) (h : ∀ i, t ≤ T i + e i)
    (x : Occupied I k) : k*t ≤ pack T x + pack e x := by
  unfold pack
  rw [← Finset.sum_add_distrib]
  simpa using (Finset.sum_le_sum (s:=univ) fun j _ => h (word x j))

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable {I : Type} [DecidableEq I] {k : ℕ}
open Equiv

def orient (p : ℕ) [Fact p.Prime] (b : Bool) (σ : Perm (Fin k)) : ℂ_[p] :=
  if b then ((Perm.sign σ : ℤ) : ℂ_[p]) else 1

theorem orient_mul (b : Bool) (σ τ : Perm (Fin k)) :
    orient p b (σ*τ) = orient p b σ * orient p b τ := by
  cases b <;> simp [orient]

theorem orient_sq (p : ℕ) [Fact p.Prime] (b : Bool) (σ : Perm (Fin k)) :
    orient p b σ * orient p b σ = 1 := by
  rcases Int.units_eq_one_or (Perm.sign σ) with h|h <;> cases b <;> simp [orient,h]

theorem orient_small (p : ℕ) [Fact p.Prime] (b : Bool) (σ : Perm (Fin k)) :
    orderBound (orient p b σ) 0 := by
  unfold orient
  split
  · exact orderBound.intCast _
  exact orderBound.one

def transforms (b : Bool) (F : (Fin k → I) → ℂ_[p]) :=
  ∀ x (σ : Perm (Fin k)), F (x ∘ σ) = orient p b σ * F x

def hasColumn (p : ℕ) [Fact p.Prime] (b : Bool) (v : Occupied I k) :=
  ∃ F : (Fin k → I) → ℂ_[p], transforms b F ∧ F (word v) = 1

def symColumn (p : ℕ) [Fact p.Prime] (b : Bool) (v : Occupied I k) (x : Fin k → I) :=
  if occupy x = v then
    if h : hasColumn p b v then Classical.choose h x else (0:ℂ_[p])
  else 0

theorem symColumn_transform (p : ℕ) [Fact p.Prime] (b : Bool) (v : Occupied I k) :
    transforms b (symColumn p b v) := by
  intro x σ
  simp only [symColumn,occupy_shift]
  split
  · split
    · rename_i h
      exact (Classical.choose_spec h).1 x σ
    rw [mul_zero]
  rw [mul_zero]

theorem symColumn_base (p : ℕ) [Fact p.Prime] (b : Bool) (v : Occupied I k) :
    symColumn p b v (word v) = if hasColumn p b v then 1 else 0 := by
  simp only [symColumn,occupy_word,ite_true]
  split
  · rename_i h
    exact (Classical.choose_spec h).2
  rfl

theorem symColumn_small (p : ℕ) [Fact p.Prime] (b : Bool) (v : Occupied I k) (x : Fin k → I) :
    orderBound (symColumn p b v x) 0 := by
  by_cases h : occupy x = v
  · subst v
    obtain ⟨σ,hσ⟩ := word_shift x
    rw [show symColumn p b (occupy x) x =
        orient p b σ * symColumn p b (occupy x) (word (occupy x)) by
      simpa only [hσ] using symColumn_transform p b (occupy x) (word (occupy x)) σ,
      symColumn_base]
    split
    · rw [mul_one]; exact orient_small _ _ _
    rw [mul_zero]; exact orderBound.zero _
  rw [symColumn,ite_eq_right h]
  exact orderBound.zero _

theorem symColumn_rebuild {b : Bool} {F : (Fin k → I) → ℂ_[p]}
    (h : transforms b F) (x : Fin k → I) :
    symColumn p b (occupy x) x * F (word (occupy x)) = F x := by
  let v := occupy x
  obtain ⟨σ,hσ⟩ := word_shift x
  have hf : F x = orient p b σ * F (word v) := by
    simpa only [hσ] using h (word (occupy x)) σ
  have hc : symColumn p b v x = orient p b σ * symColumn p b v (word v) := by
    simpa only [hσ] using symColumn_transform p b v (word (occupy x)) σ
  change symColumn p b v x * F (word v) = F x
  rw [hc,hf,symColumn_base]
  by_cases hv : F (word v) = 0
  · rw [hv,mul_zero,mul_zero]
  have hu : hasColumn p b v := by
    refine ⟨fun i => F i / F (word v),fun y τ => ?_,div_self hv⟩
    simp only [h y τ,mul_div_assoc]
  rw [ite_eq_left hu,mul_one]

variable [Fintype I]

def symLift (p : ℕ) [Fact p.Prime] (b : Bool) :
    Matrix (Fin k → I) (Occupied I k) ℂ_[p] := Matrix.of fun i v => symColumn p b v i

def symEval (p : ℕ) [Fact p.Prime] : Matrix (Occupied I k) (Fin k → I) ℂ_[p] :=
  Matrix.of fun v x => if word v = x then 1 else 0

theorem symEval_apply (M : Matrix (Fin k → I) J ℂ_[p]) (v : Occupied I k) (j : J) :
    (symEval (I:=I) (k:=k) p * M) v j = M (word v) j := by
  simp [symEval,Matrix.mul_apply,ite_mul]

theorem sym_recover {b : Bool} {M : Matrix (Fin k → I) J ℂ_[p]}
    (h : ∀ j, transforms b (fun x => M x j)) :
    symLift (I:=I) (k:=k) p b * (symEval (I:=I) (k:=k) p * M) = M := by
  ext x j
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem (occupy x) (mem_univ _),symEval_apply]
  · exact symColumn_rebuild (h j) x
  intro v _ hv
  simp [symLift,symColumn,hv.symm]

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable {I : Type} [DecidableEq I] {k : ℕ}
open Equiv

def tensorWord [CommMonoid R] (k : ℕ) (M : Matrix I I R) :
    Matrix (Fin k → I) (Fin k → I) R := Matrix.of fun x y => ∏ i, M (x i) (y i)

omit [DecidableEq I] in
theorem tensor_shift [CommMonoid R] (M : Matrix I I R) (x y : Fin k → I)
    (σ : Perm (Fin k)) :
    tensorWord k M (x ∘ σ) (y ∘ σ) = tensorWord k M x y :=
  Equiv.prod_comp σ (fun a => M (x a) (y a))

variable [Fintype I]

omit [DecidableEq I] in
theorem tensor_mul [CommSemiring R] (k : ℕ) (M N : Matrix I I R) :
    tensorWord k (M*N) = tensorWord k M * tensorWord k N := by
  ext i j
  simp only [tensorWord,Matrix.of_apply,Matrix.mul_apply]
  rw [Fintype.prod_sum (fun a b => M (i a) b * N b (j a))]
  exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib

omit [DecidableEq I] in
theorem tensor_transform {b : Bool} (M : Matrix I I ℂ_[p])
    {A : Matrix (Fin k → I) J ℂ_[p]} (h : ∀ j, transforms b (fun x => A x j))
    (j : J) : transforms b (fun x => (tensorWord k M * A) x j) := by
  intro x σ
  let e := Equiv.arrowCongr σ.symm (Equiv.refl I)
  simp only [Matrix.mul_apply,Finset.mul_sum]
  symm
  refine Fintype.sum_equiv e _ _ fun y => ?_
  change orient p b σ * _ = tensorWord k M (x ∘ σ) (y ∘ σ) * A (y ∘ σ) j
  have hv : A (y ∘ σ) j = orient p b σ * A y j := h j _ _
  rw [tensor_shift,hv,mul_left_comm]

def packed (b : Bool) (k : ℕ) (M : Matrix I I ℂ_[p]) :
    Matrix (Occupied I k) (Occupied I k) ℂ_[p] :=
  symEval (I:=I) (k:=k) p * (tensorWord k M * symLift (I:=I) (k:=k) p b)

theorem packed_mul (b : Bool) (k : ℕ) (M N : Matrix I I ℂ_[p]) :
    packed b k (M*N) = packed b k M * packed b k N := by
  have he := sym_recover (b:=b)
    (tensor_transform (k:=k) (b:=b) (A:=symLift (I:=I) (k:=k) p b) N (fun v => symColumn_transform p b v))
  unfold packed
  rw [tensor_mul, Matrix.mul_assoc (tensorWord _ M),
    Matrix.mul_assoc (symEval p) _ (_ * (_ * _)),
    Matrix.mul_assoc (tensorWord _ M) (symLift p b),he]

theorem packed_forward (b : Bool) (k : ℕ) (M : ℕ → Matrix I I ℂ_[p]) {n : ℕ} (hn : 1 ≤ n) :
    packed b k (forward M n) = forward (fun i => packed b k (M i)) n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · simp [h,forward]
    rw [forward,packed_mul,ih (by omega),forward]

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable {I : Type} [DecidableEq I] {k : ℕ}
open Equiv

variable [Fintype I]

def permAvg (b : Bool) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Matrix (Fin k → I) (Fin k → I) ℂ_[p] :=
  Matrix.of fun x y => (k.factorial : ℂ_[p])⁻¹ * ∑ σ : Perm (Fin k),
    orient p b σ * if x ∘ σ = y then 1 else 0

theorem avg_apply (b : Bool) (M : Matrix (Fin k → I) J ℂ_[p]) (x : Fin k → I) (j : J) :
    (permAvg (I:=I) b p k * M) x j = (k.factorial : ℂ_[p])⁻¹ *
      ∑ σ : Perm (Fin k), orient p b σ * M (x ∘ σ) j := by
  simp only [Matrix.mul_apply,permAvg,Matrix.of_apply,mul_assoc,← Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

omit [Fintype I] in
theorem avg_transform (b : Bool) (p : ℕ) [Fact p.Prime] (j : Fin k → I) :
    transforms b (fun x => permAvg (I:=I) b p k x j) := by
  intro x σ
  simp only [permAvg,Matrix.of_apply]
  rw [mul_left_comm]
  congr 1
  conv_rhs => rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => ?_
  change _ = orient p b σ * (orient p b (σ*τ) * if x ∘ (σ*τ) = j then 1 else 0)
  rw [orient_mul,← mul_assoc,← mul_assoc,orient_sq,one_mul]
  rfl

theorem avg_fixed {b : Bool} {M : Matrix (Fin k → I) J ℂ_[p]}
    (h : ∀ j, transforms b (fun x => M x j)) :
    permAvg (I:=I) b p k * M = M := by
  ext x j
  rw [avg_apply]
  have he (σ : Perm (Fin k)) : M (x ∘ σ) j = orient p b σ * M x j := h j x σ
  simp only [he,← mul_assoc,orient_sq,one_mul,Finset.sum_const,card_univ,Fintype.card_perm,
    Fintype.card_fin,nsmul_eq_mul]
  have h0 : (k.factorial : ℂ_[p]) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [inv_mul_cancel₀ h0,one_mul]

def symTrace (b : Bool) (k : ℕ) (M : Matrix I I ℂ_[p]) :=
  (k.factorial:ℂ_[p])⁻¹ * ∑ σ : Perm (Fin k), orient p b σ *
    ∑ x : Fin k → I, ∏ i, M (x (σ i)) (x i)

theorem packed_trace (b : Bool) (k : ℕ) (M : Matrix I I ℂ_[p]) :
    (packed b k M).trace = symTrace b k M := by
  let P := permAvg (I:=I) b p k
  let E := symEval (I:=I) (k:=k) p
  let V := symLift (I:=I) (k:=k) p b
  let T := tensorWord k M
  have hf : P * (T * V) = T * V :=
    avg_fixed (tensor_transform (A:=V) M (fun v => symColumn_transform p b v))
  have he : V * (E * P) = P := sym_recover (avg_transform b p)
  change (E * (T * V)).trace = _
  rw [← hf,← Matrix.mul_assoc P T V,← Matrix.mul_assoc E (P*T) V,
    Matrix.trace_mul_comm,← Matrix.mul_assoc E P T,← Matrix.mul_assoc V (E*P) T,he]
  unfold P T
  rw [Matrix.trace]
  simp only [Matrix.diag_apply,avg_apply,← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rfl

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable {I : Type} [DecidableEq I] {k : ℕ}
open Equiv

variable [Fintype I] [Fintype J]

omit [Fintype I] in
theorem charge_pack (p : ℕ) (T e : I → ℝ) (u v : Occupied I k) (x : Fin k → I)
    (hx : occupy x = v) :
    (∑ a, charge p T e (word u a) (x a)) = charge p (pack T) (pack e) u v := by
  subst v
  rw [charge,pack_occupy T x]
  simp only [pack,charge,sum_add_distrib,← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum]

theorem envelope_pack {F : (J → ℂ_[p]) → Matrix I I ℂ_[p]}
    {T e : I → ℝ} (h : ∀ i j, Envelope (fun z => F z i j) (charge p T e i j))
    (b : Bool) (k : ℕ) (u v : Occupied I k) :
    Envelope (fun z => packed b k (F z) u v) (charge p (pack T) (pack e) u v) := by
  simp only [packed,symEval_apply]
  simp only [Matrix.mul_apply]
  refine Envelope.sum univ
    (fun x z => tensorWord k (F z) (word u) x * symLift p b x v) ?_
  intro x _
  by_cases hx : occupy x = v
  · have hh := Envelope.prod univ (fun a z => F z (word u a) (x a))
      (fun a => charge p T e (word u a) (x a)) (fun a _ => h _ _)
    rw [charge_pack p T e u v x hx] at hh
    have hs := hh.mul (Envelope.const (J:=J) (symColumn_small p b v x))
    rw [add_zero] at hs
    exact hs
  simp only [symLift,Matrix.of_apply,symColumn,ite_eq_right hx,mul_zero]
  exact Envelope.zero _

end

/- Mark a coordinate in a permutation to compute the derivative. -/

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable {I : Type} [Fintype I] {k : ℕ}
open Equiv

def markTerm [CommMonoid R] (B M : Matrix I I R) (j : Fin k) (σ : Perm (Fin k))
    (x : Fin k → I) :=
  ∏ i, if i = j then B (x (σ i)) (x i) else M (x (σ i)) (x i)

def markSum [CommSemiring R] (B M : Matrix I I R) (j : Fin k) (σ : Perm (Fin k)) :=
  ∑ x : Fin k → I, markTerm B M j σ x

def markRaw (b : Bool) (B M : Matrix I I ℂ_[p]) (j : Fin k) :=
  ∑ σ : Perm (Fin k), orient p b σ * markSum B M j σ

theorem markRaw_eq (b : Bool) (B M : Matrix I I ℂ_[p]) (i j : Fin k) :
    markRaw b B M i = markRaw b B M j := by
  let e := Equiv.swap i j
  have hei : e i = j := Equiv.swap_apply_left _ _
  apply Fintype.sum_equiv e.permCongr
  intro σ
  have he : orient p b (e.permCongr σ) = orient p b σ := by
    rw [orient,orient,Equiv.Perm.sign_permCongr]
  rw [he]
  congr 1
  apply Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl I))
  intro x
  unfold markTerm
  apply Fintype.prod_equiv e
  intro a
  have h : e a = j ↔ a = i := by rw [← hei,e.injective.eq_iff]
  simp [h]

theorem mark_raw_self (b : Bool) (M : Matrix I I ℂ_[p]) (i : Fin k) :
    (k.factorial:ℂ_[p])⁻¹ * markRaw b M M i = symTrace b k M := by
  simp [markRaw,markSum,markTerm,symTrace]

theorem mark_zero [CommSemiring R] (B M : Matrix I I R) (σ : Perm (Fin k)) :
    markSum B M (0 : Fin (k+1)) (Perm.decomposeFin.symm (0,σ)) =
      B.trace * ∑ x : Fin k → I, ∏ a, M (x (σ a)) (x a) := by
  unfold markSum
  rw [← Equiv.sum_comp (Fin.consEquiv (n:=k) fun _ => I),Fintype.sum_prod_type,Matrix.trace,
    Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp [markTerm,Fin.prod_univ_succ,Perm.decomposeFin_symm_apply_zero,
    Perm.decomposeFin_symm_apply_succ,Fin.consEquiv]

theorem mark_contract [CommSemiring R] (B M : Matrix I I R)
    (σ : Perm (Fin k)) (a : Fin k) (x : Fin k → I) :
    (∑ i : I, markTerm B M (0 : Fin (k+1))
      (Perm.decomposeFin.symm ((σ a).succ,σ)) (Fin.cons i x)) =
        markTerm (B*M) M a σ x := by
  let g := fun b => M (x (σ b)) (x b)
  have ht (i : I) : markTerm B M (0 : Fin (k+1))
      (Perm.decomposeFin.symm ((σ a).succ,σ)) (Fin.cons i x) =
      B (x (σ a)) i * M i (x a) * ∏ b ∈ univ.erase a, g b := by
    simp only [markTerm,Fin.prod_univ_succ,Perm.decomposeFin_symm_apply_zero,
      Perm.decomposeFin_symm_apply_succ,ite_true,Fin.cons_zero,Fin.cons_succ,
      Fin.succ_ne_zero,ite_false]
    rw [← Finset.mul_prod_erase _ _ (mem_univ a),Equiv.swap_apply_right,Fin.cons_zero,mul_assoc]
    congr 2
    refine prod_congr rfl fun b hb => ?_
    have he : (σ b).succ ≠ (σ a).succ :=
      fun h => (mem_erase.mp hb).1 (σ.injective (Fin.succ_injective _ h))
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) he,Fin.cons_succ]
  simp_rw [ht]
  rw [← Finset.sum_mul,markTerm,← Finset.mul_prod_erase _ _ (mem_univ a),
    ite_eq_left rfl,Matrix.mul_apply]
  congr 1
  exact prod_congr rfl fun _ h => (ite_eq_right (mem_erase.mp h).1).symm

theorem mark_nonzero [CommSemiring R] (B M : Matrix I I R) (σ : Perm (Fin k)) (a : Fin k) :
    markSum B M (0 : Fin (k+1)) (Perm.decomposeFin.symm ((σ a).succ,σ)) =
      markSum (B*M) M a σ := by
  unfold markSum
  rw [← Equiv.sum_comp (Fin.consEquiv (n:=k) fun _ => I),Fintype.sum_prod_type,Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => mark_contract _ _ _ _ _

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable {I : Type} [Fintype I] {k : ℕ}
open Equiv

def parity (b : Bool) (R : Type) [Ring R] : R := if b then -1 else 1

theorem orient_decompose_zero (b : Bool) (σ : Perm (Fin k)) :
    orient p b (Perm.decomposeFin.symm (0,σ)) = orient p b σ := by
  simp only [orient,Perm.decomposeFin.symm_sign,↓reduceIte,one_mul]

theorem orient_decompose_succ (b : Bool) (σ : Perm (Fin k)) (a : Fin k) :
    orient p b (Perm.decomposeFin.symm (a.succ,σ)) =
      parity b ℂ_[p] * orient p b σ := by
  cases b <;> simp [orient,parity,Perm.decomposeFin.symm_sign]

def rawSym (b : Bool) (k : ℕ) (M : Matrix I I ℂ_[p]) :=
  ∑ σ : Perm (Fin k), orient p b σ * ∑ x : Fin k → I, ∏ i, M (x (σ i)) (x i)

theorem raw_step (b : Bool) (k : ℕ) (B M : Matrix I I ℂ_[p]) :
    markRaw b B M (0 : Fin (k+1)) =
      B.trace * rawSym b k M + parity b ℂ_[p] * ∑ i : Fin k, markRaw b (B*M) M i := by
  unfold markRaw
  rw [← Equiv.sum_comp (Perm.decomposeFin (n:=k)).symm,Fintype.sum_prod_type,
    Fin.sum_univ_succ]
  congr 1
  · unfold rawSym
    rw [Finset.mul_sum]
    simp_rw [orient_decompose_zero,mark_zero]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.sum_comp σ,Finset.mul_sum]
  simp_rw [orient_decompose_succ,mark_nonzero,mul_assoc]

def markVal (b : Bool) (k : ℕ) (B M : Matrix I I ℂ_[p]) :=
  match k with
  | 0 => (0 : ℂ_[p])
  | m+1 => ((m+1).factorial:ℂ_[p])⁻¹ * markRaw b B M (0 : Fin (m+1))

theorem raw_to_mark (b : Bool) (k : ℕ) (B M : Matrix I I ℂ_[p]) :
    (k.factorial:ℂ_[p])⁻¹ * ∑ i : Fin k, markRaw b B M i =
      (k:ℂ_[p]) * markVal b k B M := by
  cases k with
  | zero => simp
  | succ k =>
    simp_rw [fun i : Fin (k+1) => markRaw_eq b B M i 0,Finset.sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,markVal]
    exact mul_left_comm _ _ _

theorem mark_rec (b : Bool) (k : ℕ) (B M : Matrix I I ℂ_[p]) :
    ((k+1:ℕ) : ℂ_[p]) * markVal b (k+1) B M =
      B.trace * symTrace b k M + parity b ℂ_[p] * (k * markVal b k (B*M) M) := by
  rw [markVal,← raw_to_mark,raw_step,Nat.factorial_succ,Nat.cast_mul,mul_inv_rev,
    ← mul_assoc,mul_left_comm ((k+1:ℕ):ℂ_[p]),mul_inv_cancel₀ (show ((k+1:ℕ) : ℂ_[p]) ≠ 0 by exact_mod_cast Nat.succ_ne_zero k),mul_one]
  change _ = B.trace * ((k.factorial:ℂ_[p])⁻¹ * rawSym b k M) + _
  ring

theorem mark_iter (b : Bool) (k : ℕ) (B M : Matrix I I ℂ_[p]) [DecidableEq I] :
    (k:ℂ_[p]) * markVal b k B M =
      ∑ i ∈ range k, parity b ℂ_[p] ^ i * (B * M^i).trace * symTrace b (k-(i+1)) M := by
  induction k generalizing B with
  | zero => simp
  | succ k ih =>
    rw [mark_rec,ih,Finset.sum_range_succ',Finset.mul_sum,add_comm]
    simp only [pow_zero,one_mul,Nat.add_sub_cancel,mul_one]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.succ_sub_succ_eq_sub, Matrix.mul_assoc,← pow_succ',pow_succ']
    ring

theorem symTrace_rec (b : Bool) (k : ℕ) (M : Matrix I I ℂ_[p]) [DecidableEq I] :
    (k:ℂ_[p]) * symTrace b k M =
      ∑ i ∈ range k, parity b ℂ_[p] ^ i * (M^(i+1)).trace * symTrace b (k-(i+1)) M := by
  cases k with
  | zero => simp
  | succ k =>
    rw [← mark_raw_self b M (0:Fin (k+1))]
    simpa only [markVal,pow_succ' M] using mark_iter b (k+1) M M

theorem symTrace_zero (b : Bool) (M : Matrix I I ℂ_[p]) :
    symTrace b 0 M = 1 := by
  simp [symTrace,orient,Nat.factorial]

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable {I : Type} [Fintype I] {k : ℕ}
open Equiv

variable [DecidableEq I]

def symSeries (b : Bool) (M : Matrix I I ℂ_[p]) : PS ℂ_[p] :=
  PowerSeries.mk fun k => parity b ℂ_[p] ^ k * symTrace b k M

theorem parity_rec [CommRing R] (b : Bool) {i k : ℕ} (hi : i < k) :
    parity b R ^ k * parity b R ^ i = parity b R * parity b R ^ (k - (i+1)) := by
  have h : parity b R * parity b R = 1 := by cases b <;> simp [parity]
  rw [← pow_add,show k+i = i+i+(k-(i+1)+1) by omega,pow_add,pow_add,
    ← mul_pow,h,one_pow,one_mul,pow_succ']

theorem symSeries_zeta (b : Bool) (M : Matrix I I ℂ_[p]) :
    IsZeta (fun s => parity b ℂ_[p] * (M^s).trace) (symSeries b M) := by
  apply IsZeta.of_coeff
  · simp [symSeries,symTrace_zero]
  intro k
  simp only [symSeries,PowerSeries.coeff_mk]
  rw [mul_left_comm,symTrace_rec,Finset.mul_sum]
  refine Finset.sum_bij (fun i _ => i+1) (fun i hi => mem_Icc.mpr
    ⟨by omega,mem_range.mp hi⟩) (fun _ _ _ _ h => Nat.succ.inj h) ?_ ?_
  · intro j hj
    obtain ⟨h1,h2⟩ := mem_Icc.mp hj
    exact ⟨j-1,mem_range.mpr (by omega),by omega⟩
  intro i hi
  rw [← mul_assoc,← mul_assoc,parity_rec b (mem_range.mp hi)]
  ring

variable {H : Type} [Fintype H] [DecidableEq H]

def rootSeries (M : Matrix I I ℂ_[p]) (N : Matrix H H ℂ_[p]) : PS ℂ_[p] :=
  symSeries true M * symSeries false N

theorem rootSeries_zeta (M : Matrix I I ℂ_[p]) (N : Matrix H H ℂ_[p]) :
    IsZeta (fun s => (N^s).trace - (M^s).trace) (rootSeries M N) := by
  simpa only [parity,ite_true,Bool.false_eq_true,ite_false,neg_one_mul,one_mul,
    rootSeries,sub_eq_neg_add] using (symSeries_zeta true M).mul (symSeries_zeta false N)

theorem rootSeries_coeff (M : Matrix I I ℂ_[p]) (N : Matrix H H ℂ_[p]) (k : ℕ) :
    PowerSeries.coeff k (rootSeries M N) =
      ∑ i ∈ range (k+1), (-1:ℂ_[p])^i * ((packed true i M).trace *
        (packed false (k-i) N).trace) := by
  rw [rootSeries,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (symSeries true M) * PowerSeries.coeff j (symSeries false N))]
  simp [symSeries,packed_trace,parity,mul_assoc]

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable {I H : Type} {d : ℕ}
open scoped Kronecker

def pairSum (T : I → ℝ) (U : H → ℝ) (x : I × H) := T x.1 + U x.2

theorem charge_pair (p : ℕ) (T e : I → ℝ) (U g : H → ℝ) (x y : I × H) :
    charge p (pairSum T U) (pairSum e g) x y =
      charge p T e x.1 y.1 + charge p U g x.2 y.2 := by
  simp only [charge,pairSum]
  ring

variable [Fintype I] [Fintype H]

theorem pair_weight (T e : I → ℝ) (U g : H → ℝ) :
    stateWeight (pairSum T U) (pairSum e g) = stateWeight T e * stateWeight U g := by
  simp only [stateWeight,pairSum,Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [add_add_add_comm,decay_add (T x + e x)]

theorem slot_small {t : ℝ} (h : -1/6 ≤ t) : slotWeight t < 1 := by
  have h1 : decay (-1/6) < 4 := by
    apply lt_of_pow_lt_pow_left₀ (n:=6) (by norm_num)
    rw [← decay_mul]
    norm_num [decay]
  rw [slotWeight,div_lt_iff₀ (by norm_num : (0:ℝ)<4),one_mul]
  exact (decay_antitone h).trans_lt h1

theorem eulerWeight_pos (T e : I → ℝ) (h : ∀ i, -1/6 ≤ T i + e i) :
    0 < eulerWeight T e :=
  prod_pos fun i _ => inv_pos.mpr (sub_pos.mpr (slot_small (h i)))

variable [DecidableEq I] [DecidableEq H]

theorem forward_kron (M : ℕ → Matrix I I ℂ_[p]) (N : ℕ → Matrix H H ℂ_[p]) (s : ℕ) :
    forward (fun i => M i ⊗ₖ N i) s = forward M s ⊗ₖ forward N s := by
  induction s with
  | zero => rw [forward,forward,forward,Matrix.one_kronecker_one]
  | succ s ih => rw [forward,forward,forward,ih, Matrix.mul_kronecker_mul]

variable [Fintype J]

structure Frame (p d : ℕ) [Fact p.Prime] (J I : Type) [Fintype J] where
  op : ZMod d → (J → ℂ_[p]) → Matrix I I ℂ_[p]
  T : I → ℝ
  e : I → ℝ
  low : ∀ i, -1/6 ≤ T i + e i
  level : ∀ b i j, Envelope (fun z => op b z i j) (charge p T e i j)

namespace Frame

variable (F : Frame p d J I) (G : Frame p d J H)

def period (s : ℕ) (x : J → FExt p d s) :=
  forward (fun k => F.op k (fun j => allLift (x j)^(p^k))) (d*s)

def bound := eulerWeight F.T F.e

def twin (a b : ℕ) (u : ZMod d) (z : J → ℂ_[p]) :=
  packed true a (F.op u z) ⊗ₖ packed false b (G.op u z)

omit [DecidableEq I] in
theorem bound_pos : 0 < F.bound := eulerWeight_pos F.T F.e F.low

end Frame

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable {I H : Type} {d n : ℕ}
variable [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H] [Fintype J]
open scoped Kronecker

namespace Frame
variable (F : Frame p d J I) (G : Frame p d J H)

theorem twin_level (a b : ℕ) (u : ZMod d)
    (x y : Occupied I a × Occupied H b) :
    Envelope (fun z => F.twin G a b u z x y)
      (charge p (pairSum (pack F.T) (pack G.T)) (pairSum (pack F.e) (pack G.e)) x y) := by
  rw [charge_pair]
  exact (envelope_pack (F.level u) true a x.1 y.1).mul
    (envelope_pack (G.level u) false b x.2 y.2)

omit [Fintype I] [Fintype H] in
theorem twin_low {a b : ℕ} (h : a+b ≤ n) (x : Occupied I a × Occupied H b) :
    -(7*(n:ℝ)/12) ≤ pairSum (pack F.T) (pack G.T) x + pairSum (pack F.e) (pack G.e) x := by
  unfold pairSum
  have hi : (a:ℝ)+b ≤ n := by exact_mod_cast h
  linarith [pack_lower _ _ _ F.low x.1, pack_lower _ _ _ G.low x.2, Nat.cast_nonneg (α:=ℝ) n]

theorem twin_weight (a b : ℕ) :
    stateWeight (pairSum (pack F.T : Occupied I a → ℝ) (pack G.T : Occupied H b → ℝ))
      (pairSum (pack F.e) (pack G.e)) ≤ (4:ℝ)^(a+b) * (F.bound * G.bound) := by
  rw [pair_weight,pow_add,mul_mul_mul_comm]
  have h1 := pack_state_le _ _ a (fun i => slot_small (F.low i))
  have h2 := pack_state_le _ _ b (fun i => slot_small (G.low i))
  exact mul_le_mul h1 h2 (stateWeight_nn _ _)
    ((stateWeight_nn _ _).trans h1)

variable [NeZero d]

theorem twin_eval (a b s : ℕ) (hs : 1 ≤ s) :
    paramTrace (F.twin G a b) s = ∑ x : J → FExt p d s,
      (packed true a (F.period s x)).trace * (packed false b (G.period s x)).trace := by
  unfold paramTrace
  refine sum_congr rfl fun x _ => ?_
  have hp := Nat.mul_pos (NeZero.pos d) hs
  simp only [period,twin,forward_kron,packed_forward _ _ _ hp,Matrix.trace_kronecker]

def allowance (J : Type) [Fintype J] (n : ℕ) (u : ℝ) :=
  2 * 2^Fintype.card J * (16:ℝ)^(7*(n:ℝ)/12) * (4^n*u)

theorem twin_cap {a b : ℕ} (h : a+b ≤ n) :
    realCap (paramTrace (F.twin G a b)) (((p:ℝ)^(7*(n:ℝ)/12))^d)
      (allowance J n (F.bound * G.bound)) := by
  refine (param_real (F:=F.twin G a b) (by positivity) (F.twin_low G h)
    (F.twin_level G a b)).mono ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (F.twin_weight G a b).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h)
    (mul_pos F.bound_pos G.bound_pos).le)

end Frame

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

variable {I H : Type} {d n : ℕ}
variable [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H] [Fintype J]
open scoped Kronecker

namespace Frame
variable (F : Frame p d J I) (G : Frame p d J H)

variable [NeZero d]

def aggregate (n s : ℕ) :=
  ∑ x : J → FExt p d s, ∑ k ∈ range n,
    PowerSeries.coeff k (rootSeries (F.period s x) (G.period s x))

def costBound (J : Type) [Fintype J] (n : ℕ) (u : ℝ) := (n:ℝ)^2 * allowance J n u

theorem aggregate_eq (n s : ℕ) (hs : 1 ≤ s) :
    F.aggregate G n s = ∑ k ∈ range n, ∑ i ∈ range (k+1),
      (-1:ℂ_[p])^i * paramTrace (F.twin G i (k-i)) s := by
  simp only [aggregate,rootSeries_coeff,twin_eval _ _ _ _ _ hs]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem radius_one (p : ℕ) [Fact p.Prime] (n d : ℕ) :
    1 ≤ ((p:ℝ)^(7*(n:ℝ)/12))^d :=
  one_le_pow₀ (Real.one_le_rpow (prime_real_lower p).le (by positivity))

theorem aggregate_cap (n : ℕ) :
    realCap (F.aggregate G n) (((p:ℝ)^(7*(n:ℝ)/12))^d)
      (costBound J n (F.bound * G.bound)) := by
  let R := ((p:ℝ)^(7*(n:ℝ)/12))^d
  let C := allowance J n (F.bound * G.bound)
  let f := fun k i s => (-1:ℂ_[p])^i * paramTrace (F.twin G i (k-i)) s
  have hR := radius_one p n d
  have hC : 0 ≤ C := by
    have := F.bound_pos
    have := G.bound_pos
    unfold C allowance
    positivity
  have hx (k : ℕ) (hk : k ∈ range n) :
      realCap (fun s => ∑ i ∈ range (k+1), f k i s) R (n*C) := by
    refine (realCap.sum _ (f k) (fun _ => C) hR (fun i hi => ?_)).mono ?_
    · have := mem_range.mp hi
      have := mem_range.mp hk
      exact (F.twin_cap G (a:=i) (b:=k-i) (by omega)).sign i
    rw [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast mem_range.mp hk) hC
  refine (realCap.sum _ _ _ hR hx).mono ?_ |>.congr (F.aggregate_eq G n)
  rw [sum_const,card_range,nsmul_eq_mul,costBound,sq,mul_assoc]

end Frame

end

end TgfqtShortProof
