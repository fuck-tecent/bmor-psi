import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.NoncommRing
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part044SpanMap
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part085Lyndon
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part088Spanning

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Action
section

/-!
# Filtered series estimates and the commutator calculus

We work with Δ(s) = h(s) − 1, also after change of coefficients
(particularly, reduction mod 2). At the end of this file we have the
filtration IA on the kernel of the character and its additive symbol
maps. We also prepare a technically stronger commutator estimate:
the action on generators may be particularly good for a filtration
where we discard some words. Then in this filtration we can not
only bound Δ of a commutator but compare it to the naive algebra
bracket. This will be useful in characteristic 2 after killing YY.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open OAI.NumberTheory.Transcendence.Curves Series
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman
namespace Actor

variable {A : Words ℂ Bool} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
variable (a : Actor A Γ)
variable {m n d e : ℕ} {s t : Γ}

variable {R : Type*} [CommRing R]

abbrev NC (R : Type*) := Words R Bool
abbrev Change (R : Type*) [CommRing R] := NC R →ₐ[R] NC R

section filtration

/-- Specifies the words tested and a notion of weight. -/
structure Probe where
  sees : List Bool → Prop
  factor {u v} : sees (u ++ v) → sees u ∧ sees v
  rank : List Bool → ℕ
  rank_add (u v) : rank (u ++ v) = rank u + rank v

def High (P : Probe) (n : ℕ) (f : NC R) : Prop :=
  ∀ w, P.sees w → P.rank w < n → f w = 0

variable {P : Probe} {f g : NC R}

namespace High

theorem mono (hf : High P n f) (hm : m ≤ n) : High P m f :=
  fun _ hw hl => hf _ hw (hl.trans_le hm)

@[simp] theorem bot : High P 0 f := fun _ _ hl => (Nat.not_lt_zero _ hl).elim

@[simp] theorem zero : High P n (0 : NC R) := fun _ _ _ => zero_apply _

theorem add (hf : High P n f) (hg : High P n g) : High P n (f+g) :=
  fun _ hw hl => by rw [Series.add_apply,hf _ hw hl,hg _ hw hl,add_zero]

theorem sub (hf : High P n f) (hg : High P n g) : High P n (f-g) :=
  fun _ hw hl => by rw [Series.sub_apply,hf _ hw hl,hg _ hw hl,sub_zero]

theorem mul (hf : High P m f) (hg : High P n g) : High P (m+n) (f*g) := by
  intro w hw hl
  rw [Series.mul_apply _ _ Bound.top_allows]
  refine Finset.sum_eq_zero fun ⟨u,v⟩ huv => ?_
  obtain rfl := mem_splits.mp huv
  rw [P.rank_add] at hl
  obtain ⟨hu,hv⟩ := P.factor hw
  by_cases h : P.rank (u,v).1 < m
  · rw [hf _ hu h, zero_mul]
  rw [hg _ hv (by omega),mul_zero]

theorem left (hf : High P n f) (g) : High P n (g*f) :=
  (bot.mul hf).mono (by omega)

theorem right (hf : High P n f) (g) : High P n (f*g) := hf.mul bot

theorem cancel {g : NC R} (hg : aug g = 1) (h : High P n (g*f)) :
    High P n f := by
  simpa [← mul_assoc,Ring.inverse_mul_cancel _ (isUnit_of_aug_one hg)] using
    h.left (Ring.inverse g)

end High

def allWords : Probe where
  sees _ := True
  factor := fun _ => ⟨trivial,trivial⟩
  rank := List.length
  rank_add _ _ := List.length_append

theorem high_iff : High allWords n f ↔ f.OrderGE n :=
  ⟨fun h _ => h _ trivial, fun h _ _ => h _⟩

/-- Rank here is ordinary length. -/
def SeesLength (P : Probe) : Prop := P.rank = List.length

theorem sees_all : SeesLength allWords := rfl

theorem SeesLength.high (hp : SeesLength P) (h : f.OrderGE n) :
    High P n f := by intro w _; rw [hp]; exact h w

def Aug (F : Change R) := ∀ i, aug (F (X i)) = 0

theorem aug_id : Aug (AlgHom.id R (NC R)) := fun _ => aug_X _

theorem Aug.eq {F : Change R} (h : Aug F) :
    F = Series.subst (fun i => F (X i)) h :=
  alg_ext_aug (fun i => (Series.subst_X (fun j => F (X j)) h i).symm) h

private theorem Aug.coeff {F : Change R} (h : Aug F) (f : NC R) (w : List Bool) :
    F f w = ∑ v : Word Bool w.length, f v • F (W v) w := by
  erw [h.eq, subst_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  exact congrArg (fun s : NC R => s w) (Series.subst_W (fun i => F (X i)) h v.val).symm

/-- Difference estimate for changes, by testing words. -/
theorem difference {F G : Change R} (hF : Aug F) (hG : Aug G) (b : ℕ)
    (hg : ∀ i, High P b (G (X i)))
    (h : ∀ i, High P (d+b) (F (X i) - G (X i)))
    (hf : f.OrderGE n) :
    High P (d+n*b) (F f - G f) := by
  have ord (i) : High P b (F (X i)) := by
    simpa using ((h i).mono (by omega : b ≤ _)).add (hg i)
  have ordW (v : List Bool) : High P (v.length*b) (G (W v)) := by
    induction v with
    | nil => simp
    | cons i v ih =>
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm,W_cons,map_mul]
      exact (hg i).mul ih
  have step (v : List Bool) :
      High P (d+v.length*b) (F (W v) - G (W v)) := by
    induction v with
    | nil => simp
    | cons i v ih =>
      rw [List.length_cons,Nat.succ_mul,W_cons,map_mul,map_mul,show _ - _ =
        F (X i)*(F (W v)-G (W v)) + (F (X i)-G (X i))*G (W v) from ?_]
      · exact (((ord i).mul ih).mono (by omega)).add (((h i).mul (ordW v)).mono (by omega))
      noncomm_ring
  intro w hw hl
  rw [Series.sub_apply,hF.coeff,hG.coeff,← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [← smul_sub, ← Series.sub_apply]
  by_cases hv : v.val.length < n
  · rw [hf _ hv,zero_smul]
  rw [step _ _ hw (hl.trans_le (by gcongr; omega)),smul_zero]

theorem difference_length (hp : SeesLength P) {F G : Change R} (hF : Aug F) (hG : Aug G)
    (h : ∀ i, High P (d+1) (F (X i) - G (X i)))
    (hf : f.OrderGE n) :
    High P (d+n) (F f - G f) := by
  simpa using difference hF hG 1 (fun i => hp.high (orderGE_one.mpr (hG i))) h hf

theorem difference_const {F G : Change R} (hF : Aug F) (hG : Aug G)
    (h : ∀ i, High P d (F (X i) - G (X i))) (f) :
    High P d (F f - G f) :=
  difference hF hG 0 (fun _ => High.bot) h (orderGE_zero f)

/-- Read off one more order. -/
theorem next (hf : f.OrderGE n) (h : ∀ w : List Bool, w.length = n → f w = 0) :
    f.OrderGE (n+1) := by
  intro w hw
  rcases (Nat.lt_succ_iff.mp hw).lt_or_eq with hl|hl
  · exact hf w hl
  exact h w hl

theorem agree (h : (f-g).OrderGE n) {w : List Bool} (hw : w.length < n) :
    f w = g w := by simpa [sub_eq_zero] using h w hw

theorem extend_order (h : (f-g).OrderGE n) (hg : g.OrderGE n) :
    f.OrderGE n := by simpa using h.add hg

theorem extend_order' (h : (f-g).OrderGE n) (hf : f.OrderGE n) :
    g.OrderGE n := by simpa using hf.sub h

end filtration

section change

variable (ρ : ℤ_[2] →+* R)

def Δ (s : Γ) : NC R := Series.map ρ (a.h s) - 1

abbrev delta (s : Γ) : NC ℤ_[2] := a.Δ (.id _) s

@[simp] theorem aug_Δ (s) : aug (a.Δ ρ s) = 0 := by simp [Δ,a.aug_h]

theorem order_one (s) : (a.Δ ρ s).OrderGE 1 := orderGE_one.mpr (a.aug_Δ ..)

theorem map_h (s) : Series.map ρ (a.h s) = 1 + a.Δ ρ s := by simp [Δ]

@[simp] theorem Δ_one : a.Δ ρ 1 = 0 := by simp [Δ,a.h_one]

@[simp] theorem Δ_c : a.Δ ρ a.c = 0 := by simp [Δ,a.h_c]

@[simp] theorem map_delta (s) : Series.map ρ (a.delta s) = a.Δ ρ s := by
  simp [delta,Δ]

theorem Δ_apply (s w) : a.Δ ρ s w = ρ (a.delta s w) := by
  rw [← map_delta, map_apply]

def act (s : Γ) : Change R :=
  Series.subst (fun i => Series.map ρ (a.φ s (X i))) (by simp [a.aug_φ])

theorem augAct (s) : Aug (a.act ρ s) := by intro i; simp [act,a.aug_φ]

theorem map_φ (s f) : Series.map ρ (a.φ s f) = a.act ρ s (Series.map ρ f) := by
  have h : Aug (a.φ s) := by intro i; rw [a.aug_φ,aug_X]
  erw [h.eq,map_subst]; rfl

theorem cocycle (s t) :
    1 + a.Δ ρ (s*t) = (1 + a.Δ ρ s) * a.act ρ s (1 + a.Δ ρ t) := by
  simp only [← map_h,a.h_mul,map_mul,map_φ]

theorem extend_right (s t) :
    a.Δ ρ (s*t) - a.Δ ρ s = (1 + a.Δ ρ s) * a.act ρ s (a.Δ ρ t) := by
  have h := a.cocycle ρ s t
  rw [map_add,map_one,mul_add,mul_one,add_assoc,add_right_inj] at h
  rw [h]; abel

theorem act_c (i) : (1 + X i) * a.act ρ a.c (1 + X i) = 1 := by
  have h := congrArg (Series.map ρ) (a.φ_c i)
  rw [map_mul,map_φ,map_add,map_one,map_X] at h
  exact h

/-- Controlled action on inertia. -/
def Inertia (s : Γ) (P : Bool → NC R) : Prop :=
  a.act ρ s (1 + X false) = P false ∧
  (1 + a.Δ ρ s) * a.act ρ s (1 + X true) = P true * (1 + a.Δ ρ s)

theorem inertia_one (h : a.χ s = 1) :
    a.Inertia ρ s (fun i => 1 + X i) := by
  obtain ⟨hx,hy⟩ := a.φ_ker h
  apply_fun Series.map ρ at hx hy
  simp only [map_mul,map_φ,map_h,map_add (Series.map ρ),map_one,map_X] at hx hy
  exact ⟨hx,hy⟩

theorem inertia_g : a.Inertia ρ a.g (fun i => (1 + X i)^5) := by
  obtain ⟨hx,hy⟩ := a.φ_g
  apply_fun Series.map ρ at hx hy
  simp only [map_mul,map_pow,map_φ,map_h,map_add (Series.map ρ),map_one,map_X] at hx hy
  exact ⟨hx,hy⟩

variable {a ρ} {P : Probe}

theorem conjugate {u p q v : NC R} (hu : aug u = 1)
    (eq : u * (1+v) = p * u)
    (hp : High P n (p-(1+q)))
    (hc : High P n (q*(u-1)-(u-1)*q)) :
    High P n (v-q) := by
  refine High.cancel hu ?_
  rw [show u*(v-q) = u*(1+v)-u-u*q from by noncomm_ring,eq,
    show p*u-u-u*q = (p-(1+q))*u + (q*(u-1)-(u-1)*q) from by noncomm_ring]
  exact (hp.right _).add hc

theorem Inertia.approx {p q : Bool → NC R} (h : a.Inertia ρ s p)
    (hp : ∀ i, High P n (p i - (1 + q i)))
    (hc : High P n (q true * a.Δ ρ s - a.Δ ρ s * q true)) (i) :
    High P n (a.act ρ s (X i) - q i) := by
  cases i with
  | false => simpa [← h.1] using hp false
  | true =>
    have eq := h.2
    rw [map_add,map_one] at eq
    exact conjugate (by simp) eq (hp true) (by simpa)

variable (a ρ) in
def Near (s : Γ) (P : Probe) (d : ℕ) : Prop :=
  ∀ i, High P (d+1) (a.act ρ s (X i) - X i)

theorem commY_high (hs : (a.Δ ρ s).OrderGE d) :
    High allWords (d+1) (X true * a.Δ ρ s - a.Δ ρ s * X true) := by
  rw [high_iff]
  refine OrderGE.sub ?_ (hs.mul (orderGE_X _))
  rw [Nat.add_comm]
  exact (orderGE_X _).mul hs

theorem near (h : a.χ s = 1) (hs : (a.Δ ρ s).OrderGE d) :
    a.Near ρ s allWords d :=
  (a.inertia_one ρ h).approx (q := X) (by simp) (commY_high hs)

theorem Near.err (h : a.Near ρ s P d) (hp : SeesLength P) (ht : (a.Δ ρ t).OrderGE e) :
    High P (d+e) (a.Δ ρ (s*t) - a.Δ ρ s - a.Δ ρ t - a.Δ ρ s * a.Δ ρ t) := by
  have high : High P (d+e) (a.act ρ s (a.Δ ρ t) - a.Δ ρ t) :=
    difference_length hp (a.augAct ρ s) aug_id h ht
  rw [extend_right,sub_sub,← one_add_mul,← mul_sub]
  exact high.left _

theorem translate (h : a.χ s = 1) (hs : (a.Δ ρ s).OrderGE d)
    (ht : (a.Δ ρ t).OrderGE e) :
    (a.Δ ρ (s*t) - a.Δ ρ t - a.Δ ρ s).OrderGE (d+e) := by
  rw [sub_right_comm]
  exact extend_order (high_iff.mp ((near h hs).err sees_all ht)) (hs.mul ht)

theorem translate_top (h : a.χ s = 1) (hs : (a.Δ ρ s).OrderGE d)
    (t) :
    (a.Δ ρ (s*t) - a.Δ ρ t - a.Δ ρ s).OrderGE (d+1) :=
  translate h hs (a.order_one ρ t)

theorem translate_order (h : a.χ s = 1) (hs : (a.Δ ρ s).OrderGE d) (t) :
    (a.Δ ρ (s*t) - a.Δ ρ t).OrderGE d :=
  extend_order ((translate_top h hs t).mono (by omega)) hs

theorem χ_div (h : a.χ s = a.χ t) : a.χ (s/t) = 1 := by
  rw [div_eq_mul_inv,map_mul,h,←map_mul,mul_inv_cancel,map_one]

theorem reflect (h : a.χ s = a.χ t)
    (hd : (a.Δ ρ s - a.Δ ρ t).OrderGE d) :
    (a.Δ ρ (s/t)).OrderGE d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hl := translate_top (χ_div h) (ih (hd.mono (by omega))) t
    rw [div_mul_cancel] at hl
    exact extend_order' hl hd

theorem reflect_top (h : a.χ s = a.χ t)
    (hd : (a.Δ ρ (s/t)).OrderGE d) :
    (a.Δ ρ s - a.Δ ρ t - a.Δ ρ (s/t)).OrderGE (d+1) := by
  simpa using translate_top (χ_div h) hd t

theorem χ_swap (a : Actor A Γ) (s t) : a.χ (s*t) = a.χ (t*s) := by
  simp [mul_comm]

end change

section commutator

/-- Group commutator, in the orientation used here. -/
def comm (s t : Γ) : Γ := (s*t)/(t*s)

@[simp] theorem χ_comm (s t) : a.χ (comm s t) = 1 := χ_div (a.χ_swap s t)

variable {a} {ρ : ℤ_[2] →+* R}

theorem swap_est {P : Probe} (hp : SeesLength P)
    (hs : (a.Δ ρ s).OrderGE d) (ht : (a.Δ ρ t).OrderGE e) {k : ℕ}
    (ns : a.Near ρ s P (d+k)) (nt : a.Near ρ t P (e+k)) :
    High P (d+e+k)
      (a.Δ ρ (s*t) - a.Δ ρ (t*s) - (a.Δ ρ s * a.Δ ρ t - a.Δ ρ t * a.Δ ρ s)) := by
  have h := ns.err hp ht
  have h' := nt.err hp hs
  rw [show d+k+e=d+e+k by omega] at h
  rw [show e+k+d=d+e+k by omega] at h'
  convert h.sub h' using 1; abel

theorem comm_order
    (hs : (a.Δ ρ s).OrderGE d) (ht : (a.Δ ρ t).OrderGE e)
    (ns : a.Near ρ s allWords d) (nt : a.Near ρ t allWords e) :
    (a.Δ ρ (comm s t)).OrderGE (d+e) := by
  apply reflect (a.χ_swap ..)
  apply extend_order (high_iff.mp (swap_est sees_all hs ht (k:=0) ns nt))
  exact (hs.mul ht).sub ((ht.mul hs).mono (by omega))

theorem comm_approx {P : Probe} (hp : SeesLength P)
    (hs : (a.Δ ρ s).OrderGE d) (ht : (a.Δ ρ t).OrderGE e)
    (hc : (a.Δ ρ (comm s t)).OrderGE (d+e))
    (ns : a.Near ρ s P (d+1)) (nt : a.Near ρ t P (e+1)) :
    High P (d+e+1) (a.Δ ρ (comm s t) - (a.Δ ρ s * a.Δ ρ t - a.Δ ρ t * a.Δ ρ s)) := by
  have h := hp.high (reflect_top (a.χ_swap s t) hc)
  simpa [comm] using (swap_est hp hs ht ns nt).sub h

end commutator

/-- Filtration on the kernel. -/
structure IA (d : ℕ) (s : Γ) : Prop where
  ker : a.χ s = 1
  ord : (a.delta s).OrderGE d

@[simp] theorem ia_one : a.IA d 1 := ⟨by simp, by simp [delta]⟩

theorem continuous_delta (w : List Bool) : Continuous (fun s => a.delta s w) := by
  simp only [delta,Δ,map_id,Series.sub_apply]
  exact (a.continuous_h w).sub continuous_const

theorem compact_ia (d) : IsCompact {s | a.IA d s} := by
  let := a.compact
  rw [show {s | a.IA d s} =
    {s | a.χ s = 1} ∩ ⋂ (w : List Bool) (_ : w.length < d), {s | a.delta s w = 0} from ?_]
  · exact ((isClosed_eq a.continuous_χ continuous_const).inter
      (isClosed_iInter fun w => isClosed_iInter fun _ =>
        isClosed_eq (a.continuous_delta w) continuous_const)).isCompact
  · ext
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
    exact ⟨fun h => ⟨h.ker,h.ord⟩, fun h => ⟨h.1,h.2⟩⟩

namespace IA
variable {a}

theorem map (hs : a.IA d s) (ρ : ℤ_[2] →+* R) :
    (a.Δ ρ s).OrderGE d := by
  rw [← map_delta]; exact hs.ord.map ρ

theorem mono (hs : a.IA d s) (he : e ≤ d) : a.IA e s :=
  ⟨hs.ker, hs.ord.mono he⟩

theorem mul (hs : a.IA d s) (ht : a.IA d t) : a.IA d (s*t) :=
  ⟨by simp [hs.ker,ht.ker], extend_order (translate_order hs.ker hs.ord t) ht.ord⟩

theorem pow (hs : a.IA d s) (k : ℕ) : a.IA d (s^k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; exact ih.mul hs

theorem mul_apply (hs : a.IA d s) (t) {w : List Bool} (hw : w.length ≤ d) :
    a.delta (s*t) w = a.delta t w + a.delta s w := by
  rw [add_comm, ← sub_eq_iff_eq_add, ← Series.sub_apply]
  exact agree (translate_top hs.ker hs.ord t) (by omega)

theorem pow_apply (hs : a.IA d s) (k : ℕ) {w : List Bool} (hw : w.length ≤ d) :
    a.delta (s^k) w = k * a.delta s w := by
  induction k with
  | zero => simp [delta]
  | succ k ih =>
    rw [pow_succ', hs.mul_apply _ hw, ih,Nat.cast_succ,add_mul,one_mul]

theorem comm_normal (hs : a.IA d s) (t) : a.IA d (comm s t) := by
  have h : (a.delta (t*s) - a.delta t).OrderGE d := by
    rw [extend_right]
    exact (hs.ord.alg _ (a.augAct _ t)).mul_left _
  exact ⟨a.χ_comm .., reflect (a.χ_swap ..) (by
    simpa using (translate_order hs.ker hs.ord t).sub h)⟩

theorem comm_add (hs : a.IA d s) (ht : a.IA e t) : a.IA (d+e) (comm s t) :=
  ⟨a.χ_comm .., comm_order hs.ord ht.ord (near hs.ker hs.ord) (near ht.ker ht.ord)⟩

end IA

section scale

/-- Scale both letters. -/
def scale (r : R) : Change R :=
  Series.subst (fun i => r • X i) (by simp)

@[simp] theorem scale_X (r : R) (i) : scale r (X i) = r • X i := subst_X ..

theorem augScale (r : R) : Aug (scale r) := by intro; simp

theorem scale_W (r : R) (w : List Bool) :
    scale r (W w) = r ^ w.length • W w := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [W_cons,map_mul,scale_X,ih,smul_mul_assoc,mul_smul_comm,List.length_cons,
      pow_succ',mul_smul]

theorem scale_apply (r : R) (f) (w : List Bool) :
    scale r f w = r ^ w.length * f w := by
  rw [(augScale r).coeff,Finset.sum_eq_single_of_mem (⟨w,le_refl _⟩ : Word _ w.length) (by simp)]
  · simp [scale_W,mul_comm]
  · intro v _ hv
    have : v.val ≠ w := fun h => hv (BWord.ext h)
    simp [scale_W,this]

theorem leading_scale {F : Change R} (hF : Aug F) (r : R)
    (hx : ∀ i, (F (X i) - r • X i).OrderGE 2)
    {f : NC R} (hf : f.OrderGE d) :
    (F f - scale r f).OrderGE (d+1) := by
  rw [← high_iff,Nat.add_comm]
  exact difference_length sees_all hF (augScale r) (fun i => by rw [scale_X,high_iff]; exact hx i) hf

theorem leading_apply {F : Change R} (hF : Aug F) (r : R)
    (hx : ∀ i, (F (X i) - r • X i).OrderGE 2)
    {f g : NC R} (hf : f.OrderGE d) (hg : aug g = 1)
    {w : List Bool} (hw : w.length ≤ d) :
    (g * F f) w = r ^ w.length * f w := by
  have high := ((orderGE_one.mpr (by simp [hg] : aug (g-1) = 0)).mul (hf.alg F hF))
  rw [sub_mul,one_mul] at high
  rw [agree high (by omega), agree (leading_scale hF r hx hf) (by omega),scale_apply]

theorem one_plus_power {f : NC R} (hf : f.OrderGE 1) (k : ℕ) :
    ((1 + f)^k - (1 + (k:R) • f)).OrderGE 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ,add_smul,one_smul]
    convert! (ih.mul_right (1+f)).add ((hf.smul (k:R)).mul hf) using 1
    noncomm_ring

theorem act_g_leading (ρ : ℤ_[2] →+* R) (i) :
    (a.act ρ a.g (X i) - (5:R) • X i).OrderGE 2 := by
  rw [← high_iff]
  refine (a.inertia_g ρ).approx (q := fun i => (5:R) • X i) (fun j => ?_) ?_ i
  · rw [high_iff]; simpa using one_plus_power (R:=R) (orderGE_X j) 5
  · rw [smul_mul_assoc,mul_smul_comm,← smul_sub,high_iff]
    exact (high_iff.mp (commY_high (a.order_one ρ a.g))).smul _

/-- Weight separation step: a twisted commutator raises the IA level. -/
theorem IA.raise {a : Actor A Γ} (hs : a.IA d s) :
    a.IA (d+1) ((a.g*s) / (s^(5^d) * a.g)) := by
  let t := s^(5^d)
  have ht : a.IA d t := hs.pow _
  have h : a.χ (a.g*s) = a.χ (t*a.g) := by simp [hs.ker,ht.ker]
  refine ⟨χ_div h, reflect h ?_⟩
  intro w hw
  rw [Series.sub_apply,ht.mul_apply _ (by omega), ← sub_sub, ← Series.sub_apply,
    extend_right, leading_apply (a.augAct _ _) 5 (a.act_g_leading _) hs.ord (by simp) (by omega),
    hs.pow_apply (5^d) (by omega)]
  rcases (Nat.lt_succ_iff.mp hw).lt_or_eq with h|h
  · simp [hs.ord w h]
  · simp [h]

end scale

end Actor

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Orbit
section

/-!
# Functions on the period orbit

The IA filtration gives translations in successive weights.
Orbit points satisfy all rational relations of the initial values.
Using this in weight ≤ 2 gives important seed information on the
cocycle. In depth one we obtain a more precise transformation law
for the displacements; we only need to know the law along certain
elements, for which we can explicitly calculate the transformed loop
generators.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open OAI.NumberTheory.Transcendence.Curves Series
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman
namespace Actor

variable {A : Words ℂ Bool} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
variable (a : Actor A Γ)
variable {m n d e : ℕ} {s t : Γ}

theorem period_ne : period ≠ 0 := by simp [period,Real.pi_ne_zero]

def Z (s : Γ) := A * a.ψ (1 + a.Δ a.ι s)

theorem transfer_point (s : Γ) (p : MvPolynomial (Option (List Bool)) ℚ)
    (h : MvPolynomial.aeval (tuple A period) p = 0) :
    MvPolynomial.aeval (tuple (a.Z s) (a.ι (a.χ s) * period)) p = 0 := by
  rw [Z,← map_h]; exact a.transfer s p h

theorem transfer_zero {w : List Bool} (h : A w = 0) (s : Γ) : a.Z s w = 0 := by
  simpa [tuple] using a.transfer_point s (MvPolynomial.X (some w)) (by simpa [tuple])

@[simp] theorem Z_one : a.Z 1 = A := by simp [Z]

@[simp] theorem Z_c : a.Z a.c = A := by simp [Z]

@[simp] theorem Z_mul_c (s : Γ) : a.Z (s*a.c) = a.Z s := by
  rw [Z,cocycle]; simp [Z]

include a in
theorem aug_assoc : aug A = 1 := a.kz.nil

@[simp] theorem aug_Z (s) : aug (a.Z s) = 1 := by simp [Z,a.aug_assoc,a.aug_ψ]

theorem Z_diff (s t) :
    a.Z s - a.Z t = A * a.ψ (a.Δ a.ι s - a.Δ a.ι t) := by
  rw [Z,Z,←mul_sub,←map_sub]; simp

theorem Z_base (s) :
    a.Z s - A = A * a.ψ (a.Δ a.ι s) := by simpa using a.Z_diff s 1

theorem Z_extend (s t) :
    a.Z (s*t) - a.Z s = a.Z s * a.ψ (a.act a.ι s (a.Δ a.ι t)) := by
  rw [Z_diff,extend_right,map_mul,← mul_assoc,Z]

theorem augPsi : Aug a.ψ := by intro i; rw [a.aug_ψ,aug_X]

theorem ψ_leading (i : Bool) :
    (a.ψ (X i) - period • X i).OrderGE 2 := by
  rw [← high_iff]
  have hx : High allWords 2
      (exp (period • X i) - (1 + period • X i) : NC ℂ) := by
    rw [high_iff]
    refine next (by simp : OrderGE _ 1) ?_
    intro w hw
    obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp hw; simp
  cases i with
  | false => simpa [← a.ψ_X] using hx
  | true =>
    have eq := a.ψ_Y
    rw [map_add,map_one] at eq
    refine conjugate a.aug_assoc eq hx ?_
    have h : (A - 1).OrderGE 1 := by simp [a.aug_assoc]
    have hp : (period • X true : NC ℂ).OrderGE 1 := by simp
    rw [high_iff]
    exact (hp.mul h).sub (h.mul hp)

/-- First-order displacement on the orbit. -/
theorem displacement (hs : (a.delta s).OrderGE d) {w : List Bool} (hw : w.length ≤ d) :
    a.Z s w - A w = period ^ w.length * a.ι (a.delta s w) := by
  rw [← Series.sub_apply,Z_base,← map_delta,leading_apply a.augPsi period a.ψ_leading
    (hs.map _) a.aug_assoc hw,map_apply]

theorem delta_zero (hs : (a.delta s).OrderGE d)
    {w : List Bool} (hw : w.length ≤ d) (h : a.Z s w = A w) :
    a.delta s w = 0 := by
  have e := a.displacement hs hw
  rw [h,sub_self] at e
  apply a.injective; rw [map_zero]
  exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ period_ne)

theorem IA.translate_Z {a : Actor A Γ} (hs : a.IA d s) (t)
    {w : List Bool} (hw : w.length ≤ d) :
    a.Z (s*t) w = a.Z t w + period ^ w.length * a.ι (a.delta s w) := by
  rw [add_comm,← sub_eq_iff_eq_add,← Series.sub_apply,Z_diff,
    leading_apply a.augPsi period a.ψ_leading (translate_order hs.ker (hs.map _) _)
      a.aug_assoc hw,
    agree (translate_top hs.ker (hs.map _) _) (by omega), Δ_apply]

theorem IA.fixed {a : Actor A Γ} (hs : a.IA d s) (t)
    {w : List Bool} (hw : w.length < d) :
    a.Z (s*t) w = a.Z t w := by
  rw [hs.translate_Z t hw.le, hs.ord w hw]; simp

/-! ## First terms -/

theorem delta_two (s) : (a.delta s).OrderGE 2 := by
  refine next (a.order_one _ _) ?_
  intro w hw
  refine a.delta_zero (a.order_one _ _) hw.le ?_
  obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp hw
  rw [a.transfer_zero (a.kz.letter i),a.kz.letter]

/-- Bracket of the two letters. -/
def bracketXY (R : Type*) [CommRing R] : NC R :=
  W [false,true] - W [true,false]

theorem bracket_order (R : Type*) [CommRing R] : (bracketXY R).OrderGE 2 :=
  (orderGE_W _).sub (orderGE_W _)

@[simp] theorem map_bracket {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S) :
    Series.map ρ (bracketXY R) = bracketXY S := by simp [bracketXY]

include a in
theorem first_value {w : List Bool} (hw : w.length = 2) :
    24 * A w = period^2 * bracketXY ℂ w := by
  have he : 24 * A [false,true] = period^2 := by
    rw [a.kz.digit_two,period,mul_pow,Complex.I_sq]; ring
  have hs := a.kz.shuffle [true] [false]
  rw [a.kz.letter,zero_mul,shuffleSum_cons_cons] at hs
  rcases w with _|⟨i,w⟩
  · simp at hw
  obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp (show w.length=1 by simpa using hw)
  by_cases e : i = j
  · subst j
    have hz : A [i,i] = 0 := a.kz.replicate i (by decide : 2 ≠ 0)
    cases i <;> simp [bracketXY,hz]
  simp at hs
  cases i <;> cases j <;> simp_all [bracketXY]
  linear_combination 24 * hs - he

theorem Z_first (s : Γ) {w : List Bool} (hw : w.length = 2) :
    24 * a.Z s w = (a.ι (a.χ s) * period)^2 * bracketXY ℂ w := by
  have hb : algebraMap ℚ ℂ (bracketXY ℚ w) = bracketXY ℂ w := by
    rw [← map_apply,map_bracket]
  have h := a.transfer_point s
    (24 * MvPolynomial.X (some w) - MvPolynomial.X none ^2 * MvPolynomial.C (bracketXY ℚ w))
  simp only [map_sub,map_mul,map_ofNat,map_pow,MvPolynomial.aeval_X,MvPolynomial.aeval_C,
    tuple,hb,sub_eq_zero] at h
  exact h (a.first_value hw)

theorem Z_xy (s : Γ) :
    a.Z s [false,true] = (a.ι (a.χ s) * period)^2/24 := by
  have h := a.Z_first s (w := [false,true]) rfl
  simp [bracketXY] at h
  linear_combination h/24

theorem ker_ia (h : a.χ s = 1) : a.IA 3 s := by
  refine ⟨h,next (a.delta_two s) (fun w hw => a.delta_zero (a.delta_two s) hw.le ?_)⟩
  apply mul_left_cancel₀ (by norm_num : (24 : ℂ) ≠ 0)
  rw [a.Z_first s hw,h,map_one,one_mul,a.first_value hw]

theorem delta_g :
    (a.delta a.g - bracketXY ℤ_[2]).OrderGE 3 := by
  refine next ((a.delta_two _).sub (bracket_order _)) ?_
  intro w hw
  rw [Series.sub_apply,sub_eq_zero]
  apply a.injective
  rw [← map_apply a.ι (bracketXY _),map_bracket]
  apply mul_left_cancel₀ (pow_ne_zero w.length period_ne)
  rw [← a.displacement (a.delta_two _) hw.le,hw]
  have h := a.Z_first a.g hw
  rw [a.χ_g,map_ofNat] at h
  linear_combination h/24 - a.first_value hw/24

theorem Δ_g {R : Type*} [CommRing R] (ρ : ℤ_[2] →+* R) :
    (a.Δ ρ a.g - bracketXY R).OrderGE 3 := by
  simpa using a.delta_g.map ρ

/-! ## Depth one -/

def depth : Probe where
  sees _ := True
  factor := fun _ => ⟨trivial,trivial⟩
  rank := List.count true
  rank_add _ _ := List.count_append

theorem Z_depth (s) : High depth 1 (a.Z s - 1) := by
  intro w _ hw
  change w.count true < 1 at hw
  rw [Series.sub_apply]
  by_cases h : w = []
  · rw [h,← aug_apply,aug_Z]; simp
  have e : w = List.replicate w.length false := by
    rw [List.eq_replicate_length]
    rintro (_|_) hi
    · rfl
    · have := List.count_pos_iff.mpr hi; omega
  rw [a.transfer_zero (by rw [e,a.kz.replicate false (by simpa)])]
  simp [h]

/-- A prescribed form for the loop formulas. -/
structure Twist (L : ℂ) (B : NC ℂ) (F : Change ℂ) : Prop where
  augFn : Aug F
  one : aug B = 1
  dep : High depth 1 (B - 1)
  x : F (1 + X false) = exp (L • X false)
  y : B * F (1 + X true) = exp (L • X true) * B

section twist
variable {L : ℂ} {B C : NC ℂ} {F G : Change ℂ}

theorem expY_depth (L : ℂ) :
    High depth 1 (exp (L • X true) - 1 : NC ℂ) := by
  intro w _ hw
  change w.count true < 1 at hw
  by_cases h : w = []
  · rw [h,←aug_apply]; simp
  rw [Series.sub_apply,exp,univariate_smul_X_apply,ite_eq_right]
  · simp [h]
  · rintro ⟨e,_⟩
    apply_fun List.count true at e
    simp at e
    have := List.length_pos_iff.mpr h
    omega

theorem Twist.no_conjugation (h : Twist L B F) :
    High depth 2 (F (X true) - (exp (L • X true)-1)) := by
  have eq := h.y
  rw [map_add,map_one] at eq
  exact conjugate h.one eq (by simp) (((expY_depth L).mul h.dep).sub (h.dep.mul (expY_depth L)))

theorem Twist.diff (h : Twist L B F) (h' : Twist L C G) (f) :
    High depth 2 (F f - G f) := by
  refine difference_const h.augFn h'.augFn ?_ _
  rintro (_|_)
  · have e := h.x.trans h'.x.symm
    simp at e
    simp [e]
  · simpa using h.no_conjugation.sub h'.no_conjugation

theorem scale_exp (k : ℂ) (i) :
    scale k (exp (L • X i)) = exp ((k*L) • X i) := by
  rw [scale,subst_exp,map_smul,subst_X,← mul_smul,mul_comm]

theorem aug_scale (k : ℂ) (f) : aug (scale k f) = aug f :=
  aug_subst _ _ _

theorem Twist.scaled (h : Twist L B F) (k : ℂ) :
    Twist (k*L) (scale k B) ((scale k).comp F) where
  augFn i := by rw [AlgHom.comp_apply,aug_scale,h.augFn i]
  one := by rw [aug_scale,h.one]
  dep := by
    rw [← map_one (scale k),← map_sub]
    intro w hw hl
    rw [scale_apply,h.dep _ hw hl,mul_zero]
  x := by rw [AlgHom.comp_apply,h.x,scale_exp]
  y := by rw [AlgHom.comp_apply,← map_mul,h.y,map_mul,scale_exp]

end twist

theorem twistBase : Twist period A a.ψ where
  augFn := a.augPsi
  one := a.aug_assoc
  dep := by simpa using a.Z_depth 1
  x := a.ψ_X
  y := a.ψ_Y

def Acts (s : Γ) (k : ℂ) : Prop :=
  Twist (k * period) (a.Z s) (a.ψ.comp (a.act a.ι s))

theorem aug_comp (s) : Aug (a.ψ.comp (a.act a.ι s)) := by
  intro i; rw [AlgHom.comp_apply,a.aug_ψ,a.augAct]

theorem loop_pow (k : ℕ) (i) :
    (exp (period • X i) : NC ℂ)^k = exp (((k:ℂ)*period) • X i) := by
  rw [← exp_nsmul,mul_smul,Nat.cast_smul_eq_nsmul]

theorem acts_nat {k : ℕ} (h : a.Inertia a.ι s (fun i => (1 + X i)^k)) :
    a.Acts s k where
  augFn := a.aug_comp s
  one := a.aug_Z s
  dep := a.Z_depth s
  x := by rw [AlgHom.comp_apply,h.1,map_pow,a.ψ_X,loop_pow]
  y := by
    have hs : SemiconjBy A (a.ψ (1 + X true)) (exp (period • X true)) := a.ψ_Y
    rw [AlgHom.comp_apply,Z,mul_assoc,←map_mul,h.2,map_mul,map_pow,←mul_assoc,
      hs.pow_right k,loop_pow,mul_assoc]

theorem acts_ker (h : a.χ s = 1) : a.Acts s 1 := by
  rw [← Nat.cast_one (R:=ℂ)]
  exact a.acts_nat (by simpa using a.inertia_one a.ι h)

theorem acts_g : a.Acts a.g 5 := by simpa using a.acts_nat (a.inertia_g a.ι)

theorem loop_inv (i) :
    (exp ((-1*period) • X i) : NC ℂ) * exp (period • X i) = 1 := by
  rw [neg_one_mul,neg_smul,← exp_add ((Commute.refl (period • X i : NC ℂ)).neg_left)]
  simp

theorem acts_c : a.Acts a.c (-1) where
  augFn := a.aug_comp a.c
  one := a.aug_Z a.c
  dep := a.Z_depth a.c
  x := by
    rw [AlgHom.comp_apply]
    symm
    refine left_inv_eq_right_inv (loop_inv false) ?_
    rw [←a.ψ_X,←map_mul,a.act_c,map_one]
  y := by
    rw [AlgHom.comp_apply,Z_c]
    have e : exp ((-1*period) • X true) * A * a.ψ (1 + X true) = A := by
      rw [mul_assoc,a.ψ_Y,← mul_assoc,loop_inv,one_mul]
    conv => lhs; lhs; rw [← e]
    rw [mul_assoc,← map_mul,a.act_c,map_one,mul_one]

variable {a}

set_option maxHeartbeats 1500000 in
theorem Acts.compare {k : ℂ} (h : a.Acts s k) (t : Γ) :
    High depth 2 (a.Z (s*t) - a.Z s - scale k (a.Z t - A)) := by
  have hz : High depth 1 (a.Z (s*t) - a.Z s) := by
    simpa using (a.Z_depth (s*t)).sub (a.Z_depth s)
  have hs := a.twistBase.scaled k
  have hg : High depth 1 (a.Z s - scale k A) := by
    simpa using h.dep.sub hs.dep
  rw [Z_extend] at hz ⊢
  rw [Z_base,map_mul]
  have hd := h.diff hs (a.Δ a.ι t)
  rw [AlgHom.comp_apply,AlgHom.comp_apply] at hd
  convert! (hg.mul (hz.cancel h.one)).add (hd.left (scale k A)) using 1
  rw [sub_mul,mul_sub]; abel

section displacement

/-- Displacement function. -/
def move (a : Actor A Γ) (w : List Bool) (s : Γ) := a.Z s w - A w

variable {w : List Bool} (hw : w.count true = 1)
include hw

theorem Acts.move {k : ℂ} (h : a.Acts s k) (t : Γ) :
    a.move w (s*t) = a.move w s + k ^ w.length * a.move w t := by
  have e := h.compare t w trivial (show w.count true < 2 by omega)
  rw [Series.sub_apply,Series.sub_apply,scale_apply,Series.sub_apply] at e
  unfold Actor.move
  linear_combination e

theorem move_add (hs : a.χ s = 1) (t) :
    a.move w (s*t) = a.move w s + a.move w t := by
  rw [(a.acts_ker hs).move hw,one_pow,one_mul]

theorem move_div (h : a.χ s = a.χ t) :
    a.move w (s/t) = a.move w s - a.move w t := by
  rw [eq_sub_iff_add_eq, ← move_add hw (χ_div h), div_mul_cancel]

theorem move_pow (hs : a.χ s = 1) (k : ℕ) :
    a.move w (s^k) = k * a.move w s := by
  induction k with
  | zero => simp [move]
  | succ k ih =>
    rw [pow_succ',move_add hw hs,ih,Nat.cast_succ]; ring

theorem move_comm (hs : a.χ s = 1) (ht : a.χ t = 1) :
    a.move w (comm s t) = 0 := by
  rw [comm,move_div hw (a.χ_swap ..),move_add hw hs,move_add hw ht]; abel

/-- For odd weight, if the displacement is nontrivial it is already
nontrivial on the IA step of corresponding weight. First use c, then
repeatedly use g and the resonance-free weight shift. -/
theorem exists_move_ia (ho : Odd w.length) (h : ∃ s, a.move w s ≠ 0) :
    ∃ s, a.IA w.length s ∧ a.move w s ≠ 0 := by
  suffices ∀ d ≤ w.length, ∃ s, a.IA d s ∧ a.move w s ≠ 0 from this _ le_rfl
  intro d hd
  induction d with
  | zero =>
    obtain ⟨s,hs⟩ := h
    refine ⟨comm a.c s, ⟨a.χ_comm ..,orderGE_zero _⟩, ?_⟩
    have hc : a.move w a.c = 0 := by simp [move]
    have he : a.move w (s*a.c) = a.move w s := by simp [move]
    rw [comm,move_div hw (a.χ_swap ..),a.acts_c.move hw,hc,ho.neg_one_pow,he,
        zero_add,neg_one_mul,← neg_add',← two_mul]
    simp [hs]
  | succ d ih =>
    obtain ⟨s,hs,hne⟩ := ih (by omega)
    refine ⟨_,hs.raise,?_⟩
    have hk := hs.pow (5^d)
    have ne : (5:ℂ)^w.length - 5^d ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast (pow_lt_pow_right₀ (by decide : 1 < 5) hd).ne'
    rw [move_div hw (by rw [map_mul,map_mul,hs.ker,hk.ker,mul_one,one_mul]),
      a.acts_g.move hw,move_add hw hk.ker,move_pow hw hs.ker,
      Nat.cast_pow,Nat.cast_ofNat,add_comm,add_sub_add_right_eq_sub,← sub_mul]
    exact mul_ne_zero ne hne

end displacement

end Actor
end OAI.NumberTheory.Transcendence.MixedTate.Hoffman

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Lead
section

/-!
# Characteristic-two triangular test

This is a key combinatorial step of the independence proof. Working at
2 in the *Magnus* series, we track a leading word in the displacement
of a path. Commutation with Y modulo YY is part of the leading-symbol
test. This both kills the correction in the group commutator (so the
symbols simply undergo ordinary Lie bracket modulo YY) and forces
triangularity calculations onto the block alphabet.

Sources and approach are discussed in the Hoffman overview.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open OAI.NumberTheory.Transcendence.Curves Series
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman
namespace Actor

variable {A : Words ℂ Bool} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
variable (a : Actor A Γ)
variable {m n d e : ℕ} {s t : Γ}

abbrev F := ZMod 2
abbrev SF := NC F

def red : ℤ_[2] →+* F := PadicInt.toZMod

abbrev shadow (s : Γ) : SF := a.Δ red s

def visible : Probe where
  sees := Gap true
  factor h := ⟨h.left,h.right⟩
  rank := List.length
  rank_add _ _ := List.length_append

theorem sees_visible : SeesLength visible := rfl

theorem self_add_f (f : SF) : f+f = 0 := by
  apply Series.ext; intro l h
  simp [CharTwo.add_self_eq_zero]

theorem neg_f (f : SF) : -f = f :=
  neg_eq_of_add_eq_zero_left (self_add_f f)

theorem sub_f (f g : SF) : f-g = f+g := by rw [sub_eq_add_neg,neg_f]

def adY (f : SF) := (X true : SF) * f - f * (X true : SF)

structure Tri (f : SF) (u : List Bool) : Prop where
  ord : f.OrderGE (weight u)
  central : High visible (weight u + 1 + 1) (adY f)
  pivot : f (symbol u) = 1
  lower {v} (hw : weight v = weight u) (lt : v < u) : f (symbol v) = 0

namespace Tri

variable {f g : SF} {u v w : List Bool}

theorem gap_symbol (u : List Bool) : visible.sees (symbol u) :=
  (Gap.cons_iff.mp (symbol_spaced u)).1

theorem adY_sub : adY (f-g) = adY f - adY g := by
  unfold adY; rw [mul_sub,sub_mul]; abel

theorem congr (hf : Tri f u) (hg : g.OrderGE (weight u))
    (he : High visible (weight u+1) (g-f)) :
    Tri g u := by
  have eq (v) (h : weight v = weight u) : g (symbol v) = f (symbol v) := by
    have l : visible.rank (symbol v) < weight u + 1 := by
      show (symbol v).length < weight u + 1
      simp [h]
    simpa [sub_eq_zero] using he _ (gap_symbol v) l
  refine ⟨hg,?_,(eq _ rfl).trans hf.pivot, fun hw lt => (eq _ hw).trans (hf.lower hw lt)⟩
  have hy := sees_visible.high (orderGE_X (R:=F) (b:=.top) true)
  have h : High visible (weight u+1+1) (adY (g-f)) :=
    ((hy.mul he).mono (by omega)).sub (he.mul hy)
  rw [adY_sub] at h
  simpa using h.add hf.central

theorem congr_order (hf : Tri f u) (he : (g-f).OrderGE (weight u+1)) : Tri g u :=
  hf.congr (extend_order (he.mono (by omega)) hf.ord) (sees_visible.high he)

/-- Leading multiplication uses a strict weight split. -/
theorem split_coeff (hf : f.OrderGE m) (hg : g.OrderGE n)
    {p q : List Bool} (hm : p.length = m) (hn : q.length = n) :
    (f*g) (p ++ q) = f p * g q := by
  rw [Series.mul_apply _ _ Bound.top_allows,sum_splits]
  rw [Finset.sum_eq_single_of_mem p.length (by simp)]
  · simp
  · intro i _ hne
    rcases lt_or_gt_of_ne hne with h|h
    · rw [hf _ (by rw [List.length_take]; omega),zero_mul]
    · -- also need i in range if n=0
      rename_i hi
      simp at hi
      rw [hg _ (by rw [List.length_drop,List.length_append]; omega),mul_zero]

/-- A initial segment ending in X gives a zero in the leader. -/
theorem must_end (hf : Tri f u) {p : List Bool} (hl : p.length = weight u)
    (hp : Spaced p) (hn : f p ≠ 0) :
    p.getLast? ≠ some false := by
  intro he
  obtain ⟨q,rfl⟩ := List.getLast?_eq_some_iff.mp he
  have h := hf.central (true :: (q ++ [false])) hp
    (show (true :: _).length < _ by rw [List.length_cons,hl]; omega)
  apply hn
  rw [adY, Series.sub_apply, X_mul_apply_cons _ _ _ Bound.top_allows,
    ← List.cons_append, split_coeff hf.ord (orderGE_X _)
      (by simpa using hl) (by simp)] at h
  simpa using h

theorem symbol_cons (b : Bool) (w : List Bool) :
    symbol (b :: w) = symbol w ++ symbol [b] := symbol_append [b] w

private theorem block_split {x y : List Bool} (b : Bool)
    (h : symbol [b] = x ++ y) (hx : x.getLast? = some true) : y = [] := by
  obtain ⟨p,rfl⟩ := List.getLast?_eq_some_iff.mp hx
  rw [List.append_assoc,List.singleton_append] at h
  cases b
  · change [false,false,true] = _ at h
    rcases p with _|⟨_,_|⟨_,_|⟨_,p⟩⟩⟩ <;> simp at h
    exact h.2.2
  · change [false,true] = _ at h
    rcases p with _|⟨_,_|⟨_,p⟩⟩ <;> simp at h
    exact h.2

theorem split_symbol {x y : List Bool}
    (h : x ++ y = symbol w) (hx : x.getLast? ≠ some false) :
    ∃ r s, w = r ++ s ∧ x = symbol s ∧ y = symbol r := by
  induction w generalizing y with
  | nil =>
    simp at h
    exact ⟨[],[],rfl,h⟩
  | cons b w ih =>
    rw [symbol_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨p,e,rfl⟩|⟨p,rfl,e⟩
    · obtain ⟨r,s,rfl,rfl,rfl⟩ := ih e.symm
      exact ⟨b :: r,s,rfl,rfl,(symbol_cons ..).symm⟩
    cases he : p.getLast? with
    | none =>
      simp at he; subst p
      exact ⟨[b],w,rfl,by simp,e.symm⟩
    | some c =>
      cases c
      · exact (hx (by simp [he])).elim
      · obtain rfl := block_split b e he
        exact ⟨[],_,rfl,by rw [symbol_cons]; simpa using h, rfl⟩

theorem lower_mul (hf : Tri f u) (hg : Tri g v)
    (hw : weight w = weight (v ++ u)) (lt : w < v ++ u) :
    (f*g) (symbol w) = 0 := by
  rw [weight_append] at hw
  rw [Series.mul_apply _ _ Bound.top_allows]
  refine Finset.sum_eq_zero fun ⟨p,q⟩ hpq => ?_
  have e : p ++ q = symbol w := mem_splits.mp hpq
  have hl := congrArg List.length e
  rw [List.length_append,symbol_length] at hl
  by_cases h : f p = 0
  · rw [h,zero_mul]
  rcases lt_trichotomy p.length (weight u) with hm|hm|hm
  · exact (h (hf.ord _ hm)).elim
  · have hp : Spaced p := by
      have hg := symbol_spaced w
      rw [← e,Spaced,← List.cons_append] at hg
      exact hg.left
    obtain ⟨r,s,rfl,rfl,rfl⟩ := split_symbol e (hf.must_end hm hp h)
    simp only [symbol_length] at hm hl
    have hr : weight r = weight v := by omega
    rcases lt_trichotomy r v with lt'|rfl|gt
    · rw [hg.lower hr lt',mul_zero]
    · exact (h (hf.lower hm ((lt_after_prefix _).mp lt))).elim
    · exact ((lt.trans (lt_append_left_of_not_prefix gt
        (not_prefix_of_wt hr.symm gt.ne) u)).not_ge (le_append r s)).elim
  · rw [hg.ord q (by omega),mul_zero]

/-- Triangularity is stable under the ordinary associative product, in
the reverse order corresponding to our Hoffman-word encoding. -/
theorem mul (hf : Tri f u) (hg : Tri g v) : Tri (f*g) (v ++ u) where
  ord := by rw [weight_append,Nat.add_comm]; exact hf.ord.mul hg.ord
  central := by
    rw [show adY (f*g) = adY f * g + f * adY g by
      simp only [adY,mul_sub,sub_mul,mul_assoc]; abel, weight_append]
    exact ((hf.central.mul (sees_visible.high hg.ord)).mono (by omega)).add
      (((sees_visible.high hf.ord).mul hg.central).mono (by omega))
  pivot := by
    rw [symbol_append,split_coeff hf.ord hg.ord (symbol_length _) (symbol_length _),
      hf.pivot,hg.pivot,mul_one]
  lower := hf.lower_mul hg

theorem sub_left (hf : Tri f u) (hg : Tri g v) (lt : v < u) (hw : weight v = weight u) :
    Tri (f-g) v where
  ord := (hw.symm ▸ hf.ord : f.OrderGE (weight v)).sub hg.ord
  central := by
    rw [adY_sub]
    apply High.sub _ hg.central
    rw [hw]; exact hf.central
  pivot := by rw [sub_f,Series.add_apply,hf.lower hw lt,hg.pivot,zero_add]
  lower hw' lt' := by rw [Series.sub_apply,hf.lower (hw'.trans hw) (lt'.trans lt),
    hg.lower hw' lt',sub_zero]

theorem bracket (hf : Tri f u) (hg : Tri g v) (lt : u ++ v < v ++ u) :
    Tri (f*g - g*f) (u ++ v) :=
  (hf.mul hg).sub_left (hg.mul hf) lt (by simp [add_comm])

theorem invisible_yy (n : ℕ) : High visible n ((X true : SF) * (X true : SF)) := by
  intro w h _
  have ne : [true,true] ≠ w := by
    rintro rfl
    exact (Gap.cons_iff.mp h).2 rfl rfl
  simp [X,ne]

theorem invisible_double (f : SF) (n : ℕ) : High visible n (adY (adY f)) := by
  rw [show adY (adY f) = (X true : SF) * (X true : SF) * f + f * ((X true : SF) * (X true : SF)) by
    unfold adY
    simp only [sub_f,mul_add,add_mul,mul_assoc]
    rw [add_assoc, ← add_assoc ((X true : SF) * (f * (X true : SF))),self_add_f,zero_add]]
  exact ((invisible_yy n).right f).add ((invisible_yy n).left f)

theorem eq_singleton {b : Bool} (h : weight v = weight [b]) : v = [b] := by
  rcases v with _|⟨c,_|⟨b',v⟩⟩
  · cases b <;> simp at h
  · cases c <;> cases b <;> simp_all
  · have := digit_ge c
    have := digit_ge b'
    cases b <;> simp at h <;> omega

theorem basis (b : Bool) :
    Tri (adY (W (List.replicate (digit b - 1) false))) [b] where
  ord := by
    have h := orderGE_W (R:=F) (b:=.top) (List.replicate (digit b - 1) false)
    have y := orderGE_X (R:=F) (b:=.top) true
    rw [List.length_replicate] at h
    have := digit_ge b
    rw [weight_cons,weight_nil]
    exact ((y.mul h).mono (by omega)).sub ((h.mul y).mono (by omega))
  central := invisible_double _ _
  pivot := by
    rw [show symbol [b] = List.replicate (digit b - 1) false ++ [true] by cases b <;> rfl,
      adY, sub_f]
    cases b <;> simp [X,List.replicate_succ]
  lower hw lt := (lt.ne (eq_singleton hw)).elim

end Tri

theorem bracket_xy : bracketXY F = adY (X false : SF) := by
  rw [bracketXY,adY,sub_f,sub_f,add_comm]
  simp [X]

theorem tri_g : Tri (a.shadow a.g) [true] := by
  have h : Tri (adY (X false : SF)) [true] := Tri.basis true
  rw [← bracket_xy] at h
  exact h.congr_order (a.Δ_g red)

section three

private def err_c (i : Bool) : SF := a.act red a.c (X i) - X i

private theorem err_c_eq (i : Bool) :
    a.err_c i = X i * a.act red a.c (X i) := by
  have h := a.act_c red i
  rw [map_add,map_one,add_mul,one_mul,mul_add,mul_one,add_assoc, add_eq_left,← add_assoc] at h
  rw [err_c,sub_f,eq_neg_of_add_eq_zero_left h,neg_f]

private theorem err_order (i) : (a.err_c i).OrderGE 2 := by
  rw [err_c_eq]
  exact (orderGE_X _).mul (orderGE_one.mpr (a.augAct ..))

private theorem err_top (i) : (a.err_c i - X i * X i).OrderGE 3 := by
  rw [err_c_eq,← mul_sub]
  exact (orderGE_X _).mul (a.err_order i)

private theorem act_c_diff {f : SF} (h : f.OrderGE d) :
    (a.act red a.c f - f).OrderGE (1+d) := by
  rw [← high_iff]
  exact difference_length sees_all (a.augAct _ _) aug_id
    (fun i => high_iff.mpr (a.err_order i)) h

private theorem err_y : High visible 3 (a.err_c true) := by
  simpa using (sees_visible.high (a.err_top true)).add (Tri.invisible_yy 3)

private theorem act_c_bracket :
    Tri (a.act red a.c (bracketXY F) - bracketXY F) [false] := by
  have b : Tri (adY ((X false : SF)*(X false : SF))) [false] := by
    rw [X,W_mul_W]
    exact Tri.basis false
  refine b.congr (a.act_c_diff (bracket_order _)) ?_
  let x := a.act red a.c (X false : SF)
  rw [bracket_xy,show _ - _ = (a.err_c true * x - x * a.err_c true)
    + adY (a.err_c false - (X false : SF)*(X false : SF)) from ?_]
  · have hx : High visible 1 x :=
      sees_visible.high (orderGE_one.mpr (a.augAct ..))
    have he := sees_visible.high (a.err_top false)
    have hy := sees_visible.high (orderGE_X (R:=F) (b:=.top) true)
    exact ((a.err_y.mul hx).sub (hx.mul a.err_y)).add ((hy.mul he).sub (he.mul hy))
  · simp only [adY,x,err_c,map_sub,map_mul,mul_sub,sub_mul]; abel

theorem tri_three : Tri (a.shadow (comm a.c a.g)) [false] := by
  have h : Tri (a.shadow (a.c * a.g) - a.shadow (a.g * a.c)) [false] := by
    have e₁ := a.extend_right red a.c a.g
    have e₂ := a.extend_right red a.g a.c
    simp [sub_eq_zero] at e₁ e₂
    apply a.act_c_bracket.congr_order
    unfold shadow
    rw [e₁,e₂,sub_sub_sub_comm,← map_sub]
    exact a.act_c_diff (a.Δ_g red)
  apply h.congr_order
  simpa [comm] using (reflect_top (a.χ_swap ..) (reflect (a.χ_swap ..) h.ord)).neg

end three

section bracket

private theorem fifth (i : Bool) : ((1 + X i : SF)^5 - (1 + X i)).OrderGE 4 := by
  have frob (f : SF) : (1 + f)^2 = 1 + f^2 := by
    rw [sq,sq,add_mul,one_mul,mul_add,mul_one,add_assoc,
      ← add_assoc f,self_add_f,zero_add]
  rw [pow_succ,show 4=2*2 by rfl,pow_mul,frob,frob,add_mul,one_mul,add_sub_cancel_left,
    ← pow_mul]
  exact ((orderGE_X _).pow 4).mul_right _

variable {a} {u v : List Bool}

private theorem two_estimates (hs : Tri (a.shadow s) u)
    (hχ : a.χ s = 1 ∨ (s = a.g ∧ u = [true])) :
    a.Near red s allWords (weight u) ∧
      a.Near red s visible (weight u + 1) := by
  rcases hχ with h | ⟨rfl,rfl⟩
  · exact ⟨near h hs.ord, (a.inertia_one red h).approx (q:=X) (by simp) hs.central⟩
  · exact ⟨(a.inertia_g red).approx (q:=X)
      (fun i => high_iff.mpr ((fifth i).mono (by simp))) (commY_high hs.ord),
      (a.inertia_g red).approx (q:=X)
        (fun i => sees_visible.high (fifth i)) hs.central⟩

/-- The triangular test passes through commutators. -/
theorem triangular_comm
    (hs : Tri (a.shadow s) u) (ht : Tri (a.shadow t) v)
    (hχ : a.χ s = 1) (hτ : a.χ t = 1 ∨ (t = a.g ∧ v = [true]))
    (lt : u ++ v < v ++ u) :
    Tri (a.shadow (comm s t)) (u ++ v) := by
  obtain ⟨ns,ms⟩ := two_estimates hs (.inl hχ)
  obtain ⟨nt,mt⟩ := two_estimates ht hτ
  have hc := comm_order hs.ord ht.ord ns nt
  apply (hs.bracket ht lt).congr
  · rw [weight_append]; exact hc
  · rw [weight_append]; exact comm_approx sees_visible hs.ord ht.ord hc ms mt

theorem IA.square (hs : a.IA d s) :
    (a.shadow (s^2)).OrderGE (d+d) := by
  have h := translate hs.ker (hs.map red) (hs.map red)
  rw [sub_sub,self_add_f,sub_zero] at h
  rw [sq]
  exact h

theorem Tri.correct (hs : Tri (a.shadow s) u) (ht : a.IA d t) (h : weight u < d+d) :
    Tri (a.shadow (t^2 * s)) u :=
  hs.congr_order ((translate_order (ht.pow 2).ker ht.square s).mono (by omega))

end bracket

/-! ## Integral lifting

For the degree n IA layers, tests of triangularity imply full
surjectivity on designated coordinates. Smaller-degree lifting and
_detection_ (the condition that these coordinates on IA are complete
in each degree) in turn permit construction of the new tests. This is
the group-theoretic side of our induction.
-/

private theorem closed_full {I : Type*} [Finite I] [LinearOrder I]
    {S : Set (I → ℤ_[2])} (hc : IsClosed S)
    (hz : 0 ∈ S) (ha : ∀ x y, x ∈ S → y ∈ S → x+y ∈ S)
    (ht : ∀ i, ∃ v ∈ S, red (v i) = 1 ∧ ∀ j < i, red (v j) = 0)
    (x : I → ℤ_[2]) : x ∈ S := by
  have sm (v) (hv : v ∈ S) (r : ℤ_[2]) : r • v ∈ S := by
    induction r using PadicInt.denseRange_natCast.induction_on with
    | hp => exact hc.preimage (continuous_id.smul continuous_const)
    | ih n =>
      induction n with
      | zero => simpa
      | succ n ih => rw [Nat.cast_succ,add_smul,one_smul]; exact ha _ _ ih hv
  choose v hv diag lower using ht
  let := Fintype.ofFinite I
  let M : Matrix I I ℤ_[2] := Matrix.of (fun i j => v j i)
  have eq : red M.det = 1 := by
    rw [RingHom.map_det, Matrix.det_of_isLowerTriangular]
    · exact Finset.prod_eq_one fun i _ => diag i
    · intro i j h; exact lower j i h
  have sur : Function.Surjective M.mulVec := by
    rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      ← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod]
    exact ne_zero_of_eq_one eq
  obtain ⟨y,rfl⟩ := sur x
  rw [show M.mulVec y = ∑ i, y i • v i by
    ext; simp [Matrix.mulVec,M,dotProduct,mul_comm]]
  exact Finset.sum_induction _ _ ha hz (fun i _ => sm _ (hv i) _)

def ordinary (l : Ly) : List Bool := symbol l.1

theorem ordinary_length (l : Ly) : (ordinary l).length = degLy l := symbol_length l.1

theorem z_length (hn : 1 ≤ n) : (code [n]).length = n := code_length (by simpa)

def Flat (n : ℕ) (s : Γ) : Prop := a.delta s (code [n]) = 0

/-- Tests in degree n (for n ≥ 3). -/
def Tests (n : ℕ) : Prop := ∀ l : Ly, degLy l = n →
  ∃ s, a.IA n s ∧ Tri (a.shadow s) l.1 ∧ (Several l → a.Flat n s)

/-- Detection through the Lyndon coordinates in degree n. -/
def Detection (n : ℕ) : Prop := ∀ s, a.IA n s →
  (∀ l, degLy l = n → a.delta s (ordinary l) = 0) →
  a.IA (n+1) s

variable {a}

private theorem lift_cond (ht : a.Tests n) (hn : 3 ≤ n) (flat : Prop) (x : Ly → ℤ_[2]) :
    ∃ s, a.IA n s ∧ (flat → a.Flat n s) ∧
      ∀ l, degLy l = n → (flat → Several l) → a.delta s (ordinary l) = x l := by
  let I := {l // degLy l = n ∧ (flat → Several l)}
  let f (s : Γ) (i : I) := a.delta s (ordinary i.1)
  let S := {s | a.IA n s} ∩ {s | flat → a.Flat n s}
  suffices (fun i => x i.1) ∈ f '' S by
    obtain ⟨s,⟨hi,hf⟩,e⟩ := this
    exact ⟨s,hi,hf,fun l hl hm => congrFun e ⟨l,hl,hm⟩⟩
  have : Finite I := Finite.of_injective (fun i => (⟨i.1.1,i.2.1⟩ : HWords n)) (by
    intro i j h
    exact Subtype.ext (Subtype.ext (congrArg (fun w : HWords n => w.1) h)))
  apply closed_full
  · have hf : Continuous f := continuous_pi fun _ => a.continuous_delta _
    refine (((a.compact_ia n).inter_right ?_).image hf).isClosed
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun _ => isClosed_eq (a.continuous_delta _) continuous_const)
  · exact ⟨1,by simp [S,Flat,delta],by ext; simp [f,delta]⟩
  · rintro _ _ ⟨s,⟨hi,hf⟩,rfl⟩ ⟨t,⟨hj,hg⟩,rfl⟩
    change a.IA n t at hj
    refine ⟨t*s, ⟨hj.mul hi,?_⟩, ?_⟩
    · intro h
      rw [Flat,hj.mul_apply _ (z_length (by omega)).le,hf h,hg h,add_zero]
    · funext i
      exact hj.mul_apply s ((ordinary_length _).trans i.2.1).le
  · intro i
    obtain ⟨s,hi,hp,hf⟩ := ht i.1 i.2.1
    refine ⟨f s, ⟨s,⟨hi, fun h => hf (i.2.2 h)⟩,rfl⟩, ?_, fun j h => ?_⟩
    · dsimp [f]; rw [← Δ_apply]
      exact hp.pivot
    · dsimp [f]; rw [← Δ_apply]
      exact hp.lower (j.2.1.trans i.2.1.symm) h

theorem Tests.lift (ht : a.Tests n) (hn : 3 ≤ n) (x : Ly → ℤ_[2]) :
    ∃ s, a.IA n s ∧ ∀ l, degLy l = n → a.delta s (ordinary l) = x l := by
  simpa using lift_cond ht hn False x

theorem Tests.liftSeveral (ht : a.Tests n) (hn : 3 ≤ n) (x : Ly → ℤ_[2]) :
    ∃ s, a.IA n s ∧ a.Flat n s ∧
      ∀ l, degLy l = n → Several l → a.delta s (ordinary l) = x l := by
  simpa using lift_cond ht hn True x

/-- One correction step. -/
private theorem correct_step {u : List Bool}
    (ht : a.Tests d) (hd : a.Detection d)
    (h : 3 ≤ d) (hw : d < weight u) (hw' : weight u < d+d)
    (hex : ∃ s, a.IA d s ∧ Tri (a.shadow s) u) :
    ∃ s, a.IA (d+1) s ∧ Tri (a.shadow s) u := by
  obtain ⟨s,hs,hp⟩ := hex
  have ex (l : Ly) : ∃ x, degLy l = d → -a.delta s (ordinary l) = 2*x := by
    by_cases hl : degLy l = d
    · have dv : 2 ∣ -a.delta s (ordinary l) := by
        have e : red (-a.delta s (ordinary l)) = 0 := by
          rw [map_neg,←Δ_apply]
          have hz : a.shadow s (ordinary l) = 0 := hp.ord _ (by rwa [ordinary_length,hl])
          rw [show a.Δ red s = a.shadow s from rfl,hz,neg_zero]
        change _ ∈ RingHom.ker PadicInt.toZMod at e
        rwa [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
          Ideal.mem_span_singleton,Nat.cast_ofNat] at e
      obtain ⟨x,e⟩ := dv
      exact ⟨x,fun _ => e⟩
    exact ⟨0,fun h => (hl h).elim⟩
  choose x hx using ex
  obtain ⟨t,it,eq⟩ := ht.lift h x
  refine ⟨_, hd _ ((it.pow 2).mul hs) ?_, hp.correct it hw'⟩
  intro l hl
  have hll := ((ordinary_length l).trans hl).le
  rw [(it.pow 2).mul_apply _ hll,it.pow_apply _ hll,eq l hl,Nat.cast_ofNat,
    ← hx _ hl,add_neg_cancel]

theorem ge_three {w : List Bool} (h : Lyndon w) (hne : w ≠ [true]) :
    3 ≤ weight w := by
  obtain ⟨_,rfl⟩ := h.starts_three hne
  simp

/-- Produce all tests of a given weight, assuming tests and detection
for previous weights. -/
theorem tests_step (hn : 3 ≤ n) (ih : ∀ d, 3 ≤ d → d < n → a.Tests d ∧ a.Detection d) :
    a.Tests n := by
  rintro ⟨w,hw⟩ h
  change weight w = n at h
  subst n
  rcases hw.cases with rfl | ⟨k,rfl⟩ | hm
  · simp at hn
  · suffices ∃ s, a.IA (weight (singleThree k)) s ∧ Tri (a.shadow s) (singleThree k) by
      obtain ⟨s,hi,hp⟩ := this
      exact ⟨s,hi,hp,fun h => (not_several_oneThree k h).elim⟩
    cases k with
    | zero => exact ⟨_, a.ker_ia (a.χ_comm ..), a.tri_three⟩
    | succ k =>
      let d := weight (singleThree k)
      have hd : 3 ≤ d := by simp [d]
      have he : weight (singleThree (k+1)) = d+1+1 := by simp [d]; omega
      obtain ⟨ht,hdet⟩ := ih d hd (by omega)
      obtain ⟨ht',hdet'⟩ := ih (d+1) (by omega) (by omega)
      rw [he]
      refine correct_step ht' hdet' (by omega) (by omega) (by omega)
        (correct_step ht hdet hd (by omega) (by omega) ?_)
      obtain ⟨s,hi,hp,-⟩ := ht (oneThree k) rfl
      rw [singleThree_succ]
      exact ⟨comm s a.g, hi.comm_normal _, triangular_comm hp a.tri_g hi.ker
        (.inr ⟨rfl,rfl⟩) (List.cons_lt_cons_iff.mpr (.inl (by decide)))⟩
  · obtain ⟨u,v,rfl,hu,hv,hun,hvn,lt⟩ := hw.split hm
    rw [weight_append] at hn ih ⊢
    have h1 := ge_three hu hun
    have h2 := ge_three hv hvn
    obtain ⟨s,hs,hp,-⟩ := (ih _ h1 (by omega)).1 ⟨u,hu⟩ rfl
    obtain ⟨t,ht,hq,-⟩ := (ih _ h2 (by omega)).1 ⟨v,hv⟩ rfl
    have hc := hs.comm_add ht
    refine ⟨_,hc,triangular_comm hp hq hs.ker (.inl ht.ker) lt,fun _ => ?_⟩
    exact a.delta_zero hc.ord (z_length (by omega)).le
      (sub_eq_zero.mp (move_comm (by simp [code_count_true]) hs.ker ht.ker))

end Actor
end OAI.NumberTheory.Transcendence.MixedTate.Hoffman

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Independence
section

/-!
# The independence induction

Here the triangular test, the arithmetic transfer, and the
Hoffman spanning argument meet.

At weight n:

* We first produce triangular test elements for Lyndon words,
  using the preceding weights (including detection to control
  the lift through the last two layers).
* Hence we have enough translations to prove independence of
  Lyndon coordinates through weight n.
* Hence by counting and spanning we have polynomial expressions
  in those coordinates. Transferring those rational identities gives
  detection at weight n, completing the induction.

Finally we repeat the independence step replacing Lyndon coordinates
in the single-three sector with ordinary zeta coordinates. We obtain
movement in depth one by using the polynomial expressions (to see
nonconstancy), complex conjugation, and a separation of weights.
Meanwhile the tests in the multiple-three sector can be lifted even
under the extra constraint of no depth-one movement at the weight
in question. This gives the requisite translations again.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open OAI.NumberTheory.Transcendence.Curves
namespace Actor

open MvPolynomial

variable {A : Words ℂ Bool} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
variable (a : Actor A Γ)
variable {I : Type*} {n : ℕ}

private theorem release [DecidableEq I] (p : MvPolynomial I ℚ) (x : I → ℂ) (i : I) (z : ℂ)
    (h : {t | aeval (Function.update x i t) p = z}.Infinite) :
    aeval x p = z := by
  let y := Function.update (fun j => Polynomial.C (x j)) i Polynomial.X
  have ev (t : ℂ) : (aeval y p).eval t = aeval (Function.update x i t) p := by
    let F : Polynomial ℂ →ₐ[ℚ] ℂ := (Polynomial.aeval t).restrictScalars ℚ
    change F (aeval y p) = _
    rw [comp_aeval_apply]
    have : (fun j => F (y j)) = Function.update x i t := by
      funext j
      by_cases hj : j = i
      · subst j; simp [y,F]
      · simp [y,F,hj]
    rw [this]
  have e : aeval y p = Polynomial.C z := by
    apply Polynomial.eq_of_infinite_eval_eq
    simpa only [ev,Polynomial.eval_C]
  have := ev (x i)
  rwa [e,Polynomial.eval_C,Function.update_eq_self,eq_comm] at this

/-- Freedom to vary this coordinate with earlier or simultaneous
coordinates fixed. -/
def Rich (L : Ly → List Bool) (l : Ly) : Prop :=
  ∀ s, {z | ∃ t, a.Z t (L l) = z ∧
    ∀ j, degLy j ≤ degLy l → j ≠ l → a.Z t (L j) = a.Z s (L j)}.Infinite

variable {L : Ly → List Bool}

/-- Density by releasing coordinates of a polynomial in decreasing
order of weight. -/
theorem constant_all (π : I → Ly) (hi : Function.Injective π)
    (hr : ∀ i, a.Rich L (π i))
    (p : MvPolynomial I ℚ) (z : ℂ)
    (h : ∀ s : Γ, aeval (fun i => a.Z s (L (π i))) p = z)
    (x : I → ℂ) :
    aeval x p = z := by
  classical
  let Forced (S : Finset I) : Prop :=
    ∀ (y : I → ℂ) (s : Γ), (∀ i ∈ S, y i = a.Z s (L (π i))) → aeval y p = z
  suffices ∀ S, Forced S → aeval x p = z by
    apply this p.vars
    intro y s hs
    rw [← h s]
    exact eval₂Hom_congr' rfl (fun i hi _ => hs i hi) rfl
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hf
    rcases S.eq_empty_or_nonempty with e|he
    · exact hf x 1 (by simp [e])
    obtain ⟨i,hiS,hm⟩ := S.exists_max_image (degLy ∘ π) he
    apply ih (S.erase i) (Finset.erase_ssubset hiS)
    intro y s hs
    apply release p y i
    refine (hr i s).mono ?_
    rintro u ⟨t,rfl,ht⟩
    refine hf _ t fun j hj => ?_
    by_cases e : j = i
    · subst j; simp
    · rw [Function.update_of_ne e, hs j (Finset.mem_erase.mpr ⟨e,hj⟩),
        ht (π j) (hm j hj) (hi.ne e)]

/-- Density and transfer give numerical independence. -/
theorem independent (π : I → Ly) (hi : Function.Injective π)
    (hr : ∀ i, a.Rich L (π i)) :
    AlgebraicIndependent ℚ (fun i => A (L (π i))) := by
  rw [algebraicIndependent_iff]
  intro p hp
  have h (s : Γ) : aeval (fun i => a.Z s (L (π i))) p = 0 := by
    have e := a.transfer_point s (rename (fun i => some (L (π i))) p)
    rw [aeval_rename,aeval_rename] at e
    exact e hp
  apply MvPolynomial.funext
  intro x
  rw [map_zero, ← aeval_eq_eval]
  let F := Algebra.ofId ℚ ℂ
  apply (show Function.Injective F from F.injective)
  rw [comp_aeval_apply,map_zero]
  exact a.constant_all π hi hr p 0 h _

theorem transfer_value (s : Γ) (v : I → List Bool) (p : MvPolynomial I ℚ)
    (w : List Bool) (h : A w = aeval (fun i => A (v i)) p) :
    a.Z s w = aeval (fun i => a.Z s (v i)) p := by
  have e := a.transfer_point s (X (some w) - rename (fun i => some (v i)) p)
  simp only [map_sub,aeval_X,aeval_rename,sub_eq_zero] at e
  exact e h

/-- A value in the span of positive-weight monomials has an
expression without constant term. -/
theorem exists_poly {E : Type*} [Field E] [Algebra E ℂ] {z : ℂ}
    {g : I → ℂ} {d : I → ℕ} (hn : n ≠ 0)
    (hz : z ∈ Submodule.span E (Set.range (fun b : Exponents d n => Hoffman.monomial g b.1))) :
    ∃ p : MvPolynomial I E, z = aeval g p ∧ constantCoeff p = 0 := by
  classical
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨b,hb⟩,rfl⟩ := hx
    have hne : b ≠ 0 := by rintro rfl; exact hn (by simpa using hb.symm)
    exact ⟨MvPolynomial.monomial b 1, by simp [aeval_monomial,Hoffman.monomial],
      by rw [constantCoeff_monomial,ite_eq_right hne]⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ ih jh =>
    obtain ⟨p,rfl,hp⟩ := ih
    obtain ⟨q,rfl,hq⟩ := jh
    exact ⟨p+q,by simp [hp,hq]⟩
  | smul k x _ ih =>
    obtain ⟨p,rfl,hp⟩ := ih
    exact ⟨C k * p,by simp [hp,Algebra.smul_def]⟩

abbrev Through (n : ℕ) := {l // degLy l ≤ n}

/-- Key consequence of spanning: as soon as the Lyndon coordinates
are free through weight n, all weight n coordinates are polynomial
expressions in them. -/
theorem expression (hn : n ≠ 0)
    (len : ∀ l, (L l).length = degLy l) (hr : ∀ i : Through n, a.Rich L i.1)
    {w : List Bool} (h : w.length = n) :
    ∃ p : MvPolynomial (Through n) ℚ,
      (∀ s, a.Z s w = aeval (fun i => a.Z s (L i.1)) p) ∧ constantCoeff p = 0 := by
  let g (i : Through n) := A (L i.1)
  have hg (i) : g i ∈ hoffSpan ℚ (degLy i.1) := by
    rw [← a.kz.spanning ℚ]
    exact coeff_mem (len _)
  have eq := span_monomials (a.kz.hoffSpans ℚ).toHoffMul n hg
    (a.independent Subtype.val Subtype.val_injective hr) Subtype.val (fun _ => rfl)
    (fun x hx => ⟨⟨x,hx⟩,rfl⟩)
  rw [← a.kz.spanning ℚ] at eq
  obtain ⟨p,hp,hc⟩ := exists_poly hn (eq.le (coeff_mem h))
  exact ⟨p,fun s => a.transfer_value s (fun i : Through n => L i.1) p w hp,hc⟩

theorem detection (hn : n ≠ 0) (hr : ∀ i : Through n, a.Rich ordinary i.1) :
    a.Detection n := by
  intro s hs he
  have zero (i : Through n) : a.delta s (ordinary i.1) = 0 := by
    rcases i.2.lt_or_eq with h|h
    · exact hs.ord _ (by rwa [ordinary_length])
    · exact he _ h
  have same : (fun i : Through n => a.Z s (ordinary i.1)) = fun i => a.Z 1 (ordinary i.1) := by
    funext i
    rw [Z_one,← sub_eq_zero,
      a.displacement hs.ord ((ordinary_length _).trans_le i.2),zero,
      map_zero,mul_zero]
  refine ⟨hs.ker,next hs.ord ?_⟩
  intro w hw
  apply a.delta_zero hs.ord hw.le
  obtain ⟨p,hp,-⟩ := a.expression hn ordinary_length hr hw
  calc
    a.Z s w = a.Z 1 w := by rw [hp s,same,← hp 1]
    _ = A w := by rw [Z_one]

theorem two_unique {l : Ly} (h : degLy l ≤ 2) : l = twoLetter := by
  by_contra hne
  exact Nat.not_lt.mpr h (ge_three l.2 (fun e => hne (Subtype.ext e)))

theorem rich_two (h : L twoLetter = [false,true]) : a.Rich L twoLetter := by
  let f (k : ℕ) := a.Z (a.g^k) (L twoLetter)
  have hi : Function.Injective f := by
    intro k m he
    simp only [f,h,Z_xy,map_pow,a.χ_g,map_ofNat,mul_pow,
      div_left_inj' (by norm_num : (24:ℂ) ≠ 0)] at he
    replace he := mul_right_cancel₀ (pow_ne_zero _ period_ne) he
    rw [pow_right_comm, pow_right_comm (5:ℂ) m] at he
    have he' : ((5:ℕ)^2)^k = ((5:ℕ)^2)^m := by exact_mod_cast he
    exact (pow_right_strictMono₀ (by decide)).injective he'
  intro s
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨k,rfl⟩
  exact ⟨_,rfl,fun j hj ne => (ne (two_unique hj)).elim⟩

theorem rich_shift {l : Ly} (len : ∀ j, (L j).length = degLy j)
    {s : Γ} (hs : a.IA (degLy l) s)
    (hne : a.delta s (L l) ≠ 0)
    (hz : ∀ j, degLy j = degLy l → j ≠ l → a.delta s (L j) = 0) :
    a.Rich L l := by
  intro t
  let f (k : ℕ) := a.Z (s^k * t) (L l)
  have hi : Function.Injective f := by
    intro k m h
    unfold f at h
    rw [(hs.pow k).translate_Z t (len l).le,(hs.pow m).translate_Z t (len l).le, add_right_inj, mul_right_inj' (pow_ne_zero _ period_ne),
        hs.pow_apply k (len l).le,hs.pow_apply m (len l).le] at h
    exact_mod_cast mul_right_cancel₀ hne (a.injective h)
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨k,rfl⟩
  refine ⟨_,rfl,fun j hj hjl => ?_⟩
  rcases hj.lt_or_eq with lt|eq
  · exact (hs.pow k).fixed t ((len j).trans_lt lt)
  · have hw := ((len j).trans eq).le
    rw [(hs.pow k).translate_Z t hw,hs.pow_apply k hw,hz j eq hjl]
    simp

theorem ordinary_step (l : Ly) (ht : 3 ≤ degLy l → a.Tests (degLy l)) :
    a.Rich ordinary l := by
  rcases le_or_gt (degLy l) 2 with h|h
  · rw [two_unique h]; exact a.rich_two rfl
  obtain ⟨s,hs,he⟩ := (ht h).lift h (fun j => if j = l then 1 else 0)
  exact a.rich_shift ordinary_length hs (by simp [he l rfl])
    (fun j hj hne => by rw [he j hj,ite_eq_right hne])

/-- Main induction. -/
theorem layer (n : ℕ) (hn : 3 ≤ n) : a.Tests n ∧ a.Detection n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have ht : a.Tests n := tests_step hn (fun d hd hdn => ih d hdn hd)
    refine ⟨ht, a.detection (by omega) (fun i => a.ordinary_step i.1 (fun hi => ?_))⟩
    rcases i.2.lt_or_eq with h|h
    · exact (ih _ h hi).1
    · rwa [h]

theorem ordinary_rich (l : Ly) : a.Rich ordinary l :=
  a.ordinary_step l fun h => (a.layer _ h).1

include a in
/-- Independence for unmodified Lyndon coordinates. -/
theorem ordinary_independent :
    AlgebraicIndependent ℚ (fun l => A (ordinary l)) :=
  a.independent id Function.injective_id a.ordinary_rich

/-! ## The modified family -/

theorem exists_move {w : List Bool} (hw : w.length ≠ 0) (hne : A w ≠ 0) :
    ∃ s, a.move w s ≠ 0 := by
  by_contra! hf
  obtain ⟨p,hp,hc⟩ := a.expression hw ordinary_length (fun i => a.ordinary_rich _) rfl
  have h (s : Γ) : aeval (fun i => a.Z s (ordinary i.1)) p = A w :=
    (hp s).symm.trans (sub_eq_zero.mp (hf s))
  have := a.constant_all Subtype.val Subtype.val_injective (fun i => a.ordinary_rich _)
    p (A w) h 0
  rw [aeval_eq_constantCoeff_of_vars (by intros; rfl),hc,map_zero] at this
  exact hne this.symm

private theorem not_several {l : Ly} (h : ¬Several l) (hl : 3 ≤ degLy l) :
    ∃ k, l = oneThree k := by
  rcases l.2.cases with he|⟨k,he⟩|he
  · simp [degLy,he] at hl
  · exact ⟨k,Subtype.ext he⟩
  · exact (h he).elim

private theorem few_unique {l j : Ly} (he : degLy j = degLy l) (h : 3 ≤ degLy l)
    (hj : ¬Several j) (hl : ¬Several l) :
    j = l := by
  obtain ⟨k,rfl⟩ := not_several hl h
  obtain ⟨m,rfl⟩ := not_several hj (by rwa [he])
  simp at he; rw [he]

theorem nonflat (hn : 2 ≤ n) (ho : Odd n) :
    ∃ s, a.IA n s ∧ a.delta s (code [n]) ≠ 0 := by
  have hl := z_length (n:=n) (by omega)
  have ha := admissible_singleton.mpr hn
  have hne : A (code [n]) ≠ 0 := by simp [a.kz.mzv ha,ha.mzv_pos.ne']
  have e := exists_move_ia (w := code [n]) (by simp [code_count_true]) (by rwa [hl])
    (a.exists_move (by omega) hne)
  rw [hl] at e
  obtain ⟨s,hs,h⟩ := e
  rw [move,a.displacement hs.ord hl.le] at h
  exact ⟨s,hs,fun hz => h (by rw [hz,map_zero,mul_zero])⟩

private theorem rich_several {l : Ly} (hl : 3 ≤ degLy l) (hm : Several l) :
    a.Rich modified l := by
  obtain ⟨s,hs,hf,he⟩ := (a.layer _ hl).1.liftSeveral hl (fun j => if j = l then 1 else 0)
  apply a.rich_shift modified_length hs
  · rw [modified_several hm]
    change a.delta s (ordinary l) ≠ 0
    rw [he l rfl hm, ite_eq_left rfl]
    exact one_ne_zero
  · intro j hj hne
    by_cases h : Several j
    · rw [modified_several h]
      exact (he j hj h).trans (ite_eq_right hne)
    · rw [modified_single h,hj]
      exact hf

private theorem rich_one {l : Ly} (hl : 3 ≤ degLy l) (hm : ¬Several l) :
    a.Rich modified l := by
  have ho : Odd (degLy l) := by
    obtain ⟨k,e⟩ := not_several hm hl
    rw [e,degLy_oneThree]; exact ⟨k+1,by omega⟩
  obtain ⟨s,hs,hmoves⟩ := a.nonflat (by omega) ho
  obtain ⟨t,ht,hf,he⟩ := (a.layer _ hl).1.liftSeveral hl (fun j => -a.delta s (ordinary j))
  apply a.rich_shift modified_length (ht.mul hs)
  · rw [ht.mul_apply s (modified_length _).le,modified_single hm,hf,add_zero]
    exact hmoves
  · intro j hj hne
    have hjm : Several j := by
      by_contra h; exact hne (few_unique hj hl h hm)
    rw [ht.mul_apply s ((modified_length _).trans hj).le,
      modified_several hjm]
    change a.delta s (ordinary j) + a.delta t (ordinary j) = _
    rw [he j hj hjm,add_neg_cancel]

theorem modified_rich (l : Ly) : a.Rich modified l := by
  rcases le_or_gt (degLy l) 2 with h|h
  · rw [two_unique h]; exact a.rich_two modified_two
  by_cases hm : Several l
  · exact a.rich_several h hm
  exact a.rich_one h hm

include a in
/-- Independence for modified Lyndon coordinates. -/
theorem modified_independent :
    AlgebraicIndependent ℚ (fun l => A (modified l)) :=
  a.independent id Function.injective_id a.modified_rich

/-! ## Deductions -/

include a

open IntermediateField in
theorem generators_Q : AlgebraicIndependent ℚ generators := by
  apply (a.modified_independent.comp _ generatorLy_bijective.1).replace_singletons
  intro i
  obtain ⟨c,hc,he⟩ := a.kz.generator_eq i
  apply mem_acl.mp
  apply le_acl
  change A (modified (generatorLy i)) ∈ _
  have eq : A (modified (generatorLy i)) = (c : ℂ)⁻¹ * generators i := by
    rw [he,zsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hc),one_mul]
  rw [eq]
  exact mul_mem (inv_mem (intCast_mem _ _)) (mem_adjoin_simple_self ℚ (generators i))

theorem generators_qbar : AlgebraicIndependent qbar generators :=
  a.generators_Q.algebraicClosure

theorem basis : HoffmanBasis :=
  ⟨(a.kz.hoffSpans ℚ).basis a.generators_Q, (a.kz.hoffSpans qbar).basis a.generators_qbar⟩

theorem free : FreeGenerators :=
  ⟨(a.kz.hoffSpans ℚ).free a.generators_Q, (a.kz.hoffSpans qbar).free a.generators_qbar⟩

end Actor

open IntermediateField

theorem HoffmanBasis.assemblyStep : ActorAssembly → HoffmanBasis := by
  rintro ⟨_,_,_,_,⟨a⟩⟩
  exact a.basis

theorem FreeGenerators.assemblyStep : ActorAssembly → FreeGenerators := by
  rintro ⟨_,_,_,_,⟨a⟩⟩
  exact a.free

theorem PiOddIndependent.assemblyStep : FreeGenerators → PiOddIndependent := by
  intro h
  have hi : Function.Injective (Option.map (Sum.inl : ℕ → ℕ ⊕ Multi)) := by
    rintro (_|_) (_|_) <;> simp
  unfold PiOddIndependent
  apply (h.2.1.comp _ hi).replace_singletons
  intro i
  apply mem_acl.mp
  apply le_acl
  cases i with
  | none => exact pow_mem (mem_adjoin_simple_self (↥qbar) (Real.pi : ℂ)) 2
  | some n => exact mem_adjoin_simple_self (↥qbar) _

theorem mzvSpace_transcendental (h : HoffmanBasis) {n : ℕ} (hn : n ≠ 0)
    {z : ℂ} (hz : z ≠ 0) (hmem : z ∈ mzvSpace qbar n) :
    Transcendental qbar z := by
  intro ha
  have hd : Disjoint (mzvSpace qbar n) (mzvSpace qbar 0) := by
    rw [(h.2.2.2 n).1, (h.2.2.2 0).1]
    exact h.2.1.disjoint_span_image (Set.disjoint_left.mpr (fun _ hw h0 =>
      hn ((Eq.symm hw).trans h0)))
  have hone : (1:ℂ) ∈ mzvSpace qbar 0 := by
    simpa using mzv_mem_space (E:=qbar) [] (admissible_digits [])
  have hc := isAlgebraic_iff_mem.mp ha
  have hz0 : z ∈ mzvSpace qbar 0 := by
    rw [← mul_one z]
    exact (mzvSpace qbar 0).smul_mem (⟨z,hc⟩ : qbar) hone
  exact hz (Submodule.disjoint_def.mp hd z hmem hz0)

theorem MZVTranscendence.assemblyStep : HoffmanBasis → MZVTranscendence := by
  intro h s hs hn
  exact mzvSpace_transcendental h (List.sum_pos s hs.1 hn).ne'
    (by exact_mod_cast hs.mzv_pos.ne') (mzv_mem_space s hs)

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman

end
end
end
