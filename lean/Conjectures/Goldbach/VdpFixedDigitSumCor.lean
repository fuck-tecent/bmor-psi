import Mathlib
import Conjectures.Goldbach.VdpPairingStepContraction
import Conjectures.Goldbach.VdpDigitPairingMaster
import Conjectures.Goldbach.VdpMidpointLinearization
import Conjectures.Goldbach.VdpBAdicInverseDigitStep

section

namespace FixedSum
open Finset
abbrev Word (b n : ℕ) := Fin n → Fin b
variable {b n m : ℕ}

def val (a : Word b n) : ℕ := ∑ i, (a i).val * b ^ i.val
def mass (a : Word b n) : ℕ := ∑ i, (a i).val
def rev (a : Word b n) : Word b n := fun i => a i.rev

theorem val_cons (d : Fin b) (a : Word b n) :
    val (Fin.cons d a : Word b (n + 1)) = d.val + b * val a := by
  rw [val, Fin.sum_univ_succ, Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, val, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.cons_succ, Fin.val_succ, pow_succ]
  ring

theorem mass_cons (d : Fin b) (a : Word b n) :
    mass (Fin.cons d a : Word b (n + 1)) = d.val + mass a := by
  simp only [mass, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem val_append (a : Word b n) (u : Word b m) :
    val (Fin.append a u) = val a + b ^ n * val u := by
  unfold val
  rw [Fin.sum_univ_add, mul_sum]
  simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [pow_add]
  ring

theorem mass_append (a : Word b n) (u : Word b m) :
    mass (Fin.append a u) = mass a + mass u := by
  unfold mass
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem mass_rev (a : Word b n) : mass (rev a) = mass a :=
  Equiv.sum_comp Fin.revPerm (fun i => (a i).val)

theorem mass_le (a : Word b n) : mass a ≤ n * b := by
  calc
    _ ≤ ∑ _i : Fin n, b := sum_le_sum fun i _ => (a i).isLt.le
    _ = _ := by simp

theorem val_lt (a : Word b n) : val a < b ^ n := by
  induction n with
  | zero => simp [val]
  | succ n ih =>
    have h := ih (Fin.tail a)
    have h₀ := (a 0).isLt
    rw [← Fin.cons_self_tail a, val_cons, pow_succ']
    have he := Nat.mul_le_mul_left b (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at he
    omega

theorem get_val (a : Word b n) (i : Fin n) : val a / b ^ i.val % b = (a i).val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have hb : 0 < b := Nat.zero_lt_of_lt (a 0).isLt
    rw [← Fin.cons_self_tail a, val_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero, Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (a 0).isLt]
    · rw [Fin.cons_succ, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (a 0).isLt, zero_add]
      exact ih _ j

theorem val_inj : Function.Injective (val (b := b) (n := n)) := by
  intro a u h
  funext i
  exact Fin.ext ((get_val a i).symm.trans (h ▸ get_val u i))

variable {M : Type} [AddCommMonoid M]

theorem sum_val (b n : ℕ) (f : ℕ → M) :
    ∑ x ∈ range (b^n), f x = ∑ a : Word b n, f (val a) := by
  let g : Word b n → Fin (b^n) := fun a => ⟨val a, val_lt a⟩
  have hg : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun _ _ h => val_inj (congrArg Fin.val h), ?_⟩
    simp [Word]
  rw [sum_range]
  exact (Equiv.sum_comp (Equiv.ofBijective g hg) (fun i => f i.val)).symm

theorem sum_cons (f : Word b (n+1) → M) :
    ∑ d, f d = ∑ z : Fin b, ∑ a : Word b n, f (Fin.cons z a) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin b)) f, Fintype.sum_prod_type]
  rfl

theorem sum_append (f : Word b (n+m) → M) :
    ∑ d, f d = ∑ a : Word b n, ∑ u : Word b m, f (Fin.append a u) := by
  rw [← Equiv.sum_comp (Fin.appendEquiv n m) f, Fintype.sum_prod_type]
  rfl

theorem sum_rev (f : Word b n → M) : ∑ a, f a = ∑ a, f (rev a) :=
  (Equiv.sum_comp (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Fin b))) f).symm

end FixedSum

end

section

namespace FixedSum
open Finset

variable {b n p l : ℕ}
variable {M : Type} [AddCommMonoid M]

def layer (a0 : Fin b) (k m : ℕ) : Finset ℕ :=
  (range (b ^ k)).filter (fun x =>
    x % b = a0.val ∧ (∑ j ∈ range k, x / b ^ j % b) = m)

theorem digit_sum (a : Word b n) :
    (∑ j ∈ range n, val a / b ^ j % b) = mass a := by
  rw [sum_range]
  exact sum_congr rfl fun i _ => get_val a i

theorem sum_layer (a0 : Fin b) (n t : ℕ) (f : ℕ → M) :
    (∑ x ∈ layer a0 (n+1) (a0.val+t), f x) =
    ∑ a : Word b n, if mass a = t then f (val (Fin.cons a0 a : Word b (n+1))) else 0 := by
  rw [layer, sum_filter, sum_val, sum_cons]
  have hz (d : Fin b) (a : Word b n) :
      val (Fin.cons d a : Word b (n+1)) % b = d.val := by
    rw [val_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.isLt]
  simp only [hz, digit_sum, mass_cons, Fin.val_inj]
  rw [sum_eq_single a0]
  · simp
  · intro d _ hd
    simp [hd]
  · simp

theorem layer_card (a0 : Fin b) (n t : ℕ) :
    (layer a0 (n+1) (a0.val+t)).card =
      (univ.filter (fun a : Word b n => mass a = t)).card := by
  simpa only [sum_const, smul_eq_mul, mul_one, sum_boole, Nat.cast_id]
    using sum_layer a0 n t (fun _ => (1 : ℕ))

def joinVal (a0 : Fin b) (u : Word b l) (z : Fin b) (a y : Word b p) : ℕ :=
  val (Fin.cons a0 a : Word b (p+1)) + b^(p+1) * val u +
    b^(p+1+l) * val (rev (Fin.cons z y : Word b (p+1)))

theorem join_val (a0 : Fin b) (u : Word b l) (z : Fin b) (a y : Word b p) :
    val (Fin.cons a0 (Fin.append (Fin.append a u) (rev (Fin.cons z y : Word b (p+1)))) :
      Word b (p+l+(p+1)+1)) = joinVal a0 u z a y := by
  rw [joinVal, val_cons, val_cons, val_append, val_append, pow_add, pow_add, pow_succ]
  ring

theorem words_split (a0 : Fin b) (hn : n = p+l+(p+1)) (F : ℕ → ℕ → M) :
    (∑ w : Word b n, F (val (Fin.cons a0 w : Word b (n+1))) (mass w)) =
    ∑ u : Word b l, ∑ z : Fin b, ∑ a : Word b p, ∑ y : Word b p,
      F (joinVal a0 u z a y) (mass a + mass y + mass u + z.val) := by
  subst n
  rw [sum_append, sum_append, sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm (γ := Fin b)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_rev, sum_cons]
  refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
  rw [join_val, mass_append, mass_append, mass_rev, mass_cons]
  congr 1
  omega

theorem mass_pow_sum (b n : ℕ) (R : ℝ) :
    (∑ a : Word b n, R ^ mass a) = (∑ d : Fin b, R ^ d.val) ^ n := by
  induction n with
  | zero => simp [Word, mass]
  | succ n ih =>
    rw [sum_cons, pow_succ', ← ih, sum_mul]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun a _ => by rw [mass_cons, pow_add]

end FixedSum

end

section

noncomputable section
namespace FixedSum
open Finset Conjectures.Goldbach

variable {b p : ℕ}

theorem gap (hb : 2 ≤ b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℤ, Nat.Coprime c.natAbs b →
      δ ≤ ‖(1:ℂ) - Complex.exp (2*(Real.pi:ℂ)*Complex.I*((c:ℂ)/b))‖^2 := by
  let : NeZero b := ⟨by omega⟩
  let : Fact (1 < b) := ⟨by omega⟩
  let f (z : ZMod b) := ‖(1:ℂ) - ZMod.stdAddChar z‖^2
  obtain ⟨z,hz,hmin⟩ := exists_min_image (univ.erase (0 : ZMod b)) f
    ⟨1,mem_erase.mpr ⟨one_ne_zero,mem_univ _⟩⟩
  have hne : 1 - ZMod.stdAddChar z ≠ 0 := by
    intro h
    apply (mem_erase.mp hz).1
    apply ZMod.injective_stdAddChar
    exact (sub_eq_zero.mp h).symm.trans (AddChar.map_zero_eq_one _).symm
  refine ⟨f z,pow_pos (norm_pos_iff.mpr hne) 2,?_⟩
  intro c hc
  have hu : IsUnit (c : ZMod b) := by
    have hd := (ZMod.isUnit_iff_coprime _ _).mpr hc
    rcases Int.natAbs_eq c with h|h
    · rw [h,Int.cast_natCast]
      exact hd
    · rw [h,Int.cast_neg,Int.cast_natCast]
      exact hd.neg
  have h := hmin c (mem_erase.mpr ⟨hu.ne_zero,mem_univ _⟩)
  simpa only [f,ZMod.stdAddChar_coe,mul_div_assoc] using h

def Damped (P : Fin b → ℝ) (ρ : ℝ) : Prop :=
  ∀ v : ℤ, Nat.Coprime v.natAbs b → ∀ x : Fin b → ℂ,
    (∑ z : Fin b, ‖∑ d : Fin b, (Real.sqrt (P d * P z) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (((v * (d.1 : ℤ) * (z.1 : ℤ) : ℤ) : ℂ) / (b : ℂ))) * x d‖ ^ 2)
      ≤ ρ ^ 2 * ∑ d : Fin b, ‖x d‖ ^ 2

theorem damping (hb : 2 ≤ b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ P : Fin b → ℝ, (∀ d, δ ≤ P d) →
      (∑ d, P d) = 1 → Damped P ρ := by
  obtain ⟨g,hg,hgap⟩ := gap hb
  let u := max (1/2:ℝ) (1-δ*δ*δ*δ*g)
  have hu : 0 < u := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left _ _)
  refine ⟨Real.sqrt u,Real.sqrt_pos_of_pos hu,(Real.sqrt_lt hu.le zero_le_one).mpr ?_,?_⟩
  · rw [one_pow]
    exact max_lt (by norm_num) (sub_lt_self _ (by positivity))
  intro P hP ht v hv x
  have h0 (d : Fin b) : 0 ≤ P d := hδ.le.trans (hP d)
  let oneD : Fin b := ⟨1,by omega⟩
  let zeroD : Fin b := ⟨0,by omega⟩
  have h := (VdpPairingStepContraction b hb P P v h0 h0 ht ht).2 oneD zeroD oneD zeroD x
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  rw [Real.sq_sqrt hu.le]
  refine le_trans ?_ (le_max_right _ _)
  simp only [oneD,zeroD,Nat.cast_one,Nat.cast_zero,sub_zero,mul_one]
  apply sub_le_sub_left
  refine mul_le_mul ?_ (hgap v hv) hg.le (mul_nonneg (mul_nonneg (mul_nonneg (h0 _) (h0 _)) (h0 _)) (h0 _))
  exact mul_le_mul (mul_le_mul (mul_le_mul (hP _) (hP _) hδ.le (h0 _)) (hP _) hδ.le
    (mul_nonneg (h0 _) (h0 _))) (hP _) hδ.le (mul_nonneg (mul_nonneg (h0 _) (h0 _)) (h0 _))

def Saves (P : Fin b → ℝ) (ρ : ℝ) (G : Word b p → Word b p → ℂ) : Prop :=
  ∀ L U : Word b p → ℂ, (∀ a, ‖L a‖ ≤ 1) → (∀ y, ‖U y‖ ≤ 1) →
  ‖∑ a, ∑ y, ((∏ i, P (a i) * P (y i) : ℝ) : ℂ) * (L a * U y) * G a y‖ ≤ ρ ^ p

theorem saves_of_phase (hb : 2 ≤ b) {P : Fin b → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hP : ∀ d, 0 ≤ P d) (ht : ∑ d, P d = 1) (h : Damped P ρ)
    (G : Word b p → Word b p → ℂ) (v : ℤ) (hv : Nat.Coprime v.natAbs b)
    (φ : ∀ i : Fin p, (Fin i.val → Fin b) → Fin b → ℂ)
    (fIn fOut : Word b p → ℂ) (hφ : ∀ i pre z, ‖φ i pre z‖ ≤ 1)
    (hi : ∀ a, ‖fIn a‖ ≤ 1) (ho : ∀ y, ‖fOut y‖ ≤ 1)
    (he : ∀ a y : Word b p, G a y =
      fIn a * fOut y * ∏ i : Fin p, (φ i (fun t => a ⟨t.1, Nat.lt_trans t.2 i.2⟩) (y i) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (((v * ((a i).1 : ℤ) * ((y i).1 : ℤ) : ℤ) : ℂ) / (b : ℂ))))) :
    Saves P ρ G := by
  intro L U hl hu
  have hm := VdpDigitPairingMaster b p hb (fun _ => P) (fun _ => P)
    (fun _ => ρ) v (fun _ => hP) (fun _ => hP) (fun _ => ht) (fun _ => ht) (fun _ => hρ.le)
    (fun _ => h v hv) φ (fun a => L a * fIn a) (fun y => U y * fOut y) hφ
    (fun a => by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hl a)).trans (hi a))
    (fun y => by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hu y)).trans (ho y))
  rw [prod_const, card_univ, Fintype.card_fin] at hm
  refine le_trans (le_of_eq ?_) hm
  apply congrArg norm
  refine sum_congr rfl fun a _ => sum_congr rfl fun y _ => ?_
  rw [he]
  ring

end FixedSum

end
end

section

noncomputable section
namespace FixedSum
open Finset
variable {b p : ℕ} {ρ R : ℝ}

def part (b : ℕ) (R : ℝ) : ℝ := ∑ d : Fin b, R ^ d.val
def prob (R : ℝ) (d : Fin b) : ℝ := R ^ d.val / part b R

theorem part_pos (hb : 2 ≤ b) (hr : 0 < R) : 0 < part b R :=
  sum_pos' (fun i _ => by positivity)
    ⟨⟨0, by omega⟩, mem_univ _, by positivity⟩

theorem prob_total (hb : 2 ≤ b) (hr : 0 < R) : ∑ d : Fin b, prob R d = 1 := by
  unfold prob
  rw [← sum_div]
  exact div_self (part_pos hb hr).ne'

theorem prob_prod (a y : Word b p) (R : ℝ) :
    (∏ i, prob R (a i) * prob R (y i)) = R ^ (mass a + mass y) / part b R ^ (p+p) := by
  simp only [prob, prod_mul_distrib, prod_div_distrib, prod_const, card_univ,
    Fintype.card_fin, prod_pow_eq_pow_sum, div_mul_div_comm, pow_add, mass]

theorem restrict_saves {P : Fin b → ℝ} {G : Word b p → Word b p → ℂ}
    (h : Saves P ρ G) (t m : ℕ) :
    ‖∑ a : Word b p, ∑ y : Word b p, if mass a + mass y + m = t then
      ((∏ i, P (a i) * P (y i) : ℝ) : ℂ) * G a y else 0‖ ≤
      ((p*b+1 : ℕ) : ℝ) * ρ ^ p := by
  let L (j : ℕ) (a : Word b p) : ℂ := if mass a = j then 1 else 0
  let U (j : ℕ) (y : Word b p) : ℂ := if j + mass y + m = t then 1 else 0
  let S (j : ℕ) := ∑ a : Word b p, ∑ y : Word b p,
    ((∏ i, P (a i) * P (y i) : ℝ) : ℂ) * (L j a * U j y) * G a y
  have hs (j : ℕ) : ‖S j‖ ≤ ρ ^ p :=
    h (L j) (U j) (fun a => by unfold L; split <;> simp)
      (fun y => by unfold U; split <;> simp)
  have hsum : ‖∑ j ∈ range (p*b+1), S j‖ ≤ ((p*b+1 : ℕ) : ℝ) * ρ ^ p := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => hs i).trans_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
  refine le_trans (le_of_eq ?_) hsum
  apply congrArg norm
  unfold S
  rw [sum_comm (s := range (p*b+1))]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm (s := range (p*b+1))]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single (mass a)]
  · simp only [L,U,ite_true]
    split <;> simp
  · intro j _ hj
    simp [L, Ne.symm hj]
  · exact fun hn => (hn (mem_range.mpr (Nat.lt_succ_of_le (mass_le a)))).elim

theorem restricted_mass (hb : 2 ≤ b) (hr : 0 < R) {G : Word b p → Word b p → ℂ}
    (h : Saves (prob R) ρ G) (t m : ℕ) :
    R ^ t * ‖∑ a : Word b p, ∑ y : Word b p,
      if mass a + mass y + m = t then G a y else 0‖ ≤
      (R^m * part b R ^ (p+p)) * (((p*b+1 : ℕ) : ℝ) * ρ ^ p) := by
  have hs := part_pos hb hr
  have aux := mul_le_mul_of_nonneg_left (restrict_saves h t m)
    (by positivity : 0 ≤ R^m * part b R ^ (p+p))
  refine le_trans (le_of_eq ?_) aux
  have hcast (v : ℝ) (hv : 0 ≤ v) (z : ℂ) : v * ‖z‖ = ‖(v : ℂ) * z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv]
  rw [hcast _ (by positivity), hcast (R^m * part b R ^ (p+p)) (by positivity)]
  apply congrArg norm
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [prob_prod]
  split
  · next ht =>
      rw [← mul_assoc, ← Complex.ofReal_mul, ← ht, pow_add]
      have hn : part b R ^ (p+p) ≠ 0 := by positivity
      field_simp
  · simp

end FixedSum

end
end

section

noncomputable section
namespace FixedSum
open Finset Conjectures.Goldbach

lemma char_unit {b : ℕ} (x : ℤ) : IsUnit (x : ZMod b) ↔ Nat.Coprime x.natAbs b := by
  cases x with
  | ofNat n => simpa using ZMod.isUnit_iff_coprime n b
  | negSucc n =>
    rw [Int.negSucc_eq, Int.cast_neg, IsUnit.neg_iff, Int.natAbs_neg]
    rw [show ((n:ℤ)+1).natAbs = n+1 by omega]
    simpa using ZMod.isUnit_iff_coprime (n+1) b

lemma char_inv {b : ℕ} (hb : 0 < b) (a : ℤ) (ha : Nat.Coprime a.natAbs b) :
    ∃ v : ℤ, (a : ZMod b) * (v : ZMod b) = 1 ∧ Nat.Coprime v.natAbs b := by
  let : NeZero b := ⟨hb.ne'⟩
  obtain ⟨u,hu⟩ := (char_unit (b:=b) _).mpr ha
  refine ⟨(↑((↑(u⁻¹) : ZMod b).val) : ℤ), ?_, ?_⟩
  · rw [Int.cast_natCast,ZMod.natCast_zmod_val, ← hu, Units.mul_inv]
  rw [← char_unit,Int.cast_natCast,ZMod.natCast_zmod_val]
  exact (u⁻¹).isUnit

lemma char_prefix {b p : ℕ} (a0 : Fin b) (a : Word b p) (i : Fin p) :
    (fun t : Fin (i.val+1) => ((Fin.cons a0 a : Word b (p+1))
      ⟨t.val,by omega⟩).val) =
    (Fin.cons a0.val (fun j : Fin i.val => (a ⟨j.val,Nat.lt_trans j.isLt i.isLt⟩).val) :
       Fin (i.val+1) → ℕ) := by
  funext t
  cases t using Fin.cases with
  | zero => rfl
  | succ j => rfl

lemma top {b p : ℕ} (z : Fin b) (y : Word b p) :
    rev (Fin.cons z y : Word b (p+1)) (Fin.last p) = z := by
  rw [rev,Fin.rev_last,Fin.cons_zero]

lemma high_digit {b p : ℕ} (z : Fin b) (y : Word b p) (i : Fin p) :
    rev (Fin.cons z y : Word b (p+1)) ⟨p+1-2-i.val,by omega⟩ = y i := by
  unfold rev
  rw [show (⟨p+1-2-i.val,by omega⟩ : Fin (p+1)).rev = i.succ by
    ext; simp only [Fin.val_rev,Fin.val_succ]; omega, Fin.cons_succ]

theorem character {b k p : ℕ} (hb : 2 ≤ b) (hk : 4 ≤ k) (hp : k / 2 = p+1)
    (h0 : ℤ) (a0 z : Fin b) (ha : Nat.Coprime ((a0.val:ℤ)+h0).natAbs b)
    (χ : DirichletCharacter ℂ (b^k)) (hχ : DirichletCharacter.IsPrimitive χ) :
    ∃ v : ℤ, Nat.Coprime v.natAbs b ∧
    ∃ (φ : ∀ i : Fin p, (Fin i.val → Fin b) → Fin b → ℂ) (fIn fOut : Word b p → ℂ),
    (∀ i pre z, ‖φ i pre z‖ ≤ 1) ∧ (∀ a, ‖fIn a‖ ≤ 1) ∧ (∀ y, ‖fOut y‖ ≤ 1) ∧
    ∀ a y : Word b p, starRingEnd ℂ (χ (((val (Fin.cons a0 a : Word b (p+1)):ℤ)+h0 +
      ((b^(k-(p+1)):ℕ):ℤ) * (val (rev (Fin.cons z y : Word b (p+1))) : ℤ) : ℤ) : ZMod (b^k))) =
    fIn a * fOut y * ∏ i : Fin p, (φ i (fun t => a ⟨t.1, Nat.lt_trans t.2 i.2⟩) (y i) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (((v * ((a i).1 : ℤ) * ((y i).1 : ℤ) : ℤ) : ℂ) / (b : ℂ)))) := by
  let : NeZero b := ⟨by omega⟩
  obtain ⟨c,hc,hlin⟩ := VdpMidpointLinearization b k (by omega) (by omega) χ
  rw [hp] at hlin
  obtain ⟨v,hv,hv'⟩ := char_inv (by omega) _ ha
  obtain ⟨φ,ψ,hφ,hψ,hstep⟩ := VdpBAdicInverseDigitStep b (p+1) (by omega)
    (by omega) c h0 a0.val a0.isLt ha v hv
  let low (a : Word b p) := (val (Fin.cons a0 a : Word b (p+1)) : ℤ) + h0
  refine ⟨c*v*v, ?_, (fun i l d => φ i (Fin.cons a0.val (fun j => (l j).val)) d.val),
    (fun a => starRingEnd ℂ (χ ((low a : ℤ) : ZMod (b^k)))), (fun _ => ψ z.val),
    fun i l d => (hφ i _ _).le, ?_, fun _ => (hψ _).le, ?_⟩
  · rw [Int.natAbs_mul,Int.natAbs_mul]
    exact ((hc hχ).mul_left hv').mul_left hv'
  · intro a
    rw [RCLike.norm_conj]
    exact χ.norm_le_one _
  intro a y
  have hl : Nat.Coprime (low a).natAbs b := by
    rw [← char_unit]
    have he : (low a : ZMod b) = (((a0.val:ℤ)+h0:ℤ) : ZMod b) := by
      simp [low, val_cons]
    rw [he,char_unit]
    exact ha
  obtain ⟨u,hu,_⟩ := char_inv (by positivity : 0 < b^(p+1)) _ (hl.pow_right _)
  let lo : Word b (p+1) := Fin.cons a0 a
  let hi := rev (Fin.cons z y : Word b (p+1))
  have h₁ : (h0 + ∑ i, ((lo i).val:ℤ) * (↑(b^i.val:ℕ):ℤ)) = low a := by
    unfold low val lo
    push_cast
    exact add_comm _ _
  have h₂ : (∑ i, ((hi i).val:ℤ) * (↑(b^i.val:ℕ):ℤ)) = (val hi:ℤ) := by
    simp [val]
  have hs := hstep (fun i => (lo i).val) (fun i => (hi i).val) rfl
    (fun i => (lo i).isLt) (fun i => (hi i).isLt)
  dsimp only at hs
  rw [h₁,h₂] at hs
  rw [hlin _ _ _ hu,map_mul]
  rw [show starRingEnd ℂ (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      ((↑(c * u * (val hi:ℤ) : ℤ) : ℂ) / (↑(b^(p+1):ℕ) : ℂ)))) =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
      ((↑(c * u * (val hi:ℤ) : ℤ) : ℂ) / (↑(b^(p+1):ℕ) : ℂ))) by
        rw [← Complex.exp_conj]; congr 1; simp [map_ofNat], hs u hu, ← mul_assoc]
  apply congrArg₂ (· * ·)
  · change _ * ψ (rev (Fin.cons z y : Word b (p+1)) (Fin.last p)).val = _
    rw [top]
  apply prod_congr rfl
  intro i _
  unfold lo hi
  rw [char_prefix a0 a i, high_digit z y i]
  rfl

end FixedSum

end
end

section

noncomputable section
namespace FixedSum
open Finset
variable {b k p l n : ℕ} {R ρ : ℝ}

def shiftChar (χ : DirichletCharacter ℂ (b ^ k)) (h0 : ℤ) (x : ℕ) : ℂ :=
  starRingEnd ℂ (χ (((x : ℤ) + h0 : ℤ) : ZMod (b ^ k)))

theorem char_saves (hb : 2 ≤ b) (hk : 4 ≤ k) (hp : k / 2 = p+1)
    (hl : k = p+l+(p+1)+1) (h0 : ℤ) (a0 : Fin b)
    (ha : Nat.Coprime ((a0.val:ℤ)+h0).natAbs b)
    (χ : DirichletCharacter ℂ (b^k)) (hχ : DirichletCharacter.IsPrimitive χ)
    (hρ : 0 < ρ) (hr : 0 < R) (hd : Damped (prob (b := b) R) ρ)
    (u : Word b l) (z : Fin b) :
    Saves (prob R) ρ (fun a y : Word b p => shiftChar χ h0 (joinVal a0 u z a y)) := by
  let h1 : ℤ := h0 + ((b^(p+1) * val u : ℕ) : ℤ)
  have ha1 : Nat.Coprime ((a0.val:ℤ)+h1).natAbs b := by
    rw [← char_unit]
    have e : (((a0.val:ℤ)+h1:ℤ) : ZMod b) = (((a0.val:ℤ)+h0:ℤ) : ZMod b) := by
      simp [h1]
    rw [e, char_unit]
    exact ha
  obtain ⟨v,hv,φ,fIn,fOut,hφ,hi,ho,he⟩ := character hb hk hp h1 a0 z ha1 χ hχ
  have ht := part_pos hb hr
  apply saves_of_phase hb hρ (fun d => by unfold prob; positivity)
    (prob_total hb hr) hd _ v hv φ fIn fOut hφ hi ho
  intro a y
  rw [← he, shiftChar]
  congr 3
  rw [joinVal, show k-(p+1) = p+1+l by omega]
  unfold h1
  push_cast
  ring

theorem collect (hb : 2 ≤ b) (hr : 0 < R) (t : ℕ)
    (G : Word b l → Fin b → Word b p → Word b p → ℂ)
    (hs : ∀ u z, Saves (prob R) ρ (G u z)) :
    R ^ t * ‖∑ u : Word b l, ∑ z : Fin b, ∑ a : Word b p, ∑ y : Word b p, if mass a + mass y + mass u + z.val = t
      then G u z a y else 0‖ ≤
    part b R ^ (p+l+(p+1)) * (((p*b+1 : ℕ) : ℝ) * ρ ^ p) := by
  let S (u : Word b l) (z : Fin b) := ∑ a : Word b p, ∑ y : Word b p,
    if mass a + mass y + (mass u + z.val) = t then G u z a y else 0
  have ht : ∀ (u : Word b l) (z : Fin b), R ^ t * ‖S u z‖ ≤
      (R ^ (mass u + z.val) * part b R ^ (p+p)) * (((p*b+1 : ℕ) : ℝ) * ρ ^ p) :=
    fun u z => restricted_mass hb hr (hs u z) t (mass u + z.val)
  have hn : ‖∑ u, ∑ z, S u z‖ ≤ ∑ u, ∑ z, ‖S u z‖ :=
    (norm_sum_le _ _).trans (sum_le_sum fun u _ => norm_sum_le _ _)
  simp only [add_assoc (mass _ + mass _) (mass _) (Fin.val _)]
  refine (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ R^t)).trans ?_
  simp only [mul_sum]
  refine (sum_le_sum fun u _ => sum_le_sum fun z _ => ht u z).trans_eq ?_
  simp only [← sum_mul, pow_add R (mass _) _, ← mul_sum]
  rw [mass_pow_sum]
  change part b R ^ l * part b R * part b R ^ (p+p) * _ = _
  rw [← pow_succ, ← pow_add, show l+1+(p+p) = p+l+(p+1) by omega]

end FixedSum

end
end

section

namespace FixedSum
open Finset
theorem analytic (b : ℕ) (hb : 2 ≤ b) (ρ δ : ℝ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hD : ∀ P : Fin b → ℝ, (∀ d, δ ≤ P d) → (∑ d, P d) = 1 → Damped P ρ)
    (n t : ℕ) (hn : 4 ≤ n+1) (R : ℝ) (hr : 0 < R)
    (hw : ∀ d : Fin b, δ ≤ R ^ d.val / (∑ j : Fin b, R ^ j.val))
    (h0 : ℤ) (a0 : Fin b) (hc : Nat.Coprime ((a0.val:ℤ)+h0).natAbs b)
    (χ : DirichletCharacter ℂ (b^(n+1))) (hχ : DirichletCharacter.IsPrimitive χ) :
    R^t * ‖∑ x ∈ layer a0 (n+1) (a0.val+t),
      starRingEnd ℂ (χ (((x:ℤ)+h0:ℤ) : ZMod (b^(n+1))))‖ ≤
    (∑ j : Fin b, R ^ j.val)^n * (((n*b+1 : ℕ):ℝ) * ρ^((n+1)/2-1)) := by
  let p := (n+1)/2-1
  let l := n-(p+(p+1))
  have hp : (n+1)/2 = p+1 := by omega
  have hn' : n = p+l+(p+1) := by omega
  have hd : Damped (prob (b := b) R) ρ := hD _ hw (prob_total hb hr)
  let G (u : Word b l) (z : Fin b) (a y : Word b p) :=
    shiftChar χ h0 (joinVal a0 u z a y)
  have hs (u : Word b l) (z : Fin b) : Saves (prob R) ρ (G u z) :=
    char_saves hb hn hp (congrArg Nat.succ hn') h0 a0 hc χ hχ hρ hr hd u z
  let F (x s : ℕ) := if s = t then shiftChar χ h0 x else 0
  change R^t * ‖∑ x ∈ layer a0 (n+1) (a0.val+t), shiftChar χ h0 x‖ ≤ _
  rw [sum_layer a0 n t (shiftChar χ h0)]
  change R^t * ‖∑ w : Word b n, F (val (Fin.cons a0 w : Word b (n+1))) (mass w)‖ ≤ _
  rw [words_split a0 hn' F]
  have aux := collect hb hr t G hs
  rw [← hn'] at aux
  refine aux.trans ?_
  have hz := part_pos hb hr
  have hj : ((p*b+1:ℕ):ℝ) ≤ ((n*b+1:ℕ):ℝ) := by
    exact_mod_cast (show p*b+1 ≤ n*b+1 by gcongr; omega)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hj
      (pow_nonneg hρ.le p)) (pow_nonneg hz.le n)

end FixedSum

end

section

namespace FixedSum.Tilt
open Finset
noncomputable section

/-- Zero-extended coefficients, with integer indices for shifts. -/
def coeff (b n : ℕ) (s : ℤ) : ℝ :=
  ∑ a : Fin n → Fin b, if ((∑ i, (a i).val : ℕ) : ℤ) = s then 1 else 0

theorem coeff_nat (b n t : ℕ) :
    coeff b n t = ((univ.filter (fun a : Fin n → Fin b => (∑ i, (a i).val) = t)).card : ℝ) := by
  simp only [coeff, Nat.cast_inj, sum_boole]

theorem coeff_nonneg (b n : ℕ) (s : ℤ) : 0 ≤ coeff b n s :=
  sum_nonneg fun _ _ => by split <;> norm_num

theorem coeff_step (b n : ℕ) (s : ℤ) :
    coeff b (n+1) s = ∑ k : Fin b, coeff b n (s - k.val) := by
  unfold coeff
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin b)), Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => sum_congr rfl fun a _ => ?_
  simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Nat.cast_add]
  simp only [add_comm, eq_sub_iff_add_eq]

def interval (b : ℕ) (s : ℤ) : ℝ := if 0 ≤ s ∧ s < b then 1 else 0

/-- Nonnegative minors of the Toeplitz matrix of a sequence. -/
def OrderedMinors (f : ℤ → ℝ) : Prop :=
  ∀ x y s t : ℤ, x ≤ y → s ≤ t → f (x-t) * f (y-s) ≤ f (x-s) * f (y-t)

theorem interval_ordered (b : ℕ) : OrderedMinors (interval b) := by
  intro x y s t hxy hst
  unfold interval
  split_ifs <;> norm_num1
  all_goals omega

theorem step_sum (b n : ℕ) (x s : ℤ) (S : Finset ℤ)
    (h : ∀ k : Fin b, s + k.val ∈ S) :
    coeff b (n+1) (x-s) =
      ∑ r ∈ S, coeff b n (x-r) * interval b (r-s) := by
  rw [coeff_step]
  simp only [interval, mul_ite, mul_one, mul_zero, ← sum_filter]
  refine sum_bij (fun k _ => s + k.val) ?_ ?_ ?_ ?_
  · intro k _
    exact mem_filter.mpr ⟨h k, by omega⟩
  · intro k _ j _ he
    apply Fin.ext
    omega
  · intro r hr
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hr
    exact ⟨⟨(r-s).toNat, by omega⟩, mem_univ _, by simp only; omega⟩
  · intro k _
    rw [sub_sub]

theorem pair_sum (S : Finset ℤ) (f g u v : ℤ → ℝ)
    (ha : ∀ i j : ℤ, i ≤ j → f j * g i ≤ f i * g j)
    (hb : ∀ i j : ℤ, i ≤ j → u j * v i ≤ u i * v j) :
    (∑ i ∈ S, f i * v i) * (∑ j ∈ S, g j * u j) ≤
      (∑ i ∈ S, f i * u i) * (∑ j ∈ S, g j * v j) := by
  have hh (i j : ℤ) : 0 ≤ (f i * g j - f j * g i) * (u i * v j - u j * v i) := by
    rcases le_total i j with h | h
    · exact mul_nonneg (sub_nonneg.mpr (ha i j h)) (sub_nonneg.mpr (hb i j h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ha j i h)) (sub_nonpos.mpr (hb j i h))
  have hs : 0 ≤ ∑ i ∈ S, ∑ j ∈ S,
      (f i * g j - f j * g i) * (u i * v j - u j * v i) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => hh i j
  have he (i j : ℤ) :
      (f i * g j - f j * g i) * (u i * v j - u j * v i) =
        (f i * u i) * (g j * v j) + (g i * v i) * (f j * u j) -
          (f i * v i) * (g j * u j) - (g i * u i) * (f j * v j) := by ring
  simp only [he, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul] at hs
  linarith only [hs]

theorem coeff_ordered (b n : ℕ) : OrderedMinors (coeff b n) := by
  induction n with
  | zero =>
    have he : coeff b 0 = interval 1 := by
      funext t
      by_cases h : t = 0
      · subst t
        simp [interval, coeff]
      · simp [interval, coeff, Ne.symm h, show ¬ (0 ≤ t ∧ t < 1) by omega]
    rw [he]
    exact interval_ordered _
  | succ n ih =>
    intro x y s t hxy hst
    let S := Icc s (t + b)
    have hs (k : Fin b) : s + k.val ∈ S := mem_Icc.mpr (by omega)
    have ht (k : Fin b) : t + k.val ∈ S := mem_Icc.mpr (by omega)
    rw [step_sum b n x t S ht, step_sum b n y s S hs,
      step_sum b n x s S hs, step_sum b n y t S ht]
    refine pair_sum S (fun i => coeff b n (x-i)) (fun i => coeff b n (y-i))
      (fun i => interval b (i-s)) (fun i => interval b (i-t))
      (fun i j hij => ih x y i j hxy hij) ?_
    intro i j hij
    rw [mul_comm (interval b (j-s))]
    exact interval_ordered b i j s t hij hst

theorem constant_le (b n d : ℕ) (hd : d < b) :
    1 ≤ coeff b n ((n*d : ℕ) : ℤ) := by
  rw [coeff_nat]
  have h : 1 ≤ (univ.filter (fun a : Fin n → Fin b => (∑ i, (a i).val) = n*d)).card := by
    refine card_pos.mpr ⟨fun _ => ⟨d, hd⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    simp
  exact_mod_cast h

theorem coeff_zero (b n : ℕ) (hb : 2 ≤ b) :
    1 ≤ coeff b n 0 := by simpa using constant_le b n 0 (by omega)

theorem coeff_last (b n : ℕ) (hb : 2 ≤ b) :
    1 ≤ coeff b n ((n*(b-1) : ℕ) : ℤ) := constant_le b n (b-1) (by omega)

theorem coeff_pos (b n t : ℕ) (hb : 2 ≤ b) (ht : t ≤ n*(b-1)) :
    0 < coeff b n t := by
  let D := n*(b-1)
  have h := coeff_ordered b n t D 0 t (by exact_mod_cast ht) (by omega)
  rw [sub_self, sub_zero, sub_zero] at h
  have hpos : 0 < coeff b n t * coeff b n ((D:ℤ)-t) :=
    lt_of_lt_of_le (mul_pos (lt_of_lt_of_le zero_lt_one (coeff_zero b n hb))
      (lt_of_lt_of_le zero_lt_one (coeff_last b n hb))) h
  exact pos_of_mul_pos_left hpos (coeff_nonneg _ _ _)

theorem coeff_upper (b n t : ℕ) : coeff b n t ≤ (b : ℝ)^n := by
  rw [coeff_nat]
  have h : (univ.filter (fun a : Fin n → Fin b => (∑ i, (a i).val) = t)).card ≤ b ^ n := by
    refine (card_filter_le _ _).trans ?_
    simp
  exact_mod_cast h

theorem generating (b n : ℕ) (R : ℝ) :
    (∑ j : Fin b, R ^ j.val)^n = ∑ s ∈ range (n*b+1), coeff b n s * R ^ s := by
  let deg (a : Fin n → Fin b) := ∑ i, (a i).val
  have hdeg : ∀ a ∈ (univ : Finset (Fin n → Fin b)), deg a ∈ range (n*b+1) := by
    intro a _
    apply mem_range.mpr
    have h := Finset.sum_le_sum (s := (univ : Finset (Fin n)))
      (fun i _ => (a i).isLt.le)
    simp at h
    exact Nat.lt_succ_of_le h
  calc
    _ = ∑ a : Fin n → Fin b, R ^ deg a := by
      rw [Finset.sum_pow']
      simp [deg, prod_pow_eq_pow_sum]
    _ = ∑ s ∈ range (n*b+1), ∑ a ∈ univ.filter (fun a => deg a = s), R ^ s :=
      (Finset.sum_fiberwise_of_maps_to' hdeg (fun s => R ^ s)).symm
    _ = _ := by
      simp [deg, coeff_nat]

end
end FixedSum.Tilt

end

section

namespace FixedSum.Tilt
open Finset

theorem cross (b n i j : ℕ) (h : i ≤ j) :
    coeff b n i * coeff b n (↑(j+1 : ℕ)) ≤
      coeff b n (↑(i+1 : ℕ)) * coeff b n j := by
  have e := coeff_ordered b n (↑(i+1 : ℕ)) (↑(j+1 : ℕ)) 0 1 (by omega) (by omega)
  simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, sub_zero] using e

theorem peak (b n t : ℕ) (hb : 2 ≤ b) (ht : 0 < t) (hd : t ≤ n*(b-1)) :
    ∃ R : ℝ, 0 < R ∧ ∀ s : ℕ, coeff b n s * R^s ≤ coeff b n t * R^t := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  let R := coeff b n p / coeff b n (↑(p+1 : ℕ))
  have hc := coeff_pos b n (p+1) hb hd
  have hr : 0 < R := div_pos (coeff_pos b n p hb (by omega)) hc
  have hup (s : ℕ) (hs : s < p+1) :
      coeff b n s * R^s ≤ coeff b n (↑(s+1 : ℕ)) * R^(s+1) := by
    have he : coeff b n s ≤ coeff b n (↑(s+1 : ℕ)) * R := by
      unfold R
      rw [← mul_div_assoc, le_div_iff₀ hc]
      exact cross b n s p (by omega)
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right he (pow_nonneg hr.le _)
  have hdown (s : ℕ) (hs : p+1 ≤ s) :
      coeff b n (↑(s+1 : ℕ)) * R^(s+1) ≤ coeff b n s * R^s := by
    have he : coeff b n (↑(s+1 : ℕ)) * R ≤ coeff b n s := by
      unfold R
      rw [← mul_div_assoc, div_le_iff₀ hc, mul_comm, mul_comm (coeff b n s)]
      exact cross b n p s (by omega)
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right he (pow_nonneg hr.le _)
  refine ⟨R, hr, fun s => ?_⟩
  rcases le_total s (p+1) with h | h
  · induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ s hs ih => exact (hup s hs).trans ih
  · induction s, h using Nat.le_induction with
    | base => exact le_rfl
    | succ s hs ih => exact (hdown s hs).trans ih

theorem powers (b n t M : ℕ) (hb : 2 ≤ b) (ht : 0 < t) (hd : t < n*(b-1))
    (h₁ : n ≤ M*t) (h₂ : n ≤ M*(n*(b-1)-t))
    (R : ℝ) (hR : 0 < R) (hp : ∀ s : ℕ, coeff b n s * R^s ≤ coeff b n t * R^t) :
    1 / ((b:ℝ)^M) ≤ R ∧ R ≤ (b:ℝ)^M := by
  have hb' : 1 ≤ (b:ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have hc (s : ℕ) : coeff b n s * R^s ≤ (b:ℝ)^n * R^t :=
    (hp s).trans (mul_le_mul_of_nonneg_right (coeff_upper b n t) (pow_nonneg hR.le _))
  constructor
  · rw [div_le_iff₀ (by positivity : 0 < (b:ℝ)^M)]
    apply le_of_pow_le_pow_left₀ ht.ne' (by positivity)
    rw [one_pow, mul_pow, mul_comm, ← pow_mul]
    refine (coeff_zero b n hb).trans ?_
    have h := hc 0
    rw [Nat.cast_zero, pow_zero, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb' h₁) (by positivity))
  · let d := n*(b-1)
    apply le_of_pow_le_pow_left₀ (show d-t ≠ 0 by unfold d; omega) (by positivity)
    rw [← pow_mul]
    refine le_trans ?_ (pow_le_pow_right₀ hb' h₂)
    apply le_of_mul_le_mul_right _ (pow_pos hR t)
    rw [← pow_add, Nat.sub_add_cancel hd.le]
    exact (le_mul_of_one_le_left (pow_nonneg hR.le _) (coeff_last b n hb)).trans (hc d)

theorem lower (b : ℕ) (hb : 2 ≤ b) (B R : ℝ) (hB : 1 ≤ B)
    (h₁ : 1 / B ≤ R) (h₂ : R ≤ B) (d : Fin b) :
    (1 / B)^b / ((b : ℝ)*B^b) ≤ R^d.val / (∑ j : Fin b, R^j.val) := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hB' : 0 < B := by linarith
  have hR : 0 < R := lt_of_lt_of_le (by positivity) h₁
  have hden : 0 < ∑ j : Fin b, R^j.val :=
    Finset.sum_pos' (fun _ _ => by positivity) ⟨d, mem_univ _, by positivity⟩
  have hlo : (1/B)^b ≤ R^d.val := by
    refine (pow_le_pow_of_le_one (by positivity : 0 ≤ 1/B) ?_ d.isLt.le).trans
      (pow_le_pow_left₀ (by positivity) h₁ _)
    rw [div_le_iff₀ hB', one_mul]
    exact hB
  have hhi : (∑ j : Fin b, R^j.val) ≤ (b:ℝ)*B^b := by
    calc
      _ ≤ ∑ _ : Fin b, B^b := Finset.sum_le_sum fun j _ =>
        (pow_le_pow_left₀ hR.le h₂ _).trans (pow_le_pow_right₀ hB j.isLt.le)
      _ = _ := by simp
  rw [div_le_div_iff₀ (by positivity) hden]
  exact mul_le_mul hlo hhi hden.le (by positivity)

theorem total (b n t : ℕ) (R : ℝ) (hp : ∀ s : ℕ, coeff b n s * R^s ≤ coeff b n t * R^t) :
    (∑ j : Fin b, R^j.val)^n ≤
      ((n*b+1 : ℕ) : ℝ) *
        (((Finset.univ.filter (fun a : Fin n → Fin b => (∑ i, (a i).val) = t)).card : ℕ) : ℝ) *
        R^t := by
  rw [generating, ← coeff_nat]
  refine (sum_le_sum (s := range (n*b+1)) (fun s _ => hp s)).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]

end FixedSum.Tilt

namespace FixedSum
open FixedSum.Tilt

theorem tilt (b : ℕ) (hb : 2 ≤ b) (e : ℝ) (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n t : ℕ), 0 < n → e * (n : ℝ) ≤ (t : ℝ) →
      (t : ℝ) ≤ (((b-1 : ℕ) : ℝ) - e) * n →
      ∃ R : ℝ, 0 < R ∧ (∀ d : Fin b, δ ≤ R ^ d.val / (∑ j : Fin b, R ^ j.val)) ∧
      (∑ j : Fin b, R ^ j.val)^n ≤ ((n*b+1 : ℕ) : ℝ) *
        (((Finset.univ.filter (fun a : Fin n → Fin b => (∑ i, (a i).val) = t)).card : ℕ) : ℝ) *
        R^t := by
  obtain ⟨M, hM⟩ := exists_nat_ge (1/e)
  rw [div_le_iff₀ he] at hM
  let B := (b:ℝ)^M
  have hb' : 1 ≤ (b:ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have hB : 1 ≤ B := one_le_pow₀ hb'
  have hB' : 0 < B := by linarith
  have hbp : 0 < (b:ℝ) := by linarith
  refine ⟨(1/B)^b / ((b:ℝ)*B^b), by positivity, ?_⟩
  intro n t hn h₁ h₂
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hpos := mul_pos he hn'
  have ht : 0 < t := by exact_mod_cast hpos.trans_le h₁
  have hd : t < n*(b-1) := by
    have hd' : (t:ℝ) < (n:ℝ) * ((b-1:ℕ):ℝ) := by linarith
    exact_mod_cast hd'
  have h₃ : e * (n:ℝ) ≤ ((n*(b-1) - t : ℕ) : ℝ) := by
    rw [Nat.cast_sub hd.le, Nat.cast_mul]
    linarith
  have hsize (k : ℕ) (h : e * (n:ℝ) ≤ k) : n ≤ M*k := by
    have h' := mul_le_mul_of_nonneg_right hM hn'.le
    rw [one_mul, mul_assoc] at h'
    exact_mod_cast h'.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg M))
  obtain ⟨R, hR, hp⟩ := peak b n t hb ht hd.le
  obtain ⟨hl, hu⟩ := powers b n t M hb ht hd (hsize t h₁) (hsize _ h₃) R hR hp
  exact ⟨R, hR, lower b hb B R hB hl hu, total b n t R hp⟩

end FixedSum

end

section

namespace FixedSum
open Filter
open scoped Topology

theorem rate {b : ℕ} (hb : 2 ≤ b) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (K : ℕ) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k : ℕ,
      (if K ≤ k then ((k*b+1 : ℕ) : ℝ)^2 * ρ^(k/2-1) else 1) ≤
        C * ((b^k : ℕ):ℝ)^(-η) := by
  let r := Real.sqrt ρ
  have hr : 0 < r := Real.sqrt_pos.2 hρ
  have hr2 : r^2 = ρ := Real.sq_sqrt hρ.le
  have hr' : r < 1 := by nlinarith
  have hb' : 0 < (b:ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hc : Continuous (fun x : ℝ => r * (b:ℝ)^x) :=
    continuous_const.mul (Real.continuous_const_rpow hb'.ne')
  have he : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), r * (b:ℝ)^x < 1 := by
    apply mem_nhdsWithin_of_mem_nhds
    exact (isOpen_lt hc continuous_const).mem_nhds (by simpa using hr')
  obtain ⟨η,hη,hq⟩ := (eventually_mem_nhdsWithin.and he).exists
  change 0 < η at hη
  let q := r * (b:ℝ)^η
  have hq0 : 0 < q := by unfold q; positivity
  let f (k : ℕ) := if K ≤ k then ((k*b+1 : ℕ) : ℝ)^2 * ρ^(k/2-1) else 1
  have hdecay (k : ℕ) : ρ^(k/2-1) ≤ r^k / r^3 := by
    rw [le_div_iff₀ (by positivity : 0 < r^3), ← hr2, ← pow_mul, ← pow_add]
    exact pow_le_pow_of_le_one hr.le hr'.le (by omega)
  have hlim : Tendsto (fun k : ℕ => f k * ((b:ℝ)^η)^k) atTop (𝓝 0) := by
    have hmaj : Tendsto (fun k : ℕ => ((b:ℝ)+1)^2 / r^3 * ((k:ℝ)^2 * q^k))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_const_mul_const_pow_of_lt_one 2 hq0.le hq).const_mul (((b:ℝ)+1)^2 / r^3)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj ?_ ?_
    · filter_upwards [eventually_ge_atTop K] with k hk
      simp only [f, ite_eq_left hk]
      positivity
    · filter_upwards [eventually_ge_atTop K, eventually_ge_atTop 1] with k hk hk'
      have hkp : 1 ≤ (k:ℝ) := by exact_mod_cast hk'
      have hl : ((k*b+1 : ℕ) : ℝ) ≤ (k:ℝ)*((b:ℝ)+1) := by
        push_cast
        linarith
      simp only [f, ite_eq_left hk]
      calc
        _ ≤ ((k:ℝ)*((b:ℝ)+1))^2 * (r^k / r^3) * ((b:ℝ)^η)^k :=
          mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) hl _)
            (hdecay k) (by positivity) (by positivity)) (by positivity)
        _ = _ := by
          unfold q
          rw [mul_pow r]
          ring
  obtain ⟨C, hC⟩ := hlim.bddAbove_range
  refine ⟨max 1 C, η, lt_of_lt_of_le zero_lt_one (le_max_left _ _), hη, fun k => ?_⟩
  rw [Nat.cast_pow, Real.rpow_neg (by positivity), ← Real.rpow_pow_comm hb'.le,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact (hC (Set.mem_range_self k)).trans (le_max_right _ _)

end FixedSum

end

section

namespace FixedSum
open Finset

theorem remove_digit {b n m : ℕ} {ε : ℝ} (he : 0 < ε) (a0 : Fin b)
    (hsize : (b : ℝ) ≤ ε/2 * ((n:ℝ)+1))
    (hlo : ε * ((n+1:ℕ):ℝ) ≤ (m:ℝ))
    (hhi : (m:ℝ) ≤ (((b-1:ℕ):ℝ)-ε) * ((n+1:ℕ):ℝ)) :
    ∃ t : ℕ, m = a0.val+t ∧ ε/2 * (n:ℝ) ≤ (t:ℝ) ∧
      (t:ℝ) ≤ (((b-1:ℕ):ℝ) - ε/2) * n := by
  rw [Nat.cast_add, Nat.cast_one] at hlo hhi
  have ha : (a0.val:ℝ) < b := by exact_mod_cast a0.isLt
  have h₁ : (a0.val:ℝ) ≤ m := by
    have : 0 ≤ ε*((n:ℝ)+1) := by positivity
    linarith
  have ham : a0.val ≤ m := by exact_mod_cast h₁
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le ham
  rw [Nat.cast_add] at hlo hhi
  have hb' : ((b-1:ℕ):ℝ) ≤ b := by exact_mod_cast Nat.sub_le b 1
  refine ⟨t, rfl, ?_, ?_⟩
  · linarith
  · linarith [Nat.cast_nonneg (α := ℝ) a0.val]

theorem unweight {Y M N r X Q p : ℝ} (hY : 0 ≤ Y) (hM : 0 ≤ M) (hMN : M ≤ N)
    (hr : 0 < r) (hp : 0 ≤ p)
    (hcount : Q ≤ M * Y * r) (hsum : r * X ≤ Q * (M * p)) :
    X ≤ N^2 * p * Y := by
  apply le_of_mul_le_mul_left _ hr
  calc
    _ ≤ M * Y * r * (M * p) :=
      hsum.trans (mul_le_mul_of_nonneg_right hcount (mul_nonneg hM hp))
    _ = r * (M^2 * p * Y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM hMN _) hp) hY) hr.le

theorem trivial_character {q : ℕ} (h0 : ℤ) (χ : DirichletCharacter ℂ q) (E : Finset ℕ) :
    ‖∑ x ∈ E, starRingEnd ℂ (χ (((x:ℤ)+h0:ℤ) : ZMod q))‖ ≤ (E.card:ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ E, (1:ℝ) := by
      refine sum_le_sum fun x _ => ?_
      rw [RCLike.norm_conj]
      exact χ.norm_le_one _
    _ = _ := by simp

theorem finish (b : ℕ) (hb : 2 ≤ b) (ε : ℝ) (he : 0 < ε)
    (_he' : ε < ((b-1:ℕ):ℝ)/2)
    (analytic : ∀ (ρ δ : ℝ), 0 < ρ → 0 < δ →
      (∀ P : Fin b → ℝ, (∀ d, δ ≤ P d) → (∑ d, P d) = 1 → Damped P ρ) →
      ∀ (n t : ℕ), 4 ≤ n+1 → ∀ R : ℝ, 0 < R →
      (∀ d : Fin b, δ ≤ R ^ d.val / (∑ j : Fin b, R ^ j.val)) →
      ∀ (h0 : ℤ) (a0 : Fin b), Nat.Coprime ((a0.val:ℤ)+h0).natAbs b →
      ∀ χ : DirichletCharacter ℂ (b^(n+1)), DirichletCharacter.IsPrimitive χ →
        R^t * ‖∑ x ∈ layer a0 (n+1) (a0.val+t),
          starRingEnd ℂ (χ (((x:ℤ)+h0:ℤ) : ZMod (b^(n+1))))‖ ≤
        (∑ j : Fin b, R ^ j.val)^n * (((n*b+1 : ℕ):ℝ) * ρ^((n+1)/2-1))) :
    ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ (k m : ℕ) (_hk : 4 ≤ k),
      ε * (k : ℝ) ≤ (m : ℝ) → (m : ℝ) ≤ (((b - 1 : ℕ) : ℝ) - ε) * (k : ℝ) →
      ∀ (h0 : ℤ) (a0 : Fin b), Nat.Coprime ((a0.1 : ℤ) + h0).natAbs b →
      ∀ (χ : DirichletCharacter ℂ (b ^ k)), DirichletCharacter.IsPrimitive χ →
      let E := (Finset.range (b ^ k)).filter (fun x => x % b = a0.1 ∧
        (∑ j ∈ Finset.range k, (x / b ^ j) % b) = m)
      ‖∑ x ∈ E, starRingEnd ℂ (χ (((x : ℤ) + h0 : ℤ) : ZMod (b ^ k)))‖ ≤
        C * ((b ^ k : ℕ) : ℝ) ^ (-η) * (E.card : ℝ) := by
  have he₂ : 0 < ε/2 := by positivity
  obtain ⟨δ, hδ, ht⟩ := tilt b hb (ε/2) he₂
  obtain ⟨ρ, hρ, hρ', hD⟩ := damping hb hδ
  obtain ⟨K, hK⟩ := exists_nat_ge ((b:ℝ)/(ε/2))
  rw [div_le_iff₀ he₂, mul_comm] at hK
  obtain ⟨C, η, hC, hη, hrate⟩ := rate hb hρ hρ' K
  refine ⟨C, η, hC, hη, ?_⟩
  intro k m hk
  cases k with
  | zero => omega
  | succ n =>
    intro hlo hhi h0 a0 ha χ hχ
    change ‖∑ x ∈ layer a0 (n+1) m,
      starRingEnd ℂ (χ (((x:ℤ)+h0:ℤ) : ZMod (b^(n+1))))‖ ≤
      C * ((b^(n+1) : ℕ) : ℝ)^(-η) * ((layer a0 (n+1) m).card:ℝ)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hrate (n+1)) (Nat.cast_nonneg _))
    by_cases hlarge : K ≤ n+1
    · rw [ite_eq_left hlarge]
      have hs : (b : ℝ) ≤ ε/2 * ((n:ℝ)+1) := by
        exact hK.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hlarge) he₂.le)
      obtain ⟨t, rfl, hlt, hut⟩ := remove_digit he a0 hs hlo hhi
      obtain ⟨R, hR, hP, hcount⟩ := ht n t (by omega) hlt hut
      have hsum := analytic ρ δ hρ hδ hD n t hk R hR hP h0 a0 ha χ hχ
      have hmn : ((n*b+1:ℕ):ℝ) ≤ (((n+1)*b+1:ℕ):ℝ) := by
        exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_right b (Nat.le_succ n)) 1
      refine unweight (Nat.cast_nonneg _) (Nat.cast_nonneg _) hmn
        (pow_pos hR t) (pow_nonneg hρ.le _) ?_ hsum
      rw [layer_card]
      exact hcount
    · rw [ite_eq_right hlarge, one_mul]
      exact trivial_character h0 χ _

end FixedSum

end

section

theorem Conjectures.Goldbach.VdpFixedDigitSumCor : (∀ (b : ℕ) (hb : 2 ≤ b) (ε : ℝ), 0 < ε → ε < ((b - 1 : ℕ) : ℝ) / 2 → ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ (k m : ℕ) (hk : 4 ≤ k), ε * (k : ℝ) ≤ (m : ℝ) → (m : ℝ) ≤ (((b - 1 : ℕ) : ℝ) - ε) * (k : ℝ) → ∀ (h0 : ℤ) (a0 : Fin b), Nat.Coprime ((a0.1 : ℤ) + h0).natAbs b → ∀ (χ : DirichletCharacter ℂ (b ^ k)), DirichletCharacter.IsPrimitive χ → let E := (Finset.range (b ^ k)).filter (fun x => x % b = a0.1 ∧ (∑ j ∈ Finset.range k, (x / b ^ j) % b) = m); ‖∑ x ∈ E, starRingEnd ℂ (χ (((x : ℤ) + h0 : ℤ) : ZMod (b ^ k)))‖ ≤ C * ((b ^ k : ℕ) : ℝ) ^ (-η) * (E.card : ℝ)) := by
  intro b hb ε he he'
  exact FixedSum.finish b hb ε he he' (FixedSum.analytic b hb)

end
