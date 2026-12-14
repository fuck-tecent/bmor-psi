import Conjectures.Goldbach.TgfqtLong.TraceReduction

/-!
# Exterior operators, degree bounds and resonant subsets

Control the cost of the digit shifts, the exterior signs and the degree bands.
The distinguished subsets bound the dimension of the surviving space.
-/

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ}

def mass (p n : ℕ) := (p.digits n).sum

theorem split_digit (n : ℕ) (hp : 1 < p) :
    mass p n = n % p + mass p (n/p) := by
  by_cases hn : n = 0
  · simp [hn,mass]
  unfold mass
  rw [Nat.digits_eq_cons_digits_div hp hn,List.sum_cons]

variable {u n m : ℕ}

theorem shift_down (hp : 0 < p) (hm : m < p^(u+1)) : m/p < p^u := by
  rw [Nat.div_lt_iff_lt_mul hp]
  rwa [← pow_succ]

theorem digit_bound (hp : 1 < p) (hn : n < p^u) : mass p n ≤ u * (p-1) := by
  induction u generalizing n with
  | zero =>
    rw [pow_zero] at hn
    simp [show n = 0 from by omega,mass]
  | succ u ih =>
    rw [split_digit n hp,Nat.succ_mul]
    have h := ih (shift_down (by omega) hn)
    have he := Nat.mod_lt n (by omega : 0 < p)
    omega

theorem gap (hp : 1 < p) (hn : n < m) (hm : m < p^(u+1)) :
    mass p n + 1 ≤ mass p m + u * (p-1) := by
  have hp' : 0 < p := by omega
  induction u generalizing n m with
  | zero =>
    rw [pow_one] at hm
    have h := hn.trans hm
    rw [split_digit n hp,split_digit m hp,Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt h,
      Nat.div_eq_of_lt hm,Nat.div_eq_of_lt h]
    omega
  | succ u ih =>
    rw [split_digit n hp,split_digit m hp]
    rcases (show n/p ≤ m/p from Nat.div_le_div_right hn.le).eq_or_lt with h|h
    · have he := Nat.mod_add_div m p
      rw [← h] at he
      have h' := Nat.mod_add_div n p
      rw [h]
      omega
    · have he := ih h (shift_down hp' hm)
      have h' := Nat.mod_lt n hp'
      rw [Nat.succ_mul]
      omega

variable [Fact p.Prime]

theorem fact_norm (n : ℕ) : ‖(n.factorial : ℂ_[p])‖ =
    (p:ℝ)^(-(multiplicity p n.factorial:ℝ)) := by
  have hn : (n.factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h : (n.factorial : ℂ_[p]) =
      ((n.factorial : ℚ_[p]) : ℂ_[p]) :=
    (map_natCast (algebraMap ℚ_[p] ℂ_[p]) _).symm
  rw [h,PadicComplex.norm_extends',Padic.norm_eq_zpow_neg_valuation hn,
    Padic.valuation_natCast,← Real.rpow_intCast]
  simp

theorem balance (n : ℕ) : (p:ℝ) - 1 > 0 ∧
    ((p:ℝ)-1) * (multiplicity p n.factorial:ℝ) = n - (mass p n:ℝ) := by
  have hp := (Fact.out : p.Prime)
  refine ⟨sub_pos.mpr (by exact_mod_cast hp.one_lt),?_⟩
  have h := congrArg (Nat.cast : ℕ → ℝ) (hp.sub_one_mul_multiplicity_factorial (n:=n))
  rw [Nat.cast_mul,Nat.cast_sub (Nat.digit_sum_le p n),Nat.cast_sub hp.one_lt.le,Nat.cast_one] at h
  exact h

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

def ladder (p : ℕ) [Fact p.Prime] (k : ℕ) : ℂ_[p] := dworkGamma p ^ k / k.factorial

variable {m n u : ℕ}

theorem gamma_nz (p : ℕ) [Fact p.Prime] : dworkGamma p ≠ 0 :=
  norm_pos_iff.mp (EvalSum.Action.gamma_pos p)

theorem ladder_ne (p n : ℕ) [Fact p.Prime] : ladder p n ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (gamma_nz p)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem ladder_succ (p n : ℕ) [Fact p.Prime] :
    (n+1:ℂ_[p]) * ladder p (n+1) = dworkGamma p * ladder p n := by
  have hn : (n+1:ℂ_[p]) ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  rw [ladder,ladder,pow_succ',Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    ← mul_div_assoc,← mul_div_assoc,mul_div_mul_left _ _ hn]

theorem norm_ladder (p n : ℕ) [Fact p.Prime] :
    ‖ladder p n‖ = (p:ℝ) ^ (-(mass p n:ℝ)/((p:ℝ)-1)) := by
  have hp := (Fact.out : p.Prime)
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  rw [ladder,norm_div,norm_pow,norm_dworkGamma,fact_norm,← Real.rpow_natCast _ n,
      ← Real.rpow_mul hp'.le,← Real.rpow_sub hp']
  congr 1
  obtain ⟨hu,h⟩ := balance (p:=p) n
  field_simp
  linarith

theorem norm_ladder_le (p n : ℕ) [Fact p.Prime] : ‖ladder p n‖ ≤ 1 := by
  rw [norm_ladder]
  exact Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    (div_nonpos_of_nonpos_of_nonneg (by simp) (balance (p:=p) n).1.le)

theorem inv_step (m n : ℕ) (h : mass p n + 1 ≤ mass p m + u*(p-1)) :
    ‖ladder p m / (ladder p n * dworkGamma p)‖ ≤ (p:ℝ)^u := by
  have hp := (Fact.out : p.Prime)
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  rw [norm_div,norm_mul,norm_ladder,norm_ladder,norm_dworkGamma,← Real.rpow_add hp',
    ← Real.rpow_sub hp',← Real.rpow_natCast _ u]
  refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) ?_
  have hh := Nat.cast_le (α:=ℝ) |>.mpr h
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hp.one_lt.le,
    Nat.cast_one] at hh
  rw [← add_div,← sub_div,div_le_iff₀ (balance (p:=p) n).1]
  linarith

theorem interval (hn : n < m) (hm : m < p^(u+1)) :
    ‖ladder p m / (ladder p n * dworkGamma p)‖ ≤ (p:ℝ)^u :=
  inv_step m n (gap (Fact.out : p.Prime).one_lt hn hm)

theorem descending (hn : n < p^u) (m : ℕ) :
    ‖ladder p m / (ladder p n * dworkGamma p)‖ ≤ (p:ℝ)^(u+1) := by
  apply inv_step
  have hh := digit_bound (Fact.out : p.Prime).one_lt hn
  have hp := (Fact.out : p.Prime).one_lt
  rw [Nat.succ_mul]
  omega

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

theorem inv_ladder {n u : ℕ} (hn : n < p^u) : ‖(ladder p n)⁻¹‖ ≤ (p:ℝ)^u := by
  have hp := (Fact.out : p.Prime)
  rw [norm_inv,norm_ladder,← Real.rpow_neg (Nat.cast_nonneg p),← neg_div,neg_neg,
    ← Real.rpow_natCast _ u]
  refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le)
    ((div_le_iff₀ (balance (p:=p) n).1).mpr ?_)
  have h := Nat.cast_le (α:=ℝ) |>.mpr (digit_bound hp.one_lt hn)
  rwa [Nat.cast_mul,Nat.cast_sub hp.one_lt.le,Nat.cast_one] at h

theorem norm_two (ho : Odd p) : ‖(2 : ℂ_[p])‖ = 1 := by
  have h : ((2:ℕ) : ℂ_[p]) = (((2:ℕ) : ℚ_[p]) : ℂ_[p]) :=
    (map_natCast (algebraMap ℚ_[p] ℂ_[p]) _).symm
  rw [← Nat.cast_ofNat (n:=2),h,PadicComplex.norm_extends',Padic.norm_natCast_eq_one_iff]
  exact Nat.coprime_two_right.mpr ho

def residue (p u : ℕ) [Fact p.Prime] : ℂ_[p] := (p:ℂ_[p])^u / 2

theorem residue_norm (ho : Odd p) (u : ℕ) : ‖residue p u‖ = ((p:ℝ)^u)⁻¹ := by
  rw [residue,norm_div,norm_two ho,div_one,norm_pow,norm_p_padicComplex,inv_pow]

def rise (p k : ℕ) [Fact p.Prime] : ℂ_[p] :=
  ladder p k / ((-4)^k * ladder p (2*k))

theorem rise_ne (p k : ℕ) [Fact p.Prime] : rise p k ≠ 0 :=
  div_ne_zero (ladder_ne _ _) (mul_ne_zero (pow_ne_zero _ (by norm_num)) (ladder_ne _ _))

theorem rise_start (p : ℕ) [Fact p.Prime] : rise p 0 = 1 := by simp [rise,ladder]

theorem rise_step (p k : ℕ) [Fact p.Prime] :
    dworkGamma p * rise p (k+1) = -((k : ℂ_[p]) + 1/2) * rise p k := by
  have hk (j : ℕ) : ladder p (j+1) = dworkGamma p * ladder p j / (j+1) := by
    rw [eq_div_iff (by exact_mod_cast (show j+1 ≠ 0 by omega)),mul_comm,ladder_succ]
  rw [rise,rise,show 2*(k+1) = 2*k+1+1 by omega,pow_succ,hk k,hk (2*k+1),hk (2*k)]
  have h0 : ((k:ℂ_[p])+1) ≠ 0 := by exact_mod_cast (show k+1 ≠ 0 by omega)
  have h1 : ((2:ℂ_[p])*k+1) ≠ 0 := by exact_mod_cast (show 2*k+1 ≠ 0 by omega)
  have h2 : ((2:ℂ_[p])*k+1+1) ≠ 0 := by exact_mod_cast (show 2*k+1+1 ≠ 0 by omega)
  have h3 := gamma_nz p
  have h4 := ladder_ne p (2*k)
  push_cast
  field_simp
  ring

theorem norm_four (ho : Odd p) (k : ℕ) : ‖(-4 : ℂ_[p]) ^ k‖ = 1 := by
  rw [norm_pow,norm_neg,show (4:ℂ_[p]) = 2*2 by norm_num,norm_mul,norm_two ho,one_mul,one_pow]

theorem rise_norm (ho : Odd p) {k u : ℕ} (hk : 2*k < p^u) :
    ‖rise p k‖ ≤ (p:ℝ)^u ∧ ‖(rise p k)⁻¹‖ ≤ (p:ℝ)^u := by
  rw [rise,div_eq_mul_inv,mul_inv_rev,norm_mul,norm_mul,norm_inv (_^_),norm_four ho,
    inv_one,mul_one,mul_inv_rev,mul_inv_rev,inv_inv,inv_inv,norm_mul,norm_mul,norm_four ho,one_mul]
  exact ⟨(mul_le_of_le_one_left (norm_nonneg _) (norm_ladder_le ..)).trans (inv_ladder hk),
    (mul_le_of_le_one_left (norm_nonneg _) (norm_ladder_le ..)).trans (inv_ladder (by omega))⟩

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

variable {I : Type} [LinearOrder I]

def sgn (p : ℕ) [Fact p.Prime] (S : Finset I) (i : I) : ℂ_[p] :=
  (-1 : ℂ_[p])^(S.filter (· < i)).card

variable {i j : I} {S : Finset I}

theorem sgn_self (p : ℕ) [Fact p.Prime] (i : I) (S : Finset I) :
    sgn p S i * sgn p S i = 1 := by
  rw [sgn,← mul_pow]
  simp

theorem sgn_norm (p : ℕ) [Fact p.Prime] (i : I) (S : Finset I) :
    ‖sgn p S i‖ = 1 := by simp [sgn]

theorem sgn_insert (p : ℕ) [Fact p.Prime] (i : I) (S : Finset I) :
    sgn p (insert i S) i = sgn p S i := by simp [sgn,filter_insert]

theorem sgn_erase (p : ℕ) [Fact p.Prime] (i : I) (S : Finset I) :
    sgn p (S.erase i) i = sgn p S i := by
  by_cases hi : i ∈ S
  · exact (sgn_insert p i (S.erase i)).symm.trans (by rw [insert_erase hi])
  · rw [erase_eq_of_notMem hi]

theorem sgn_more (p : ℕ) [Fact p.Prime] (hi : i ∉ S) (j : I) :
    sgn p (insert i S) j = (if i < j then -1 else 1) * sgn p S j := by
  rw [sgn,sgn,filter_insert]
  split
  next h =>
    rw [card_insert_of_notMem (by simp [hi]),pow_succ']
  next => rw [one_mul]

theorem interchange (p : ℕ) [Fact p.Prime] (hi : i ∉ S) (hj : j ∉ S) (hne : i ≠ j) :
    sgn p (insert i S) j * sgn p S i = -(sgn p (insert j S) i * sgn p S j) := by
  rw [sgn_more p hi,sgn_more p hj]
  rcases lt_or_gt_of_ne hne with h|h
  · rw [ite_eq_left h,ite_eq_right h.not_gt]; ring
  · rw [ite_eq_right h.not_gt,ite_eq_left h]; ring

theorem exchange (p : ℕ) [Fact p.Prime] (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    sgn p S i * sgn p (S.erase i) j = -(sgn p S j * sgn p (S.erase j) i) := by
  have h := interchange p (j:=i) (i:=j) (S:=(S.erase j).erase i) (by simp) (by simp) hne.symm
  rw [insert_erase (mem_erase.mpr ⟨hne,hi⟩)] at h
  rw [erase_right_comm] at h
  rw [insert_erase (mem_erase.mpr ⟨hne.symm,hj⟩),sgn_erase,erase_right_comm,sgn_erase] at h
  rw [erase_right_comm,sgn_erase,erase_right_comm] at h
  simpa only [sgn_erase] using h

theorem twist (p : ℕ) [Fact p.Prime] (hi : i ∈ S) (hj : j ∉ S) :
    sgn p S i * sgn p (S.erase i) j = -(sgn p S j * sgn p (insert j S) i) := by
  have hne : i ≠ j := ne_of_mem_of_not_mem hi hj
  have h := exchange p (S:=insert j S) (mem_insert_of_mem hi) (mem_insert_self _ _) hne
  rw [erase_insert hj,erase_insert_of_ne hne.symm,sgn_insert,sgn_insert] at h
  have h1 := congrArg (fun x => sgn p (insert j S) i * x) h
  rw [← mul_assoc,sgn_self,one_mul] at h1
  rw [h1]
  linear_combination -(sgn p S j * sgn p (insert j S) i) * sgn_self p i S

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

variable {I : Type} [LinearOrder I]

abbrev Sheet (p : ℕ) [Fact p.Prime] (I : Type) := Finset I → ℂ_[p]
abbrev Act (p : ℕ) [Fact p.Prime] (I : Type) := Module.End ℂ_[p] (Sheet p I)

def wedge (p : ℕ) [Fact p.Prime] (i : I) : Act p I where
  toFun f S := if i ∈ S then sgn p S i * f (S.erase i) else 0
  map_add' f g := by funext S; by_cases h : i ∈ S <;> simp [h,mul_add]
  map_smul' a f := by funext S; by_cases h : i ∈ S <;> simp [h,mul_left_comm]

def cut (p : ℕ) [Fact p.Prime] (i : I) : Act p I where
  toFun f S := if i ∈ S then 0 else sgn p S i * f (insert i S)
  map_add' f g := by funext S; by_cases h : i ∈ S <;> simp [h,mul_add]
  map_smul' a f := by funext S; by_cases h : i ∈ S <;> simp [h,mul_left_comm]

theorem wedge_def (i : I) (x : Sheet p I) (S : Finset I) :
    wedge p i x S = if i ∈ S then sgn p S i * x (S.erase i) else 0 := rfl

theorem cut_def (i : I) (x : Sheet p I) (S : Finset I) :
    cut p i x S = if i ∈ S then 0 else sgn p S i * x (insert i S) := rfl

theorem ww (p : ℕ) [Fact p.Prime] (i j : I) : wedge p i * wedge p j = -(wedge p j * wedge p i) := by
  ext1 x
  funext S
  by_cases h : i = j
  · subst j; simp [wedge_def]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [wedge_def,hi,hj,h,Ne.symm h]
  rw [← mul_assoc,exchange p hi hj h,neg_mul,mul_assoc,erase_right_comm]

theorem wc (p : ℕ) [Fact p.Prime] (i j : I) :
    wedge p i * cut p j + cut p j * wedge p i = if i = j then 1 else 0 := by
  ext1 x
  funext S
  by_cases h : i = j
  · subst j
    by_cases hi : i ∈ S
    · simp [wedge_def,cut_def,hi,insert_erase hi,sgn_erase,
        ← mul_assoc,sgn_self]
    · simp [wedge_def,cut_def,hi,erase_insert hi,sgn_insert,
        ← mul_assoc,sgn_self]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [wedge_def,cut_def,hi,hj,h,Ne.symm h]
  rw [← mul_assoc,twist p hi hj,neg_mul,mul_assoc,erase_insert_of_ne (Ne.symm h),neg_add_cancel]

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

variable {I : Type} [LinearOrder I]

variable [Fintype I]

abbrev Row (p : ℕ) [Fact p.Prime] (I : Type) := I → ℂ_[p]

def up (a : Row p I) : Act p I := ∑ i, a i • wedge p i
def dn (a : Row p I) : Act p I := ∑ i, a i • cut p i

variable (a b : Row p I)

omit [LinearOrder I] in
theorem skew {U V : I → Act p I} (hu : ∀ i j, U i * V j = -(V j * U i)) :
    (∑ i, a i • U i) * (∑ j, b j • V j) = -((∑ j, b j • V j) * (∑ i, a i • U i)) := by
  rw [sum_mul,mul_sum,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,sum_mul,← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,hu,smul_neg,smul_neg,
    smul_comm]

theorem up_up : up a * up b = -(up b * up a) := skew a b (ww p)

theorem up_dn : up a * dn b + dn b * up a = (a ⬝ᵥ b) • (1:Act p I) := by
  rw [up,dn,sum_mul,mul_sum _ _ (∑ j, b j • cut p j),← sum_add_distrib,dotProduct,sum_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,sum_mul,← sum_add_distrib,← sum_ite_eq_of_mem univ i (fun j => (a i*b j) • (1:Act p I)) (mem_univ i)]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,smul_comm (b j) (a i),
    ← smul_add,← smul_add,wc]
  split <;> simp [smul_smul]

theorem up_sq : up a * up a = 0 := by
  have h := up_up a a
  apply LinearMap.ext
  intro x
  funext S
  exact neg_eq_self.mp (congrFun (DFunLike.congr_fun h.symm x) S)

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

variable {I : Type} [LinearOrder I]

variable [Fintype I]

variable {J : Type}

def short (f : Act p I) := ∀ x, ‖f x‖ ≤ ‖x‖

omit [LinearOrder I] in
theorem short.mul {f g : Act p I} (hf : short f) (hg : short g) : short (f*g) :=
  fun x => (hf _).trans (hg x)

omit [LinearOrder I] in
theorem short.one : short (1 : Act p I) := fun _ => le_rfl

theorem wedge_short (p : ℕ) [Fact p.Prime] (i : I) : short (wedge p i) := by
  intro x
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun S => ?_
  rw [wedge_def]
  split
  · rw [norm_mul,sgn_norm,one_mul]; exact norm_le_pi_norm _ _
  · rw [norm_zero]; exact norm_nonneg _

theorem cut_short (p : ℕ) [Fact p.Prime] (i : I) : short (cut p i) := by
  intro x
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun S => ?_
  rw [cut_def]
  split
  · rw [norm_zero]; exact norm_nonneg _
  · rw [norm_mul,sgn_norm,one_mul]; exact norm_le_pi_norm _ _

omit [LinearOrder I] in
theorem short.combine {F : I → Act p I} (hF : ∀ i, short (F i)) {a : Row p I} (ha : ‖a‖ ≤ 1) :
    short (∑ i, a i • F i) := by
  intro x
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun S => ?_
  simp only [LinearMap.sum_apply,Finset.sum_apply]
  refine norm_sum_le_of_forall_le _ _ (norm_nonneg _) fun i _ => ?_
  change ‖a i * F i x S‖ ≤ _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm a i).trans ha)).trans
    ((norm_le_pi_norm _ S).trans (hF i x))

theorem up_short {a : Row p I} (ha : ‖a‖ ≤ 1) : short (up a) :=
  short.combine (wedge_short p) ha

theorem dn_short {a : Row p I} (ha : ‖a‖ ≤ 1) : short (dn a) :=
  short.combine (cut_short p) ha

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

variable {I : Type} [LinearOrder I]

variable [Fintype I]

variable {J : Type}

variable [LinearOrder J] (a b : J → Row p I)

def blade (S : Finset J) : Act p I :=
  (S.sort (· ≤ ·)).foldr (fun j x => up (a j) * x) 1

def dualBlade (S : Finset J) : Act p I :=
  (S.sort (· ≤ ·)).foldr (fun j x => x * dn (a j)) 1

variable {j : J} {S : Finset J}

theorem blade_min (hj : ∀ i ∈ S, j < i) :
    blade a (insert j S) = up (a j) * blade a S := by
  rw [blade,sort_insert _ (fun i hi => (hj i hi).le) (fun h => (hj j h).false),List.foldr_cons]
  rfl

theorem dual_min (hj : ∀ i ∈ S, j < i) :
    dualBlade a (insert j S) = dualBlade a S * dn (a j) := by
  rw [dualBlade,sort_insert _ (fun i hi => (hj i hi).le) (fun h => (hj j h).false),List.foldr_cons]
  rfl

omit [Fintype I] [LinearOrder I] in
theorem sgn_first (p : ℕ) [Fact p.Prime] (hj : ∀ i ∈ S, j < i) :
    sgn p S j = 1 := by
  rw [sgn,filter_eq_empty_iff.mpr (fun i hi => (hj i hi).not_gt),card_empty,pow_zero]

theorem blade_add (hj : j ∉ S) :
    up (a j) * blade a S = sgn p S j • blade a (insert j S) := by
  induction S using Finset.induction_on_min with
  | empty => simp [blade,sgn]
  | insert i S hi ih =>
    have hn := fun h => (hi i h).false
    have hne : i ≠ j := by rintro rfl; simp at hj
    rcases lt_or_gt_of_ne hne with h|h
    · have h' : ∀ k ∈ insert j S, i < k := fun k hk => (mem_insert.mp hk).elim
        (fun e => e.symm ▸ h) (hi k)
      rw [blade_min a hi,← mul_assoc,up_up,show -(up (a i) * up (a j)) * blade a S =
        -((up (a i) * up (a j)) * blade a S) by exact neg_mul (up (a i) * up (a j)) (blade a S),mul_assoc,ih (fun e => hj (mem_insert_of_mem e)),
        sgn_more p hn,ite_eq_left h,insert_comm,blade_min a h',mul_smul_comm,neg_one_mul]
      exact (neg_smul (sgn p S j) (up (a i) * blade a (insert j S))).symm
    · have h' : ∀ k ∈ insert i S, j < k := fun k hk => (mem_insert.mp hk).elim
        (fun e => e.symm ▸ h) (fun ht => h.trans (hi k ht))
      rw [sgn_first p h',one_smul,blade_min a h']

theorem blade_hit (hj : j ∈ S) : up (a j) * blade a S = 0 := by
  have h := blade_add a (notMem_erase j S)
  rw [insert_erase hj] at h
  have hn := congrArg (fun f => up (a j) * f) h
  change up (a j) * (up (a j) * _) = _ at hn
  rw [← mul_assoc,up_sq,zero_mul,mul_smul_comm] at hn
  have hz : sgn p (S.erase j) j ≠ 0 := norm_pos_iff.mp (by rw [sgn_norm];norm_num)
  exact (smul_eq_zero.mp hn.symm).resolve_left hz

theorem blade_short (ha : ∀ j ∈ S, ‖a j‖ ≤ 1) : short (blade a S) := by
  induction S using Finset.induction_on_min with
  | empty => simpa [blade] using (short.one (p:=p) (I:=I))
  | insert i S hi ih =>
    rw [blade_min a hi]
    exact (up_short (ha i (mem_insert_self ..))).mul (ih fun j hj => ha j (mem_insert_of_mem hj))

theorem dual_short (ha : ∀ j ∈ S, ‖a j‖ ≤ 1) : short (dualBlade a S) := by
  induction S using Finset.induction_on_min with
  | empty => simpa [dualBlade] using (short.one (p:=p) (I:=I))
  | insert i S hi ih =>
    rw [dual_min a hi]
    exact (ih fun j hj => ha j (mem_insert_of_mem hj)).mul (dn_short (ha i (mem_insert_self ..)))

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

variable {I : Type} [LinearOrder I]

variable [Fintype I]

variable {J : Type}

variable [LinearOrder J] (a b : J → Row p I)

def vacuum (p : ℕ) [Fact p.Prime] (I : Type) : Sheet p I :=
  Pi.single ∅ 1

def word (S : Finset J) := blade a S (vacuum p I)
def extract (S : Finset J) (x : Sheet p I) := dualBlade b S x ∅

variable {i j : J} {S T : Finset J}

theorem up_word (hj : j ∉ S) :
    up (a j) (word a S) = sgn p S j • word a (insert j S) :=
  DFunLike.congr_fun (blade_add a hj) _

theorem up_kill (hj : j ∈ S) : up (a j) (word a S) = 0 :=
  DFunLike.congr_fun (blade_hit a hj) _

theorem up_vac (u : Row p I) (x : Sheet p I) : up u x ∅ = 0 := by
  simp only [up,LinearMap.sum_apply,Finset.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  change u i * wedge p i x ∅ = 0
  simp [wedge_def]

theorem dn_vac (u : Row p I) : dn u (vacuum p I) = 0 := by
  rw [dn,LinearMap.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  have hv : cut p i (vacuum p I) = 0 := by
    funext S
    simp [cut_def,vacuum]
  change u i • cut p i (vacuum p I) = 0
  rw [hv,smul_zero]

theorem swap (u v : Row p I) (x : Sheet p I) :
    up u (dn v x) + dn v (up u x) = (u ⬝ᵥ v) • x :=
  DFunLike.congr_fun (up_dn u v) x

theorem dn_orth {v : Row p I} (h : ∀ j ∈ S, a j ⬝ᵥ v = 0) :
    dn v (word a S) = 0 := by
  induction S using Finset.induction_on_min with
  | empty => simpa [word,blade] using dn_vac v
  | insert j S hj ih =>
    have hz := swap (a j) v (word a S)
    rw [ih (fun k hk => h k (mem_insert_of_mem hk)),map_zero,zero_add,
      h j (mem_insert_self ..),zero_smul] at hz
    rw [word,blade_min a hj]
    exact hz

def paired (S T : Finset J) : Prop :=
  ∀ i ∈ S, ∀ j ∈ T, a i ⬝ᵥ b j = if i = j then 1 else 0

theorem dn_delete {v : Row p I} (hj : j ∈ S) (h : ∀ i ∈ S, a i ⬝ᵥ v = if i = j then 1 else 0) :
    dn v (word a S) = sgn p S j • word a (S.erase j) := by
  have hz : dn v (word a (S.erase j)) = 0 := dn_orth a fun i hi =>
    (h i (mem_erase.mp hi).2).trans (ite_eq_right (mem_erase.mp hi).1)
  have he := swap (a j) v (word a (S.erase j))
  rw [hz,map_zero,zero_add,h j hj,ite_eq_left rfl,one_smul,up_word a (notMem_erase j S),insert_erase hj,
    map_smul,sgn_erase] at he
  rw [← he,smul_smul,sgn_self,one_smul]

theorem extract_word (hh : paired a b S T) :
    extract b T (word a S) = if S = T then 1 else 0 := by
  induction T using Finset.induction_on_min generalizing S with
  | empty =>
    induction S using Finset.induction_on_min with
    | empty => simp [extract,dualBlade,word,blade,vacuum]
    | insert i S hi _ =>
      rw [extract,word,blade_min a hi,ite_eq_right (insert_ne_empty _ _)]
      simpa [dualBlade,word] using up_vac (a i) (word a S)
  | insert j T hj ih =>
    have hj' : j ∉ T := fun hj' => (hj j hj').false
    have he (i) (hi : i ∈ S) := hh i hi j (mem_insert_self ..)
    rw [extract,dual_min b hj,mul_apply_eq_comp]
    by_cases h : j ∈ S
    · have h' : paired a b (S.erase j) T := fun i hi k hk =>
        hh i (mem_erase.mp hi).2 k (mem_insert_of_mem hk)
      rw [dn_delete a h he,map_smul,Pi.smul_apply,smul_eq_mul]
      change sgn p S j * extract b T (word a (S.erase j)) = _
      rw [ih h']
      by_cases hs : S = insert j T
      · subst S
        rw [erase_insert hj',ite_eq_left rfl,ite_eq_left rfl,sgn_insert,sgn_first p hj,one_mul]
      · have ht : S.erase j ≠ T := fun h' => hs ((insert_erase h).symm.trans (by rw [h']))
        rw [ite_eq_right ht,ite_eq_right hs,mul_zero]
    · have ht : S ≠ insert j T := fun e => h (e.symm ▸ mem_insert_self ..)
      rw [dn_orth a (fun i hi => (he i hi).trans (ite_eq_right (ne_of_mem_of_not_mem hi h))),
        map_zero,Pi.zero_apply,ite_eq_right ht]

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

variable {I : Type} [LinearOrder I]

variable [Fintype I]

variable {J : Type}

variable [LinearOrder J] (a b : J → Row p I)

variable [Fintype J]

def assemble : Sheet p J →ₗ[ℂ_[p]] Sheet p I where
  toFun x := ∑ S, x S • word a S
  map_add' x y := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' t x := by simp [smul_sum,smul_smul]

def resolve : Sheet p I →ₗ[ℂ_[p]] Sheet p J where
  toFun x S := extract b S x
  map_add' x y := by funext S; simp [extract]
  map_smul' t x := by funext S; simp [extract]

theorem assemble_def (x : Sheet p J) : assemble a x = ∑ S, x S • word a S := rfl

omit [Fintype J] in
theorem resolve_def (x : Sheet p I) (S : Finset J) :
    resolve b x S = extract b S x := rfl

theorem assemble_single (S : Finset J) : assemble a (Pi.single S 1) = word a S := by
  rw [assemble_def,sum_eq_single S]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem dual_word (hp : paired a b univ univ) (x : Sheet p J) :
    resolve b (assemble a x) = x := by
  funext S
  have hh (T : Finset J) : paired a b T S := fun i _ j _ => hp i (mem_univ _) j (mem_univ _)
  simp only [assemble_def,resolve_def,extract,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change ∑ T, x T * extract b S (word a T) = _
  simp_rw [extract_word _ _ (hh _)]
  simp

theorem word_dual (hp : paired a b univ univ) (hd : Fintype.card J = Fintype.card I)
    (x : Sheet p I) : assemble a (resolve b x) = x := by
  have hi : Function.Injective (assemble a) :=
    Function.LeftInverse.injective (dual_word a b hp)
  have hf : Module.finrank ℂ_[p] (Sheet p J) = Module.finrank ℂ_[p] (Sheet p I) := by
    simp [Sheet,hd]
  obtain ⟨y,rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf).mp hi x
  rw [dual_word a b hp]

omit [Fintype J] in
theorem norm_word (ha : ∀ j, ‖a j‖ ≤ 1) (S : Finset J) : ‖word a S‖ ≤ 1 := by
  refine (blade_short a (S:=S) (fun j _ => ha j) _).trans ?_
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun U => ?_
  by_cases h : U = ∅ <;> simp [vacuum,h]

theorem resolve_bound (hb : ∀ j, ‖b j‖ ≤ 1) (x : Sheet p I) :
    ‖resolve b x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun S => ?_
  exact (norm_le_pi_norm _ ∅).trans (dual_short b (S:=S) (fun j _ => hb j) x)

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

variable {I : Type} [LinearOrder I]

variable [Fintype I]

variable {J : Type}

variable [LinearOrder J] (a b : J → Row p I)

def level (n : ℕ) (x : Sheet p I) := ∀ S : Finset I, S.card ≠ n → x S = 0

variable {x : Sheet p I} {n : ℕ}
omit [Fintype I] in
theorem wedge_level (hx : level n x) (i : I) : level (n+1) (wedge p i x) := by
  intro S hn
  rw [wedge_def]
  split
  next hi =>
    have h : 0 < S.card := card_pos.mpr ⟨i,hi⟩
    rw [hx _ (by rw [card_erase_of_mem hi];omega),mul_zero]
  next => rfl

theorem up_level (hx : level n x) (u : Row p I) : level (n+1) (up u x) := by
  intro S h
  rw [up,LinearMap.sum_apply,Finset.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  change u i * wedge p i x S = 0
  rw [wedge_level hx i S h,mul_zero]

theorem word_level (S : Finset J) : level S.card (word a S) := by
  induction S using Finset.induction_on_min with
  | empty =>
    intro T h
    have hh : T ≠ ∅ := by exact fun e => h (congrArg Finset.card e)
    simp [word,blade,vacuum,hh]
  | insert j S hj ih =>
    have hn := fun h => (hj j h).false
    rw [card_insert_of_notMem hn,word,blade_min a hj]
    exact up_level ih _

def upL : Row p I →ₗ[ℂ_[p]] Act p I where
  toFun := up
  map_add' u v := by simp only [up,Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' t u := by simp [up,smul_sum,smul_smul]

theorem up_span (S : Finset J) (u : Row p I) (h : u ∈ Submodule.span ℂ_[p] (a '' (S : Set J))) :
    up u (word a S) = 0 := by
  let f : Row p I →ₗ[ℂ_[p]] Sheet p I := (LinearMap.applyₗ (R:=ℂ_[p]) (word a S)).comp upL
  have hh : Submodule.span ℂ_[p] (a '' (S : Set J)) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact (LinearMap.mem_ker.mpr (up_kill a hj))
  exact LinearMap.mem_ker.mp (hh h)

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

variable {I : Type} [LinearOrder I]

variable [Fintype I]

variable {J : Type}

variable [LinearOrder J] (a b : J → Row p I)

variable [Fintype J]

omit [Fintype I] in
theorem wedge_single (p : ℕ) [Fact p.Prime] (i : I) (S : Finset I) :
    wedge p i (Pi.single S 1) =
      if i ∈ S then 0 else sgn p S i • Pi.single (insert i S) 1 := by
  funext T
  rw [wedge_def]
  by_cases hi : i ∈ S
  · have hn : T.erase i ≠ S := by rintro rfl; simp at hi
    simp [hi,hn]
  rw [ite_eq_right hi,Pi.smul_apply,smul_eq_mul]
  by_cases he : T = insert i S
  · subst T
    simp [erase_insert hi,sgn_insert]
  have hn : i ∈ T → T.erase i ≠ S :=
    fun ht he' => he ((insert_erase ht).symm.trans (by rw [he']))
  by_cases ht : i ∈ T
  · simp [ht,he,hn ht]
  · simp [ht,he]

omit [Fintype I] in
theorem cut_single (p : ℕ) [Fact p.Prime] (i : I) (S : Finset I) :
    cut p i (Pi.single S 1) =
      if i ∈ S then sgn p S i • Pi.single (S.erase i) 1 else 0 := by
  funext T
  rw [cut_def]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi,Pi.smul_apply,smul_eq_mul]
    by_cases he : T = S.erase i
    · subst T
      simp [insert_erase hi,sgn_erase]
    have hn : i ∉ T → insert i T ≠ S := fun ht e => he (by rw [← e,erase_insert ht])
    by_cases ht : i ∈ T
    · simp [ht,he]
    · simp [ht,he,hn ht]
  have hn : insert i T ≠ S := by rintro rfl; simp at hi
  simp [hi,hn]

theorem assemble_wedge (x : Sheet p J) (i : J) :
    assemble a (wedge p i x) = up (a i) (assemble a x) := by
  suffices (assemble a).comp (wedge p i) = (up (a i)).comp (assemble a) from
    DFunLike.congr_fun this x
  apply (Pi.basisFun ℂ_[p] (Finset J)).ext
  intro S
  rw [Pi.basisFun_apply,LinearMap.comp_apply,LinearMap.comp_apply,wedge_single,assemble_single]
  split
  next h => rw [up_kill a h,map_zero]
  next h => rw [map_smul,assemble_single,up_word a h]

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

namespace Family
variable {I : Type} [LinearOrder I] {A : Finset (Finset I)} {r : ℕ}

structure Pure (A : Finset (Finset I)) (r : ℕ) : Prop where
  bound : ∀ S ∈ A, S.card ≤ r
  full : ∀ S ∈ A, ∃ T ∈ A, S ⊆ T ∧ T.card = r
  inside : ∀ S ∈ A, ∀ T ∈ A, ∀ U, S ⊆ U → U ⊆ T → U ∈ A
  pairs : ∀ S ∈ A, ∀ T ∈ A, ∀ U ∈ A, S ⊆ U → T ⊆ U → S ∩ T ∈ A
  extend : ∀ S ∈ A, ∀ T ∈ A, T.card = r → ∃ U ∈ A, S ⊆ U ∧ U ⊆ S ∪ T ∧ U.card = r

variable {i : I}
def no (A : Finset (Finset I)) (i : I) := A.filter (i ∉ ·)
def yes (A : Finset (Finset I)) (i : I) := A.filter (i ∈ ·)

@[simp] theorem no_mem {S : Finset I} : S ∈ no A i ↔ S ∈ A ∧ i ∉ S := mem_filter
@[simp] theorem yes_mem {S : Finset I} : S ∈ yes A i ↔ S ∈ A ∧ i ∈ S := mem_filter

theorem Pure.off (h : Pure A r) (hi : ∃ T ∈ A, T.card = r ∧ i ∉ T) : Pure (no A i) r where
  bound S hs := h.bound S (no_mem.mp hs).1
  full S hs := by
    obtain ⟨hu,hv⟩ := no_mem.mp hs
    obtain ⟨T,hT,ht,hn⟩ := hi
    obtain ⟨U,hU,h1,h2,h3⟩ := h.extend S hu T hT ht
    exact ⟨U,no_mem.mpr ⟨hU,fun e => (mem_union.mp (h2 e)).elim hv hn⟩,h1,h3⟩
  inside S hs T ht U h1 h2 := no_mem.mpr
    ⟨h.inside S (no_mem.mp hs).1 T (no_mem.mp ht).1 U h1 h2,
      fun e => (no_mem.mp ht).2 (h2 e)⟩
  pairs S hs T ht U hu h1 h2 := no_mem.mpr
    ⟨h.pairs S (no_mem.mp hs).1 T (no_mem.mp ht).1 U (no_mem.mp hu).1 h1 h2,
      fun e => (no_mem.mp hs).2 (mem_inter.mp e).1⟩
  extend S hs T ht he := by
    obtain ⟨U,hU,h1,h2,h3⟩ := h.extend S (no_mem.mp hs).1 T (no_mem.mp ht).1 he
    exact ⟨U,no_mem.mpr ⟨hU,fun e => (mem_union.mp (h2 e)).elim (no_mem.mp hs).2
      (no_mem.mp ht).2⟩,h1,h2,h3⟩

theorem Pure.on (h : Pure A r) (i : I) : Pure (yes A i) r where
  bound S hs := h.bound S (yes_mem.mp hs).1
  full S hs := by
    obtain ⟨hu,hv⟩ := yes_mem.mp hs
    obtain ⟨T,hT,ht,hn⟩ := h.full S hu
    exact ⟨T,yes_mem.mpr ⟨hT,ht hv⟩,ht,hn⟩
  inside S hs T ht U h1 h2 := yes_mem.mpr
    ⟨h.inside S (yes_mem.mp hs).1 T (yes_mem.mp ht).1 U h1 h2,h1 (yes_mem.mp hs).2⟩
  pairs S hs T ht U hu h1 h2 := yes_mem.mpr
    ⟨h.pairs S (yes_mem.mp hs).1 T (yes_mem.mp ht).1 U (yes_mem.mp hu).1 h1 h2,
      mem_inter.mpr ⟨(yes_mem.mp hs).2,(yes_mem.mp ht).2⟩⟩
  extend S hs T ht he := by
    obtain ⟨U,hU,h1,h2,h3⟩ := h.extend S (yes_mem.mp hs).1 T (yes_mem.mp ht).1 he
    exact ⟨U,yes_mem.mpr ⟨hU,h1 (yes_mem.mp hs).2⟩,h1,h2,h3⟩

def toggles (A : Finset (Finset I)) (i : I) :=
  ∀ S ∈ A, insert i S ∈ A ∧ S.erase i ∈ A

theorem induction {P : Finset (Finset I) → Prop} (ha : Pure A r)
    (base : ∀ C, Pure C r → (∀ S ∈ C, S.card = r) → P C)
    (tog : ∀ C, Pure C r → ∀ i, toggles C i → P C)
    (step : ∀ C, Pure C r → ∀ i, P (no C i) → P (yes C i) → P C) : P A := by
  induction A using Finset.strongInductionOn with
  | _ C ih =>
    by_cases h : ∀ S ∈ C, S.card = r
    · exact base _ ha h
    push Not at h
    obtain ⟨S,hs,hn⟩ := h
    obtain ⟨T,ht,hst,hr⟩ := ha.full S hs
    obtain ⟨j,hj,hj'⟩ := (ssubset_iff_of_subset hst).mp
      (ssubset_of_subset_of_ne hst (by rintro rfl; contradiction))
    by_cases hz : ∃ V ∈ C, ∃ U ∈ C, U.card = r ∧ ¬ V ⊆ U
    · obtain ⟨V,hv,U,hu,hur,hnv⟩ := hz
      obtain ⟨i,hi,hi'⟩ := not_subset.mp hnv
      refine step _ ha i (ih _ ?_ (ha.off ⟨U,hu,hur,hi'⟩)) (ih _ ?_ (ha.on i))
      · exact filter_ssubset.mpr ⟨V,hv,not_not.mpr hi⟩
      · exact filter_ssubset.mpr ⟨U,hu,hi'⟩
    push Not at hz
    refine tog _ ha j ?_
    intro V hv
    obtain ⟨U,hu,hvu,hru⟩ := ha.full V hv
    have hju : j ∈ U := hz T ht U hu hru hj
    have hsu : S ⊆ U := hz S hs U hu hru
    have hh := ha.pairs S hs V hv U hu hsu hvu
    exact ⟨ha.inside V hv U hu _ (subset_insert ..) (insert_subset hju hvu),
      ha.inside _ hh V hv _ (fun _ h' => mem_erase.mpr
        ⟨ne_of_mem_of_not_mem (mem_inter.mp h').1 hj',(mem_inter.mp h').2⟩) (erase_subset ..)⟩

end Family

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

namespace Family
variable {I : Type} [LinearOrder I] {A : Finset (Finset I)} {r : ℕ}

variable {p : ℕ} [Fact p.Prime] [Fintype I] {x y : Sheet p I} {i : I}

def mask (p : ℕ) [Fact p.Prime] (A : Finset (Finset I)) : Act p I where
  toFun x S := if S ∈ A then x S else 0
  map_add' x y := by funext S; by_cases h : S ∈ A <;> simp [h]
  map_smul' a x := by funext S; by_cases h : S ∈ A <;> simp [h]

def lies (A : Finset (Finset I)) (x : Sheet p I) := ∀ S, S ∉ A → x S = 0

def seen (A : Finset (Finset I)) (x : Sheet p I) :=
  ∀ S ∈ A, ∀ T, T ⊆ S → T ∉ A → x T = 0

def edge (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] [LinearOrder I] : Act p I :=
  up (fun _ => (1:ℂ_[p]))

omit [Fintype I] in
theorem mask_def (A : Finset (Finset I)) (x : Sheet p I) (S : Finset I) :
    mask p A x S = if S ∈ A then x S else 0 := rfl

omit [Fintype I] in
theorem lies_mask (A : Finset (Finset I)) (x : Sheet p I) : lies A (mask p A x) :=
  fun _ h => ite_eq_right h

omit [Fintype I] in
theorem lies.eq (h : lies A x) : mask p A x = x := by
  funext S
  by_cases hs : S ∈ A
  · rw [mask_def,ite_eq_left hs]
  · rw [mask_def,ite_eq_right hs,h S hs]

omit [Fintype I] [LinearOrder I] in
theorem lies.seen (h : lies A x) : seen A x := fun _ _ _ _ e => h _ e

omit [Fintype I] [LinearOrder I] in
theorem seen.sub (h : seen A x) (g : seen A y) : seen A (x-y) := by
  intro S hs T ht hn
  rw [Pi.sub_apply,h S hs T ht hn,g S hs T ht hn,sub_zero]

omit [Fintype I] [LinearOrder I] in
theorem lies.weaken {B : Finset (Finset I)} (h : lies B x) (hs : B ⊆ A) :
    lies A x := fun _ hn => h _ (fun he => hn (hs he))

omit [Fintype I] [LinearOrder I] in
theorem lies.add (h : lies A x) (g : lies A y) : lies A (x+y) := by
  intro S hs
  rw [Pi.add_apply,h S hs,g S hs,add_zero]

omit [Fintype I] [LinearOrder I] in
theorem lies.sub (h : lies A x) (g : lies A y) : lies A (x-y) := by
  intro S hs
  rw [Pi.sub_apply,h S hs,g S hs,sub_zero]

theorem mask_short (p : ℕ) [Fact p.Prime] (A : Finset (Finset I)) : short (mask p A) := by
  intro x
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun S => ?_
  rw [mask_def]
  split
  · exact norm_le_pi_norm _ _
  · simp

theorem edge_short (p : ℕ) [Fact p.Prime] (I : Type) [LinearOrder I] [Fintype I] :
    short (edge p I) := up_short ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => norm_one.le)

theorem edge_twice (x : Sheet p I) : edge p I (edge p I x) = 0 :=
  DFunLike.congr_fun (up_sq (I:=I) (fun _ => (1:ℂ_[p]))) x

theorem edge_def (x : Sheet p I) (S : Finset I) :
    edge p I x S = ∑ i, if i ∈ S then sgn p S i * x (S.erase i) else 0 := by
  rw [edge,up,LinearMap.sum_apply,Finset.sum_apply]
  exact sum_congr rfl fun i _ => by rw [one_smul,wedge_def]

theorem seen.edge_in (h : seen A x) (hc : Pure A r) : seen A (edge p I x) := by
  intro S hs T ht hn
  rw [edge_def]
  refine sum_eq_zero fun i _ => ?_
  rw [h S hs _ (Subset.trans (erase_subset i T) ht)
    (fun e => hn (hc.inside _ e _ hs T (erase_subset ..) ht)),mul_zero,ite_self]

theorem seen.restrict (h : seen A x) {B : Finset (Finset I)} (hB : B ⊆ A) :
    mask p B (edge p I x) = mask p B (edge p I (mask p A x)) := by
  funext S
  rw [mask_def,mask_def]
  split
  next hs =>
    rw [edge_def,edge_def]
    refine sum_congr rfl fun i _ => ?_
    rw [mask_def]
    by_cases e : S.erase i ∈ A
    · rw [ite_eq_left e]
    · rw [ite_eq_right e,h S (hB hs) _ (erase_subset ..) e]
  next => rfl

end Family

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

namespace Family
variable {I : Type} [LinearOrder I] {A : Finset (Finset I)} {r : ℕ}

variable {p : ℕ} [Fact p.Prime] [Fintype I] {x y : Sheet p I} {i : I}

theorem top_edge (h : Pure A r) (hx : level r x) : mask p A (edge p I x) = 0 := by
  funext S
  rw [mask_def]
  split
  next hs => exact up_level hx (fun _ => (1:ℂ_[p])) S (by have := h.bound S hs;omega)
  next => rfl

omit [Fintype I] in
theorem mask_split (A : Finset (Finset I)) (i : I) (x : Sheet p I) :
    mask p A x = mask p (no A i) x + mask p (yes A i) x := by
  funext S
  by_cases hi : i ∈ S <;> simp [mask_def,hi]

omit [Fintype I] in
theorem mask_part {A B : Finset (Finset I)} (h : B ⊆ A) (x : Sheet p I) :
    mask p B (mask p A x) = mask p B x := by
  funext S
  by_cases hs : S ∈ B
  · simp [mask_def,hs,h hs]
  · simp [mask_def,hs]

omit [Fintype I] in
theorem mask_vanish (hx : lies (yes A i) x) : mask p (no A i) x = 0 := by
  funext S
  rw [mask_def]
  split
  next hs => exact hx S (fun e => (no_mem.mp hs).2 (yes_mem.mp e).2)
  next => rfl

theorem mask_vanish_edge (hx : lies (yes A i) x) : mask p (no A i) (edge p I x) = 0 := by
  funext S
  rw [mask_def]
  split
  next hs =>
    rw [edge_def]
    refine sum_eq_zero fun j _ => ?_
    have hi : S.erase j ∉ yes A i := fun e =>
      (no_mem.mp hs).2 (mem_erase.mp (yes_mem.mp e).2).2
    rw [hx _ hi,mul_zero,ite_self]
  next => rfl

omit [Fintype I] [LinearOrder I] in
theorem level_plus (h : level r x) (g : level r y) : level r (x+y) := by
  intro S hs
  rw [Pi.add_apply,h S hs,g S hs,add_zero]

omit [Fintype I] in
theorem seen.cut_in (h : lies A x) (ht : toggles A i) : lies A (cut p i x) := by
  intro S hs
  rw [cut_def]
  split
  next => rfl
  next hi =>
    rw [h (insert i S) (fun e => hs (by simpa [erase_insert hi] using (ht _ e).2)),mul_zero]

theorem cut_edge (x : Sheet p I) (i : I) :
    edge p I (cut p i x) + cut p i (edge p I x) = x := by
  have he : edge p I * cut p i + cut p i * edge p I = 1 := by
    simp only [edge,up,one_smul,sum_mul,mul_sum,← sum_add_distrib,wc]
    simp
  exact DFunLike.congr_fun he x

omit [Fintype I] in
theorem mask_cut (h : toggles A i) (x : Sheet p I) :
    mask p A (cut p i (mask p A x)) = mask p A (cut p i x) := by
  funext S
  rw [mask_def,mask_def]
  split
  next hs =>
    rw [cut_def,cut_def,mask_def,ite_eq_left (h _ hs).1]
  next => rfl

end Family

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

namespace Family
variable {I : Type} [LinearOrder I] {A : Finset (Finset I)} {r : ℕ}

variable {p : ℕ} [Fact p.Prime] [Fintype I] {x y : Sheet p I} {i : I}

variable {H K : Act p I}

def carry (H : Act p I) : Act p I := 1 - edge p I * H - H * edge p I
def append (H K : Act p I) : Act p I := H + K - K * edge p I * H

theorem carry_def (H : Act p I) (x : Sheet p I) :
    carry H x = x - edge p I (H x) - H (edge p I x) := rfl

theorem append_def (H K : Act p I) (x : Sheet p I) :
    append H K x = H x + K x - K (edge p I (H x)) := rfl

structure Support (A : Finset (Finset I)) (H : Act p I) : Prop where
  norm : short H
  fromA : ∀ x, H (mask p A x) = H x
  intoA : ∀ x, lies A (H x)

structure Contract (A : Finset (Finset I)) (r : ℕ) (H : Act p I) : Prop extends Support A H where
  out : ∀ x, lies A x → level r (mask p A (carry H x))
  final : ∀ x, lies A x → H (carry H x) = 0

theorem Contract.trivial (hp : ∀ S ∈ A, S.card = r) :
    Contract A r (0 : Act p I) where
  norm := fun _ => by simp
  fromA := fun _ => rfl
  intoA := fun _ _ _ => rfl
  out := fun _ _ S h => ite_eq_right (fun hs => h (hp S hs))
  final := fun _ _ => rfl

theorem Contract.toggle (ht : toggles A i) : Contract A r (mask p A * cut p i) := by
  have h0 (x : Sheet p I) (hx : lies A x) :
      mask p A (carry (mask p A * cut p i) x) = 0 := by
    rw [carry_def,mul_apply_eq_comp,(seen.cut_in hx ht).eq,mul_apply_eq_comp,
      map_sub,map_sub,(lies_mask _ _).eq,← sub_add_eq_sub_sub,← map_add,cut_edge,sub_self]
  exact
    { norm := (mask_short p _).mul (cut_short p _)
      fromA := mask_cut ht
      intoA := fun _ => lies_mask _ _
      out := fun x hx => by rw [h0 x hx]; exact fun _ _ => rfl
      final := fun x hx => by
        rw [mul_apply_eq_comp,← mask_cut ht,h0 x hx,map_zero,map_zero] }

theorem Support.right_zero (h : Support (no A i) H) (k : Support (yes A i) K)
    (x : Sheet p I) : K (H x) = 0 := by
  have he : mask p (yes A i) (H x) = 0 := by
    funext S
    rw [mask_def]
    split
    next hs => exact h.intoA x _ (fun e => (no_mem.mp e).2 (yes_mem.mp hs).2)
    next => rfl
  rw [← k.fromA,he,map_zero]

theorem Support.carry_append (h : Support (no A i) H) (k : Support (yes A i) K)
    (x : Sheet p I) : carry (append H K) x = carry K (carry H x) := by
  simp only [carry_def,append_def,map_sub,map_add,edge_twice,h.right_zero k,map_zero]
  abel

theorem Support.carry_seen {B : Finset (Finset I)} (h : Support B H)
    (hs : B ⊆ A) (hc : Pure A r) (hx : seen A x) : seen A (carry H x) := by
  rw [carry_def]
  exact (hx.sub (((h.intoA x).weaken hs).seen.edge_in hc)).sub (((h.intoA _).weaken hs).seen)

omit [LinearOrder I] in
theorem sheet_sub (x y : Sheet p I) : ‖x-y‖ ≤ max ‖x‖ ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).mpr fun S => ?_
  rw [Pi.sub_apply]
  exact (norm_sub_le_max_padicComplex _ _).trans
    (max_le_max (norm_le_pi_norm _ _) (norm_le_pi_norm _ _))

omit [LinearOrder I] in
theorem sheet_add (x y : Sheet p I) : ‖x+y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa using sheet_sub x (-y)

theorem Support.select {A B : Finset (Finset I)} (h : Support B H) (hs : B ⊆ A)
    (x : Sheet p I) : H (mask p A x) = H x := by
  rw [← h.fromA,mask_part hs,h.fromA]

theorem Support.join (h : Support (no A i) H) (k : Support (yes A i) K) :
    Support A (append H K) where
  norm := by
    intro x
    rw [append_def]
    exact (sheet_sub _ _).trans (max_le
      ((sheet_add _ _).trans (max_le (h.norm _) (k.norm _)))
      ((k.norm _).trans ((edge_short p I _).trans (h.norm _))))
  fromA := by
    intro x
    rw [append_def,append_def,h.select (filter_subset _ _),k.select (filter_subset _ _)]
  intoA := by
    intro x
    rw [append_def]
    exact (((h.intoA x).weaken (filter_subset _ _)).add
      ((k.intoA x).weaken (filter_subset _ _))).sub ((k.intoA _).weaken (filter_subset _ _))

theorem Support.keep (k : Support (yes A i) K) (y : Sheet p I) :
    mask p (no A i) (carry K y) = mask p (no A i) y := by
  rw [carry_def,map_sub,map_sub,mask_vanish_edge (k.intoA y),mask_vanish (k.intoA _),
    sub_zero,sub_zero]

theorem Support.proceed (k : Support (yes A i) K) (hc : Pure A r)
    (hy : seen A y) (ht : level r (mask p (no A i) y)) :
    mask p (yes A i) (carry K y) = mask p (yes A i) (carry K (mask p (yes A i) y)) := by
  have he : K (edge p I y) = K (edge p I (mask p (yes A i) y)) := by
    rw [← k.fromA,hy.restrict (show yes A i ⊆ A from filter_subset _ _),
      mask_split A i y,map_add,map_add,top_edge (hc.on i) ht,zero_add,k.fromA]
  rw [carry_def,carry_def,k.fromA,he,map_sub,map_sub,map_sub,map_sub,mask_part (Subset.refl _)]

theorem Contract.combine (h : Contract (no A i) r H) (k : Contract (yes A i) r K)
    (hc : Pure A r) : Contract A r (append H K) := by
  have h0 (x : Sheet p I) (hx : lies A x) :
      mask p (no A i) (carry H x) = mask p (no A i) (carry H (mask p (no A i) x)) := by
    have he : seen (no A i) x := by
      intro S hs T ht hn
      exact hx _ fun e => hn (no_mem.mpr ⟨e,fun hh => (no_mem.mp hs).2 (ht hh)⟩)
    have hd : H (edge p I x) = H (edge p I (mask p (no A i) x)) := by
      rw [← h.fromA,he.restrict (Subset.refl _),h.fromA]
    rw [carry_def,carry_def,h.fromA,hd,map_sub,map_sub,map_sub,map_sub,mask_part (Subset.refl _)]
  have h1 (x : Sheet p I) (hx : lies A x) :
      level r (mask p (no A i) (carry H x)) := by
    rw [h0 x hx]
    exact h.out _ (lies_mask _ _)
  have h2 (x : Sheet p I) (hx : lies A x) := k.proceed hc
    (h.carry_seen (filter_subset _ _) hc hx.seen) (h1 x hx)
  refine ⟨h.join k.toSupport, ?_, ?_⟩
  · intro x hx
    rw [h.carry_append k.toSupport,mask_split A i,k.keep,h2 x hx]
    exact level_plus (h1 x hx) (k.out _ (lies_mask _ _))
  · intro x hx
    have hz : H (carry K (carry H x)) = 0 := by
      rw [← h.fromA,k.keep,h0 x hx,h.fromA,h.final _ (lies_mask _ _)]
    have hz' : K (carry K (carry H x)) = 0 := by
      rw [← k.fromA,h2 x hx,k.fromA,k.final _ (lies_mask _ _)]
    rw [h.carry_append k.toSupport,append_def,hz,hz',map_zero,map_zero,add_zero,sub_zero]

theorem contract (p : ℕ) [Fact p.Prime] (ha : Pure A r) :
    ∃ H : Act p I, Contract A r H := by
  refine induction (P:=fun C => ∃ H : Act p I, Contract C r H) ha
    (fun _ _ h => ⟨_,Contract.trivial h⟩) (fun _ _ _ h => ⟨_,Contract.toggle h⟩) ?_
  · intro C hc i h k
    obtain ⟨H,h⟩ := h
    obtain ⟨K,k⟩ := k
    exact ⟨_,h.combine k hc⟩

end Family

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

namespace Family
variable {I : Type} [LinearOrder I] {A : Finset (Finset I)} {r : ℕ}

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {v : I → V} {b : V} {S T U : Finset I}

open Module

def flat (K : Type) [Field K] [Module K V] (v : I → V) (S : Finset I) :=
  Submodule.span K (v '' (S : Set I))

omit [FiniteDimensional K V] [LinearOrder I] in
theorem mono (K : Type) [Field K] [Module K V] (v : I → V) (h : S ⊆ T) :
    flat K v S ≤ flat K v T :=
  Submodule.span_mono (Set.image_mono h)

omit [FiniteDimensional K V] [LinearOrder I] in
theorem rank_eq (h : LinearIndepOn K v (S : Set I)) :
    finrank K (flat K v S) = S.card := by
  rw [flat,Set.image_eq_range,finrank_span_eq_card h]
  simp

omit [LinearOrder I] in
theorem maximal (h : LinearIndepOn K v (S : Set I)) (hc : S.card = finrank K V) :
    flat K v S = ⊤ :=
  Submodule.eq_of_le_of_finrank_eq le_top (by rw [rank_eq h,hc,finrank_top])

theorem meet (h : LinearIndepOn K v (U : Set I)) (hs : S ⊆ U) (ht : T ⊆ U) :
    flat K v (S ∩ T) = flat K v S ⊓ flat K v T := by
  apply Submodule.eq_of_le_of_finrank_eq (le_inf (mono K v inter_subset_left)
    (mono K v inter_subset_right))
  have h1 : flat K v (S ∪ T) = flat K v S ⊔ flat K v T := by
    rw [flat,coe_union,Set.image_union,Submodule.span_union]; rfl
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (flat K v S) (flat K v T)
  have hu : LinearIndepOn K v (↑(S ∪ T) : Set I) := h.mono (union_subset hs ht)
  have hi : LinearIndepOn K v (↑(S ∩ T) : Set I) := h.mono (Subset.trans inter_subset_left hs)
  rw [rank_eq hi]
  rw [← h1,rank_eq hu,rank_eq (S:=S) (h.mono hs),rank_eq (S:=T) (h.mono ht)] at h2
  have := card_union_add_card_inter S T
  omega

variable [Fintype I]

def resonant (K : Type) [Field K] [Module K V] (v : I → V) (b : V) : Finset (Finset I) :=
  univ.filter fun S => LinearIndepOn K v (S : Set I) ∧ b ∈ flat K v S

omit [LinearOrder I] [FiniteDimensional K V] in
@[simp] theorem res_mem : S ∈ resonant K v b ↔
    LinearIndepOn K v (S : Set I) ∧ b ∈ flat K v S := by simp [resonant]

omit [LinearOrder I] [FiniteDimensional K V] in
theorem expand_to (hs : S ∈ resonant K v b) (ht : S ⊆ T) (hf : flat K v T = ⊤) :
    ∃ U ∈ resonant K v b, S ⊆ U ∧ U ⊆ T ∧ U.card = finrank K V := by
  obtain ⟨h,hu⟩ := res_mem.mp hs
  have ht' : (S : Set I) ⊆ T := ht
  let C := h.extend ht'
  let U := C.toFinset
  have he : (U : Set I) = C := Set.coe_toFinset C
  have h1 : S ⊆ U := by
    rw [← coe_subset,he]
    exact h.subset_extend ht'
  have h2 : U ⊆ T := by rw [← coe_subset,he]; exact h.extend_subset ht'
  have h3 : LinearIndepOn K v (U : Set I) := he.symm ▸ h.linearIndepOn_extend ht'
  refine ⟨U,res_mem.mpr ⟨h3,mono K v h1 hu⟩,h1,h2,?_⟩
  have he' : flat K v U = ⊤ := by
    rw [flat,he,h.span_image_extend_eq_span_image ht']
    exact hf
  rw [← rank_eq h3,he',finrank_top]

theorem pure (v : I → V) (b : V) (hv : Submodule.span K (Set.range v) = ⊤) :
    Pure (resonant K v b) (finrank K V) where
  bound S hs := by
    rw [← rank_eq (res_mem.mp hs).1]
    exact Submodule.finrank_le _
  full S hs := by
    have hu : flat K v univ = ⊤ := by rw [flat,coe_univ,Set.image_univ,hv]
    obtain ⟨U,hU,h1,_,h3⟩ := expand_to hs (subset_univ _) hu
    exact ⟨U,hU,h1,h3⟩
  inside S hs T ht U h1 h2 :=
    res_mem.mpr ⟨(res_mem.mp ht).1.mono h2,mono K v h1 (res_mem.mp hs).2⟩
  pairs S hs T ht U hu h1 h2 := by
    have h := (res_mem.mp hu).1
    apply res_mem.mpr
    refine ⟨h.mono (Subset.trans inter_subset_left h1),?_⟩
    rw [meet h h1 h2]
    exact ⟨(res_mem.mp hs).2,(res_mem.mp ht).2⟩
  extend S hs T ht he := expand_to hs subset_union_left
    (top_unique ((maximal (res_mem.mp ht).1 he).symm.le.trans (mono K v subset_union_right)))

end Family

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

namespace Family
variable {I : Type} [LinearOrder I] {A : Finset (Finset I)} {r : ℕ}

variable {p : ℕ} [Fact p.Prime] [Fintype I] {x y : Sheet p I} {i : I}

variable {H K : Act p I}

def project (A : Finset (Finset I)) (H : Act p I) := mask p A * carry H * mask p A

theorem project_apply (A : Finset (Finset I)) (H : Act p I) (x : Sheet p I) :
    project A H x = mask p A (carry H (mask p A x)) := rfl

theorem carry_short (h : short H) : short (carry H) := by
  intro x
  rw [carry_def]
  exact (sheet_sub _ _).trans (max_le
    ((sheet_sub _ _).trans (max_le le_rfl ((edge_short p I _).trans (h _))))
    ((h _).trans (edge_short p I _)))

theorem Contract.project_short (h : Contract A r H) : short (project A H) :=
  ((mask_short p _).mul (carry_short h.norm)).mul (mask_short p _)

theorem Contract.project_out (h : Contract A r H) (x : Sheet p I) : level r (project A H x) :=
  h.out _ (lies_mask _ _)

theorem Contract.project_kill (h : Contract A r H) (x : Sheet p I) : H (project A H x) = 0 := by
  rw [project_apply,h.fromA,h.final _ (lies_mask _ _)]

theorem Contract.project_is_id (h : Contract A r H) (ha : Pure A r)
    (x : Sheet p I) : project A H (project A H x) = project A H x := by
  have hx : lies A (project A H x) := lies_mask _ _
  have hz : H (edge p I (project A H x)) = 0 := by
    rw [← h.fromA,top_edge ha (h.project_out x),map_zero]
  rw [project_apply,hx.eq,carry_def,h.project_kill,hz,map_zero,sub_zero,sub_zero,hx.eq]

theorem Contract.identity (h : Contract A r H) (hx : lies A x) :
    mask p A (edge p I (H x)) + H (edge p I x) + project A H x = x := by
  rw [project_apply,hx.eq,carry_def,map_sub,map_sub,hx.eq,(h.intoA _).eq]
  abel

theorem Contract.project_closed (h : Contract A r H) (ha : Pure A r)
    (hx : lies A x) : project A H (edge p I x) = 0 := by
  have h1 := hx.seen.edge_in ha
  have h2 := h1.restrict (Subset.refl _)
  rw [edge_twice,map_zero] at h2
  have h4 := ((h.intoA x).seen.edge_in ha).restrict (Subset.refl _)
  rw [edge_twice,map_zero] at h4
  have hd : mask p A (edge p I (H (edge p I x))) = mask p A (edge p I x) := by
    have h' := congrArg (fun y => mask p A (edge p I y)) (h.identity hx)
    simp only [map_add,← h4,top_edge ha (h.project_out x),zero_add,add_zero] at h'
    exact h'
  have hh : H (edge p I (mask p A (edge p I x))) = 0 := by
    rw [← h.fromA,← h2,map_zero]
  rw [project_apply,carry_def,hh,sub_zero,h.fromA,map_sub,mask_part (Subset.refl _),hd,sub_self]

def topSlots (A : Finset (Finset I)) (r : ℕ) := A.filter (fun S => S.card = r)

omit [LinearOrder I] in
theorem top_count (A : Finset (Finset I)) (r : ℕ) :
    (topSlots A r).card ≤ (Fintype.card I).choose r := by
  rw [← card_univ,← card_powersetCard]
  apply card_le_card
  intro S hs
  exact mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hs).2⟩

end Family

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

namespace Family
variable {I : Type} [LinearOrder I] {A : Finset (Finset I)} {r : ℕ}

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {v : I → V} {b : V} {S T U : Finset I}

open Module

variable [Fintype I] {p : ℕ} [Fact p.Prime]

theorem active (p : ℕ) [Fact p.Prime] (v : I → V) (b : V)
    (hv : Submodule.span K (Set.range v) = ⊤) :
    let A := resonant K v b
    let r := finrank K V
    ∃ H P : Act p I, Support A H ∧ Support A P ∧
      (∀ x, lies (topSlots A r) (P x)) ∧
      (∀ x, H (P x) = 0) ∧
      (∀ x, P (P x) = P x) ∧
      (∀ x, lies A x → mask p A (edge p I (H x)) + H (edge p I x) + P x = x) ∧
      (∀ x, lies A x → P (edge p I x) = 0) ∧
      (topSlots A r).card ≤ (Fintype.card I).choose r := by
  let A := resonant K v b
  let r := finrank K V
  have h : Pure A r := pure v b hv
  obtain ⟨H,hh⟩ := contract p h
  refine ⟨H,project A H,hh.toSupport,⟨hh.project_short,?_,?_⟩,?_,
    hh.project_kill,hh.project_is_id h,fun _ => hh.identity,fun _ => hh.project_closed h,
    top_count A r⟩
  · intro x
    rw [project_apply,mask_part (Subset.refl _)]
    rfl
  · intro x
    rw [project_apply]
    exact lies_mask _ _
  · intro x S hs
    by_cases he : S ∈ A
    · exact hh.project_out x S (fun hc => hs (mem_filter.mpr ⟨he,hc⟩))
    · rw [project_apply,mask_def,ite_eq_right he]

end Family

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

abbrev Vec (p : ℕ) [Fact p.Prime] (X : Type) := X →₀ ℂ_[p]
abbrev Lin (p : ℕ) [Fact p.Prime] (X Y : Type) := Vec p X →ₗ[ℂ_[p]] Vec p Y
abbrev Op (p : ℕ) [Fact p.Prime] (X : Type) := Module.End ℂ_[p] (Vec p X)

def ket (p : ℕ) [Fact p.Prime] (x : X) : Vec p X := Finsupp.single x 1

def build (k : X → Vec p Y) : Lin p X Y := Finsupp.linearCombination ℂ_[p] k

@[simp] theorem build_ket (k : X → Vec p Y) (x : X) :
    build k (ket p x) = k x := by rw [build,ket,Finsupp.linearCombination_single,one_smul]

theorem ket_at [DecidableEq X] (x y : X) :
    ket p x y = if x = y then 1 else 0 := Finsupp.single_apply

theorem ket_ne {x y : X} (h : x ≠ y) : ket p x y = 0 := Finsupp.single_eq_of_ne (Ne.symm h)

theorem expansion (x : Vec p X) : x = ∑ i ∈ x.support, x i • ket p i := by
  simpa only [ket,Finsupp.smul_single,smul_eq_mul,mul_one,Finsupp.sum] using
    (Finsupp.sum_single x).symm

theorem test {M : Type} [AddCommMonoid M] [Module ℂ_[p] M]
    {A B : Vec p X →ₗ[ℂ_[p]] M} (h : ∀ i, A (ket p i) = B (ket p i)) : A = B := by
  apply LinearMap.ext
  intro x
  rw [expansion x,map_sum,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,map_smul,h]

theorem on_each {M : Type} [AddCommMonoid M] [Module ℂ_[p] M]
    (A : Vec p X →ₗ[ℂ_[p]] M) (x : Vec p X) :
    A x = ∑ i ∈ x.support, x i • A (ket p i) := by
  conv_lhs => rw [expansion x,map_sum]
  exact sum_congr rfl fun i _ => map_smul _ _ _

def change (p : ℕ) [Fact p.Prime] (f : X → Y) : Lin p X Y := build (fun x => ket p (f x))

@[simp] theorem change_ket (f : X → Y) (x : X) : change p f (ket p x) = ket p (f x) :=
  build_ket _ _

end TgfqtLongProof.Polar.Box
end

section

open Finset Filter Dwork
open scoped Classical
noncomputable section
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

variable {w : X → PosReal} {v : Y → PosReal} {u : Z → PosReal}
    {x y : Vec p X} {a b c : ℝ}

structure Room (w : X → PosReal) (x : Vec p X) (a : ℝ) : Prop where
  pos : 0 ≤ a
  entry : ∀ i, ‖x i‖ * (w i).1 ≤ a

namespace Room

theorem mono (h : Room w x a) (he : a ≤ b) : Room w x b :=
  ⟨h.pos.trans he,fun i => (h.entry i).trans he⟩

theorem zero (ha : 0 ≤ a) : Room w (0 : Vec p X) a :=
  ⟨ha,fun _ => by simpa using ha⟩

theorem basis (p : ℕ) [Fact p.Prime] (w : X → PosReal) (i : X) :
    Room w (ket p i) (w i).1 := by
  refine ⟨(w i).2.le,fun j => ?_⟩
  by_cases h : i = j
  · subst j; simp [ket]
  · rw [ket_ne h,norm_zero,zero_mul];exact (w i).2.le

theorem add (hx : Room w x a) (hy : Room w y a) : Room w (x+y) a := by
  refine ⟨hx.pos,fun i => ?_⟩
  rw [Finsupp.add_apply]
  refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max ..) (w i).2.le).trans ?_
  rw [max_mul_of_nonneg _ _ (w i).2.le]
  exact max_le (hx.entry i) (hy.entry i)

theorem neg (hx : Room w x a) : Room w (-x) a :=
  ⟨hx.pos,fun i => by simpa using hx.entry i⟩

theorem sub (hx : Room w x a) (hy : Room w y a) : Room w (x-y) a := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem smul (hx : Room w x a) (t : ℂ_[p]) : Room w (t • x) (‖t‖*a) := by
  refine ⟨mul_nonneg (norm_nonneg _) hx.pos,fun i => ?_⟩
  rw [Finsupp.smul_apply,smul_eq_mul,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hx.entry i) (norm_nonneg _)

theorem sum (s : Finset J) (f : J → Vec p X) (ha : 0 ≤ a)
    (hf : ∀ i ∈ s, Room w (f i) a) : Room w (∑ i ∈ s, f i) a := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero ha
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (hf i (mem_insert_self ..)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem after {f : Lin p X Y} (hx : Room w x a) (hc : 0 ≤ c)
    (h : ∀ i ∈ x.support, Room v (f (ket p i)) (c*(w i).1)) :
    Room v (f x) (c*a) := by
  rw [on_each f x]
  refine Room.sum _ _ (mul_nonneg hc hx.pos) fun i hi => ?_
  apply ((h i hi).smul (x i)).mono
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hx.entry i) hc

end Room

end TgfqtLongProof.Polar.Box

end

end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

variable {w : X → PosReal} {v : Y → PosReal} {u : Z → PosReal}
    {x y : Vec p X} {a b c : ℝ}

structure Cost (w : X → PosReal) (v : Y → PosReal) (f : Lin p X Y) (a : ℝ) : Prop where
  pos : 0 ≤ a
  col : ∀ i, Room v (f (ket p i)) (a*(w i).1)

namespace Cost

variable {f g : Lin p X Y} {k : Lin p Y Z}

theorem act (h : Cost w v f a) (hx : Room w x b) : Room v (f x) (a*b) :=
  hx.after h.pos (fun i _ => h.col i)

theorem comp (h : Cost v u k b) (hf : Cost w v f a) : Cost w u (k.comp f) (b*a) :=
  ⟨mul_nonneg h.pos hf.pos,fun i => by rw [mul_assoc]; exact h.act (hf.col i)⟩

theorem mul {F G : Op p X} (h : Cost w w F b) (g : Cost w w G a) : Cost w w (F*G) (b*a) :=
  h.comp g

theorem mono (h : Cost w v f a) (hle : a ≤ b) : Cost w v f b :=
  ⟨h.pos.trans hle,fun i => (h.col i).mono (mul_le_mul_of_nonneg_right hle (w i).2.le)⟩

theorem one (p : ℕ) [Fact p.Prime] (w : X → PosReal) : Cost w w (1 : Op p X) 1 :=
  ⟨zero_le_one,fun i => by rw [one_mul]; exact Room.basis _ _ _⟩

theorem zero (ha : 0 ≤ a) : Cost w v (0 : Lin p X Y) a :=
  ⟨ha,fun i => Room.zero (mul_nonneg ha (w i).2.le)⟩

theorem add (h : Cost w v f a) (h' : Cost w v g a) : Cost w v (f+g) a :=
  ⟨h.pos,fun i => (h.col i).add (h'.col i)⟩

theorem sub (h : Cost w v f a) (h' : Cost w v g a) : Cost w v (f-g) a :=
  ⟨h.pos,fun i => (h.col i).sub (h'.col i)⟩

theorem smul (h : Cost w v f a) (t : ℂ_[p]) : Cost w v (t • f) (‖t‖*a) :=
  ⟨mul_nonneg (norm_nonneg _) h.pos,fun i => by rw [mul_assoc];exact (h.col i).smul _⟩

theorem sum (s : Finset J) (f : J → Lin p X Y) (ha : 0 ≤ a)
    (hf : ∀ i ∈ s, Cost w v (f i) a) : Cost w v (∑ i ∈ s, f i) a := by
  refine ⟨ha, fun i => ?_⟩
  rw [LinearMap.sum_apply]
  exact Room.sum _ _ (mul_nonneg ha (w i).2.le) fun j hj => (hf j hj).col _

theorem mk_build {F : X → Vec p Y} (ha : 0 ≤ a)
    (hf : ∀ i, Room v (F i) (a*(w i).1)) : Cost w v (build F) a :=
  ⟨ha,fun i => by rw [build_ket];exact hf i⟩

theorem rename (p : ℕ) [Fact p.Prime] (f : X → Y) (ha : 0 ≤ a)
    (h : ∀ i, (v (f i)).1 ≤ a * (w i).1) : Cost w v (change p f) a :=
  mk_build ha fun i => (Room.basis _ _ _).mono (h i)

theorem pow {F : Op p X} (h : Cost w w F a) (n : ℕ) : Cost w w (F^n) (a^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact one ..
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

end Cost

def unitWt (X : Type) (_ : X) := PosReal.one

end TgfqtLongProof.Polar.Box
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

def dual (F G : Op p X) := ∀ i j, F (ket p i) j = G (ket p j) i

theorem eq_entry {F G : Op p X} (h : ∀ i j, F (ket p i) j = G (ket p i) j) : F = G :=
  test fun i => Finsupp.ext (h i)

namespace dual
variable {F G H K : Op p X}

theorem uniq (h : dual F G) (h' : dual F K) : G = K :=
  eq_entry fun i j => (h j i).symm.trans (h' j i)

theorem add (hf : dual F G) (hg : dual H K) : dual (F+H) (G+K) := by
  intro i j
  change F (ket p i) j + H (ket p i) j = G (ket p j) i + K (ket p j) i
  rw [hf i j,hg i j]

theorem neg (hf : dual F G) : dual (-F) (-G) := by
  intro i j
  change -F (ket p i) j = -G (ket p j) i
  rw [hf i j]

theorem mul (hf : dual F G) (hg : dual H K) : dual (F*H) (K*G) := by
  intro i j
  rw [mul_apply_eq_comp,mul_apply_eq_comp,on_each F,on_each K,Finsupp.finsetSum_apply,
    Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply,smul_eq_mul]
  simp_rw [hf _ j,← hg i]
  rw [← sum_subset (inter_subset_left (s₂:=(G (ket p j)).support)) (by
    intro x hx hh
    rw [Finsupp.notMem_support_iff.mp (fun h => hh (mem_inter.mpr ⟨hx,h⟩)),mul_zero])]
  rw [← sum_subset (inter_subset_right (s₁:=(H (ket p i)).support) (s₂:=(G (ket p j)).support)) (by
    intro x hx hh
    rw [Finsupp.notMem_support_iff.mp (fun h => hh (mem_inter.mpr ⟨h,hx⟩)),mul_zero])]
  exact sum_congr rfl fun _ _ => mul_comm _ _

end dual

def trim (p : ℕ) [Fact p.Prime] (m : ℕ) : Op p ℕ :=
  build fun i => if i < m then ket p i else 0

theorem trim_ket (p : ℕ) [Fact p.Prime] (m i : ℕ) :
    trim p m (ket p i) = if i < m then ket p i else 0 := build_ket ..

theorem trim_eval (m : ℕ) (x : Vec p ℕ) (j : ℕ) :
    trim p m x j = if j < m then x j else 0 := by
  rw [on_each, Finsupp.finsetSum_apply]
  rw [sum_eq_single j]
  · rw [Finsupp.smul_apply,smul_eq_mul,trim_ket]
    split <;> simp [ket]
  · intro i _ hi
    rw [Finsupp.smul_apply,trim_ket]
    split <;> simp [ket,hi]
  · intro h
    rw [Finsupp.notMem_support_iff.mp h,zero_smul]; rfl

theorem trim_dual (p : ℕ) [Fact p.Prime] (m : ℕ) : dual (trim p m) (trim p m) := by
  intro i j
  by_cases h : i = j
  · rw [h]
  · rw [trim_eval,trim_eval,ket_ne h,ket_ne (Ne.symm h),ite_self,ite_self]

theorem trim_cost (p : ℕ) [Fact p.Prime] (w : ℕ → PosReal) (m : ℕ) :
    Cost w w (trim p m) 1 := by
  refine Cost.mk_build zero_le_one (fun i => ?_)
  split
  · rw [one_mul]; exact Room.basis ..
  · rw [one_mul]; exact Room.zero (w i).2.le

end TgfqtLongProof.Polar.Box
end

section

open Finset Filter Dwork
open scoped Classical
noncomputable section
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

variable {N M L i j : ℕ}

def band (m n : ℕ) (A : ℕ → ℕ → ℂ_[p]) : Op p ℕ :=
  build fun i => if i < m then ∑ j ∈ range n, A i j • ket p j else 0

theorem band_at (m n : ℕ) (A : ℕ → ℕ → ℂ_[p]) (i j : ℕ) :
    band m n A (ket p i) j = if i < m ∧ j < n then A i j else 0 := by
  rw [band,build_ket]
  by_cases hi : i < m
  · rw [ite_eq_left hi,Finsupp.finsetSum_apply]
    simp only [Finsupp.smul_apply,smul_eq_mul,ket_at,mul_ite,mul_one,mul_zero,sum_ite_eq',
      mem_range,hi,true_and]
  · simp [hi]

theorem band_dual (m n : ℕ) (A : ℕ → ℕ → ℂ_[p]) :
    dual (band m n A) (band n m (fun i j => A j i)) := by
  intro i j
  simp only [band_at,and_comm]

theorem band_cost {A : ℕ → ℕ → ℂ_[p]} {w : ℕ → PosReal} {a : ℝ} (ha : 0 ≤ a)
    (hc : ∀ i < M, ∀ j < N, ‖A i j‖ * (w j).1 ≤ a * (w i).1) :
    Cost w w (band M N A) a := by
  refine ⟨ha,fun i => ⟨mul_nonneg ha (w i).2.le,fun j => ?_⟩⟩
  rw [band_at]
  split
  next h => exact hc i h.1 j h.2
  next => rw [norm_zero,zero_mul]; exact mul_nonneg ha (w i).2.le

def Between (m n : ℕ) (A : Op p ℕ) := trim p n * A = A ∧ A * trim p m = A

theorem band_between (m n : ℕ) (A : ℕ → ℕ → ℂ_[p]) :
    Between m n (band m n A) := by
  constructor
  · apply eq_entry
    intro i j
    rw [mul_apply_eq_comp,trim_eval,band_at]
    by_cases hj : j < n <;> simp [hj]
  · apply eq_entry
    intro i j
    rw [mul_apply_eq_comp,trim_ket]
    split
    next => rfl
    next hi => simp [band_at,hi]

theorem trim_sq (p : ℕ) [Fact p.Prime] (m : ℕ) : trim p m * trim p m = trim p m := by
  apply test
  intro i
  rw [mul_apply_eq_comp,trim_ket]
  split
  next hi => rw [trim_ket,ite_eq_left hi]
  next => rw [map_zero]

namespace Between

variable {A B : Op p ℕ}

theorem compose (ha : Between M N A) (hb : Between N L B) : Between M L (B*A) :=
  ⟨by rw [← mul_assoc,hb.1],by rw [mul_assoc,ha.2]⟩

theorem finish (h : Between M N A) (x : Vec p ℕ) (hj : ¬j < N) : A x j = 0 := by
  have he := DFunLike.congr_fun h.1 x
  rw [mul_apply_eq_comp] at he
  rw [← he,trim_eval,ite_eq_right hj]

theorem start (h : Between M N A) (hi : ¬i < M) : A (ket p i) = 0 := by
  have he := DFunLike.congr_fun h.2 (ket p i)
  rw [mul_apply_eq_comp,trim_ket,ite_eq_right hi,map_zero] at he
  exact he.symm

theorem corner (ha : Between M N A) (hb : Between M N B)
    (hh : ∀ i < M, ∀ j < N, A (ket p i) j = B (ket p i) j) : A = B := by
  apply eq_entry
  intro i j
  by_cases hi : i < M
  · by_cases hj : j < N
    · exact hh _ hi _ hj
    · rw [ha.finish _ hj,hb.finish _ hj]
  · rw [ha.start hi,hb.start hi]

end Between

end TgfqtLongProof.Polar.Box

end

end
