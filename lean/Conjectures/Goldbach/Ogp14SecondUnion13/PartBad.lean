import Conjectures.Goldbach.Ogp14FirstUnion13.Part9Model
import Conjectures.Goldbach.Ogp14SecondUnion13.Part4Reduction

open OAI.NumberTheory.Transcendence Arith Local
open Artin DivisionAux WeierstrassCurve SixFields.Bad IsLocalRing
open scoped Classical
noncomputable section

-- Adapted from Ogp14FirstUnion13.PartBad at 25b08373e.
-- The two bad primes here have nonsplit nodes over the prime field.
-- We choose a tangent in the algebraically closed residue field.
namespace SecondUnion.Small
namespace NodalCore

variable {p : ℕ} [Fact p.Prime]

lemma odd_root (A : WeierstrassCurve (k p)) (x : k p)
    (h2 : A.Ψ₂Sq.eval x = 0) (h3 : A.Ψ₃.eval x = 0)
    (n : ℤ) (hn : 3 ≤ n) (ho : Odd n) : (A.preΨ n).eval x = 0 := by
  suffices ∀ j : ℕ, ∀ m : ℤ, m ≤ j → 3 ≤ m → Odd m → (A.preΨ m).eval x = 0 from
    this n.toNat n (by omega) hn ho
  intro j
  induction j with
  | zero => intro m h1 h2; omega
  | succ j ih =>
    rintro _ h1 h3' ⟨m,rfl⟩
    by_cases e : 2*m+1 = 3
    · rw [e,preΨ_three]; exact h3
    rw [preΨ_odd]
    by_cases he : Even m
    · have he' := ih (m+1) (by omega) (by omega) (by simpa using he)
      simp [he,h2,he']
    · have he' := ih m (by omega) (by have hm : m ≠ 2 := fun h => he (h.symm ▸ even_two); omega) (Int.not_even_iff_odd.mp he)
      simp [he,h2,he']

lemma change_node (r t : k p)
    (hu : 12*r ≠ 0) (hr : 3*r^2 - 1387 = 0) (ht : 1 + 2*t = 0)
    (he : r^3 - 1387*r + 68046 - t - t^2 = 0) :
    ∃ C : VariableChange (k p), C • W.baseChange (k p) = node (k p) := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (3*r) (by decide : 0 < 2)
  have hn : 2*s ≠ 0 := by
    intro h
    apply hu
    linear_combination 2*s*h - 4*hs
  let C : VariableChange (k p) := ⟨Units.mk0 _ hn,r,s,t⟩
  refine ⟨C, ?_⟩
  rw [variableChange_def]
  ext <;> simp only [C,W,baseChange,WeierstrassCurve.map,node,Units.val_inv_eq_inv_val,
    Units.val_mk0,map_zero,map_one,map_neg,map_ofNat,mul_zero,zero_add,add_zero,sub_zero]
  · exact inv_mul_cancel₀ hn
  · apply mul_eq_zero_of_right; linear_combination -hs
  · apply mul_eq_zero_of_right; exact ht
  · apply mul_eq_zero_of_right; linear_combination hr - s*ht
  · apply mul_eq_zero_of_right; linear_combination he

lemma smooth_of_node (l : Nat.Primes) (hl : p ≠ l.val)
    (h : ∃ C : VariableChange (k p), C • W.baseChange (k p) = node (k p)) :
    Residual (W.baseChange (k p)) l.val := by
  obtain ⟨C,hc⟩ := h
  let A := W.baseChange (k p)
  have hr : Residual (C • A) l.val := by unfold A; rw [hc]; exact residual_node l hl
  obtain ⟨x,y,hxy,ht⟩ := hr
  let e := Affine.Point.addEquivVariableChange A C
  let T := e (.some x y hxy)
  have ht' : l.val • T = 0 := by
    unfold T
    rw [← map_nsmul,zsmul_fromAffine_eq_zero_iff.mp
      ((eval_ΨSq_eq_zero_iff_zsmul_eq_zero _ hxy _).mp ht),map_zero]
  have hne : T ≠ 0 := (map_ne_zero_iff e e.injective).mpr (Affine.Point.some_ne_zero hxy)
  generalize T = t at ht' hne
  cases t with
  | zero => exact (hne rfl).elim
  | some x y hxy =>
    exact ⟨x,y,hxy,(eval_ΨSq_eq_zero_iff_zsmul_eq_zero _ hxy _).mpr
      (zsmul_fromAffine_eq_zero_iff.mpr ht')⟩

lemma close (x : O p) (a : ℕ) (hr : residue _ x = (a : k p))
    (hu : ∀ s ∈ inertia p, s (x : K p) = x) :
    ∃ u : O p, x = a + p*u := by
  have he : (x:K p) - a ∈ unram p := by
    apply (mem_unram p).mpr
    intro s hs
    rw [map_sub,map_natCast,hu s hs]
  have hb : ‖(x:K p) - a‖ < 1 := by
    have h : residue (O p) (x - ↑a) = 0 := by rw [map_sub,hr,map_natCast,sub_self]
    exact residue_eq_zero_iff_norm.mp h
  have hh := norm_le_zpow_of_mem_unram he (-1) (by simpa using hb)
  have hn : (p : K p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have ht : ‖((x : K p) - a) / p‖ ≤ 1 := by
    rw [norm_div,div_le_one (norm_pos_iff.mpr hn),norm_p p]
    simpa using hh
  refine ⟨⟨_,ht⟩,Subtype.ext ?_⟩
  change (x : K p) = ↑(↑a : O p) + ↑(↑p : O p) * (((x : K p) - a) / p)
  simp only [SubringClass.coe_natCast,mul_div_cancel₀ _ hn,add_sub_cancel]


lemma of_obstruction (r t : k p)
    (hroot : ∀ n : ℤ, 3 ≤ n → Odd n → ((W.baseChange (k p)).preΨ n).eval r = 0)
    (heq : r^3 - 1387*r + 68046 - t - t^2 = 0)
    (obs : ∀ x y : O p, (W.baseChange (O p)).toAffine.Equation x y →
      residue _ x = r → residue _ y = t →
      (∀ s ∈ inertia p, s (x : K p) = x ∧ s (y : K p) = y) → False)
    (l : Nat.Primes) (hl : p ≠ l.val) (ho : 2 < l.val) :
    ∃ x y : K p, ∃ h : (W.baseChange (K p)).toAffine.Nonsingular x y,
      l.val • Affine.Point.some _ _ h = 0 ∧
      ¬ ∀ s ∈ inertia p, s x = x ∧ s y = y := by
  let A := W.baseChange (O p)
  have hu : IsUnit ((l.val : ℤ) : O p) := by
    rw [Int.cast_natCast]
    exact unit_cast fun h => hl ((Nat.prime_dvd_prime_iff_eq Fact.out l.property).mp h)
  have hr : ((A.ΨSq l.val).map (residue (O p))).eval r = 0 := by
    rw [← map_ΨSq,show A.map (residue (O p)) = W.baseChange (k p) from base_twice _, ΨSq,
      Polynomial.eval_mul, Polynomial.eval_pow, hroot _ (by omega)
        (by exact_mod_cast l.property.odd_of_ne_two ho.ne'),zero_pow (by decide : 2 ≠ 0),zero_mul]
  obtain ⟨x,hx,hx'⟩ := lift_root (p := p) (by rw [leadingCoeff_ΨSq _ hu.ne_zero]; exact hu.pow 2) _ hr
  obtain ⟨y,he,hy⟩ := lift_y A x t (by
    rw [hx',Affine.equation_iff]
    simp [A,baseChange,W,WeierstrassCurve.map,toAffine,map_ofNat]
    linear_combination -heq)
  let : (Artin.Rational W).IsElliptic := curve_elliptic
  have : (W.baseChange (K p)).IsElliptic := DivisionAux.elliptic
  have ht : (W.baseChange (K p)).toAffine.Nonsingular x y := by
    apply Affine.equation_iff_nonsingular.mp
    have h := he.map (algebraMap (O p) (K p))
    rw [Affine.map,toAffine,show A.map _ = W.baseChange (K p) from base_twice _] at h
    exact h
  refine ⟨x,y,ht,?_,obs x y he hx' hy⟩
  apply zsmul_fromAffine_eq_zero_iff.mp
  apply (eval_ΨSq_eq_zero_iff_zsmul_eq_zero _ ht _).mp
  have h := congrArg (algebraMap (O p) (K p)) hx
  rw [map_zero,← Polynomial.eval_map_apply,← map_ΨSq,show A.map _ = W.baseChange (K p) from base_twice _] at h
  exact h

end NodalCore

namespace Nodal

variable {p : ℕ} [Fact p.Prime] (hp : p = 3527)
include hp

lemma char_eq : (3527 : k p) = 0 := by
  simpa [hp] using (CharP.cast_eq_zero (k p) p)

lemma singular_root (n : ℤ) (hn : 3 ≤ n) (ho : Odd n) :
    ((W.baseChange (k p)).preΨ n).eval 1791 = 0 := by
  let A := W.baseChange (k p)
  have h := char_eq hp
  have h2 : A.Ψ₂Sq.eval 1791 = 0 := by
    simp [A,Ψ₂Sq,b₂,b₄,b₆,baseChange,W,WeierstrassCurve.map]
    linear_combination 6512663 * h
  have h3 : A.Ψ₃.eval 1791 = 0 := by
    simp [A,Ψ₃,b₂,b₄,b₆,b₈,baseChange,W,WeierstrassCurve.map]
    linear_combination 8744660731 * h
  exact NodalCore.odd_root A _ h2 h3 n hn ho

lemma equation : (1791 : k p)^3 - 1387*1791 + 68046 - 1763 - 1763^2 = 0 := by
  linear_combination 1627284 * char_eq hp

lemma smooth (l : Nat.Primes) (hl : p ≠ l.val) : Residual (W.baseChange (k p)) l.val := by
  refine NodalCore.smooth_of_node l hl (NodalCore.change_node 1791 1763 ?_ ?_ ?_ (equation hp))
  · have hu : ¬p ∣ 21492 := by rw [hp]; decide
    have hn : (21492 : k p) ≠ 0 := by
      simpa using (mt (CharP.cast_eq_zero_iff (k p) p 21492).mp hu)
    norm_num
    exact hn
  · linear_combination 2728 * char_eq hp
  · linear_combination char_eq hp

omit hp in
lemma close (x : O p) (a : ℕ) (hr : residue _ x = (a : k p))
    (hu : ∀ s ∈ inertia p, s (x : K p) = x) :
    ∃ u : O p, x = a + p*u := by
  exact NodalCore.close x a hr hu

lemma obstruction (x y : O p) (he : (W.baseChange (O p)).toAffine.Equation x y)
    (hx : residue _ x = 1791) (hy : residue _ y = 1763)
    (hu : ∀ s ∈ inertia p, s (x : K p) = x ∧ s (y : K p) = y) : False := by
  obtain ⟨u,hu'⟩ := close x 1791 (by simpa using hx) fun s hs => (hu s hs).1
  obtain ⟨v,hv'⟩ := close y 1763 (by simpa using hy) fun s hs => (hu s hs).2
  rw [Affine.equation_iff,hu',hv'] at he
  simp only [baseChange,W,WeierstrassCurve.map,toAffine,map_zero,map_one,map_neg,map_ofNat,
    zero_mul,one_mul,add_zero] at he
  have hp' : (p : O p) = 3527 := by simpa using congrArg (Nat.cast : ℕ → O p) hp
  rw [hp'] at he
  norm_num at he
  have hn : (3527 : O p) ≠ 0 := by norm_num
  have hz : (1627284 : O p) + 3527 *
      (2728*u + 5373*u^2 + 3527*u^3 - v - v^2) = 0 := by
    apply mul_left_cancel₀ hn
    linear_combination -he
  have hc := congrArg (residue (O p)) hz
  rw [map_add,map_mul,map_ofNat,map_ofNat,char_eq hp,zero_mul,add_zero] at hc
  have hd : ¬p ∣ 1627284 := by rw [hp]; decide
  exact hd ((CharP.cast_eq_zero_iff (k p) p _).mp (by simpa using hc))

lemma ramified (l : Nat.Primes) (hl : p ≠ l.val) (ho : 2 < l.val) :
    ∃ x y : K p, ∃ h : (W.baseChange (K p)).toAffine.Nonsingular x y,
      l.val • Affine.Point.some _ _ h = 0 ∧
      ¬ ∀ s ∈ inertia p, s x = x ∧ s y = y := by
  exact NodalCore.of_obstruction 1791 1763 (singular_root hp) (equation hp) (obstruction hp) l hl ho

end Nodal

namespace NodalOther

variable {p : ℕ} [Fact p.Prime] (hp : p = 518717629)
include hp

lemma char_eq : (518717629 : k p) = 0 := by
  simpa [hp] using (CharP.cast_eq_zero (k p) p)

lemma singular_root (n : ℤ) (hn : 3 ≤ n) (ho : Odd n) :
    ((W.baseChange (k p)).preΨ n).eval 111494445 = 0 := by
  let A := W.baseChange (k p)
  have h := char_eq hp
  have h2 : A.Ψ₂Sq.eval 111494445 = 0 := by
    simp [A,Ψ₂Sq,b₂,b₄,b₆,baseChange,W,WeierstrassCurve.map]
    linear_combination 10687808737461925 * h
  have h3 : A.Ψ₃.eval 111494445 = 0 := by
    simp [A,Ψ₃,b₂,b₄,b₆,b₈,baseChange,W,WeierstrassCurve.map]
    linear_combination 893723477587001309601539 * h
  exact NodalCore.odd_root A _ h2 h3 n hn ho

lemma equation : (111494445 : k p)^3 - 1387*111494445 + 68046 - 259358814 - 259358814^2 = 0 := by
  linear_combination 2671952054686074 * char_eq hp

lemma smooth (l : Nat.Primes) (hl : p ≠ l.val) : Residual (W.baseChange (k p)) l.val := by
  refine NodalCore.smooth_of_node l hl (NodalCore.change_node 111494445 259358814 ?_ ?_ ?_ (equation hp))
  · have hu : ¬p ∣ 1337933340 := by rw [hp]; decide
    have hn : (1337933340 : k p) ≠ 0 := by
      simpa using (mt (CharP.cast_eq_zero_iff (k p) p 1337933340).mp hu)
    norm_num
    exact hn
  · linear_combination 71894672 * char_eq hp
  · linear_combination char_eq hp

omit hp in
lemma close (x : O p) (a : ℕ) (hr : residue _ x = (a : k p))
    (hu : ∀ s ∈ inertia p, s (x : K p) = x) :
    ∃ u : O p, x = a + p*u := by
  exact NodalCore.close x a hr hu

lemma obstruction (x y : O p) (he : (W.baseChange (O p)).toAffine.Equation x y)
    (hx : residue _ x = 111494445) (hy : residue _ y = 259358814)
    (hu : ∀ s ∈ inertia p, s (x : K p) = x ∧ s (y : K p) = y) : False := by
  obtain ⟨u,hu'⟩ := close x 111494445 (by simpa using hx) fun s hs => (hu s hs).1
  obtain ⟨v,hv'⟩ := close y 259358814 (by simpa using hy) fun s hs => (hu s hs).2
  rw [Affine.equation_iff,hu',hv'] at he
  simp only [baseChange,W,WeierstrassCurve.map,toAffine,map_zero,map_one,map_neg,map_ofNat,
    zero_mul,one_mul,add_zero] at he
  have hp' : (p : O p) = 518717629 := by simpa using congrArg (Nat.cast : ℕ → O p) hp
  rw [hp'] at he
  norm_num at he
  have hn : (518717629 : O p) ≠ 0 := by norm_num
  have hz : (2671952054686074 : O p) + 518717629 *
      (71894672*u + 334483335*u^2 + 518717629*u^3 - v - v^2) = 0 := by
    apply mul_left_cancel₀ hn
    linear_combination -he
  have hc := congrArg (residue (O p)) hz
  rw [map_add,map_mul,map_ofNat,map_ofNat,char_eq hp,zero_mul,add_zero] at hc
  have hd : ¬p ∣ 2671952054686074 := by rw [hp]; decide
  exact hd ((CharP.cast_eq_zero_iff (k p) p _).mp (by simpa using hc))

lemma ramified (l : Nat.Primes) (hl : p ≠ l.val) (ho : 2 < l.val) :
    ∃ x y : K p, ∃ h : (W.baseChange (K p)).toAffine.Nonsingular x y,
      l.val • Affine.Point.some _ _ h = 0 ∧
      ¬ ∀ s ∈ inertia p, s x = x ∧ s y = y := by
  exact NodalCore.of_obstruction 111494445 259358814 (singular_root hp) (equation hp) (obstruction hp) l hl ho

end NodalOther

end SecondUnion.Small
end
