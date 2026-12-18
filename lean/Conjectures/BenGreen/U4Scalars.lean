import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped ComplexConjugate
namespace ScalarAverage
noncomputable section
variable {p n : ℕ} [Fact p.Prime]

abbrev V (p n : ℕ) := Fin n → ZMod p

def chi (z x : V p n) : ℂ := ZMod.stdAddChar (∑ i, z i * x i)
lemma chi_norm (z x : V p n) : ‖chi z x‖ = 1 := by
  simp [chi,ZMod.stdAddChar_apply]
lemma chi_plus (z x y : V p n) : chi z (x+y) = chi z x * chi z y := by
  simp only [chi,Pi.add_apply,mul_add,sum_add_distrib,AddChar.map_add_eq_mul]
lemma chi_sub (z x y : V p n) : chi z (x-y) = chi z x * conj (chi z y) := by
  rw [← Complex.inv_eq_conj (chi_norm z y)]
  simp only [chi,Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_inv]
lemma chi_scalar (c : ZMod p) (z x : V p n) : chi z (c • x) = chi (c • z) x := by
  unfold chi
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul]
  ring
lemma orth (x : V p n) :
    (∑ z, chi z x) = if x = 0 then (p:ℂ)^n else 0 := by
  split
  · subst x
    simp [chi,AddChar.map_zero_eq_one,ZMod.card]
  · rename_i hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    let u : V p n := Pi.single i 1
    have hu : chi u x ≠ 1 := by
      unfold chi
      rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one]
      apply ZMod.injective_stdAddChar.ne
      simpa [u,Pi.single_apply,ite_mul] using hi
    have he : (∑ z, chi z x) * chi u x = ∑ z, chi z x := by
      rw [sum_mul,← Equiv.sum_comp (Equiv.addRight u) (fun z => chi z x)]
      exact sum_congr rfl fun z _ => by
        change chi z x * chi u x = chi (z+u) x
        simp only [chi,Pi.add_apply,add_mul,sum_add_distrib,AddChar.map_add_eq_mul]
    exact (mul_eq_zero.mp (by rw [mul_sub,mul_one,he,sub_self] :
      (∑ z, chi z x) * (chi u x-1) = 0)).resolve_right (sub_ne_zero.mpr hu)

def power (D : Finset (V p n)) (z : V p n) : ℝ := ‖∑ x ∈ D, chi z x‖^2

lemma power_zero (D : Finset (V p n)) : power D 0 = (D.card:ℝ)^2 := by
  simp [power,chi,AddChar.map_zero_eq_one]

lemma power_eq (D : Finset (V p n)) (z : V p n) :
    (power D z : ℂ) = ∑ t ∈ D ×ˢ D, chi z (t.1 - t.2) := by
  rw [power,Complex.ofReal_pow,← Complex.mul_conj',map_sum,sum_product]
  simp only [chi_sub]
  rw [sum_mul]
  simp only [mul_sum]

lemma parseval (D : Finset (V p n)) :
    (∑ z, power D z) = (p:ℝ)^n * D.card := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,power_eq,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast]
  rw [sum_comm,sum_product]
  simp only [orth,sub_eq_zero,sum_ite_eq]
  rw [sum_congr rfl (fun x hx => ite_eq_left hx),sum_const,nsmul_eq_mul,mul_comm]

def tail (D : Finset (V p n)) (c : ZMod p) :=
  ∑ z ∈ univ.erase (0:V p n), power D z * power D (c • z)

lemma choose_scale (hp : 5 ≤ p) (D : Finset (V p n)) (hd : D.Nonempty)
    (h : 2 * (((D.card:ℝ)/(p:ℝ)^n)⁻¹ - 1)^2 ≤ (p:ℝ) - 1) :
    ∃ c : ZMod p, c ≠ 0 ∧ tail D c ≤ (D.card:ℝ)^4/2 := by
  let S := univ.erase (0:V p n)
  let T := univ.erase (0:ZMod p)
  have hn (z) : 0 ≤ power D z := sq_nonneg _
  have hu (z : V p n) (hz : z ∈ S) : (∑ c ∈ T, power D (c • z)) ≤ ∑ y ∈ S, power D y := by
    have hz' : z ≠ 0 := (mem_erase.mp hz).1
    have hi : Function.Injective (fun c : ZMod p => c • z) := smul_left_injective _ hz'
    rw [← sum_image hi.injOn]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => hn y)
    rintro y hy
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
    exact mem_erase.mpr ⟨smul_ne_zero (mem_erase.mp hc).1 hz',mem_univ _⟩
  have ht : (∑ c ∈ T, tail D c) ≤ (∑ z ∈ S, power D z)^2 := by
    unfold tail
    rw [sum_comm,sq,sum_mul]
    refine sum_le_sum fun z hz => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hu z hz) (hn z)
  have hs : (∑ z ∈ S, power D z) = (p:ℝ)^n * D.card - (D.card:ℝ)^2 := by
    rw [← parseval,← power_zero]
    exact eq_sub_of_add_eq (sum_erase_add _ _ (mem_univ _))
  have hc : (T.card:ℝ) = (p:ℝ)-1 := by
    unfold T
    rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card,Nat.cast_sub (by omega),Nat.cast_one]
  have hD : 0 < (D.card:ℝ) := by exact_mod_cast card_pos.mpr hd
  have hint : ((p:ℝ)^n * D.card - (D.card:ℝ)^2)^2 ≤ (T.card:ℝ)*((D.card:ℝ)^4/2) := by
    rw [hc]
    rw [inv_div] at h
    field_simp at h
    linarith [mul_le_mul_of_nonneg_right h (sq_nonneg (D.card:ℝ))]
  rw [hs] at ht
  by_contra! hb
  have he : T.Nonempty := ⟨1,mem_erase.mpr ⟨one_ne_zero,mem_univ _⟩⟩
  have hl := sum_lt_sum_of_nonempty he (fun c hc => hb c (mem_erase.mp hc).1)
  rw [sum_const,nsmul_eq_mul] at hl
  exact hl.not_ge (ht.trans hint)

def pairs (D : Finset (V p n)) (c : ZMod p) (v : V p n) :=
  ((D ×ˢ D) ×ˢ (D ×ˢ D)).filter fun t =>
    t.1.1 - t.1.2 + c • (t.2.1 - t.2.2) = v

lemma inversion (D : Finset (V p n)) (c : ZMod p) (v : V p n) :
    ∑ z, (power D z : ℂ) * power D (c • z) * conj (chi z v) =
      (((p:ℝ)^n * (pairs D c v).card:ℝ):ℂ) := by
  let A := D ×ˢ D
  let X := A ×ˢ A
  let g (t : (V p n × V p n) × (V p n × V p n)) :=
    t.1.1 - t.1.2 + c • (t.2.1 - t.2.2)
  calc
    _ = ∑ z, ∑ t ∈ X, chi z (g t - v) := by
      refine sum_congr rfl fun z _ => ?_
      rw [power_eq,power_eq]
      unfold X A
      conv => rhs; rw [sum_product]
      have he (a b : V p n) : chi z (a+c • b-v) = chi z a * chi (c • z) b * conj (chi z v) := by
        rw [chi_sub,chi_plus,chi_scalar]
      simp only [g,he]
      rw [sum_mul,sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum,sum_mul]
    _ = _ := by
      rw [sum_comm]
      simp only [orth,sub_eq_zero]
      rw [← sum_filter,sum_const,nsmul_eq_mul,Complex.ofReal_mul,Complex.ofReal_pow,
        Complex.ofReal_natCast,Complex.ofReal_natCast,mul_comm]
      rfl

lemma enough (D : Finset (V p n)) (c : ZMod p) (v : V p n)
    (hc : tail D c ≤ (D.card:ℝ)^4/2) :
    (D.card:ℝ)^4 / 2 ≤ (p:ℝ)^n * (pairs D c v).card := by
  let f := fun z : V p n => (power D z : ℂ) * power D (c • z) * conj (chi z v)
  have hn : ‖∑ z ∈ univ.erase 0, f z‖ ≤ tail D c := by
    apply le_trans (norm_sum_le _ _)
    apply le_of_eq
    refine sum_congr rfl fun z _ => ?_
    simp only [f,norm_mul,RCLike.norm_conj,chi_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ power D z from sq_nonneg _),
      abs_of_nonneg (show 0 ≤ power D (c • z) from sq_nonneg _)]
  have h0 : f 0 = ((D.card:ℂ)^4) := by
    simp [f,power_zero,chi,AddChar.map_zero_eq_one]
    ring
  have ht : ∑ z, f z = (((p:ℝ)^n * (pairs D c v).card:ℝ):ℂ) := inversion D c v
  rw [← add_sum_erase _ _ (mem_univ 0),h0] at ht
  have hl := (abs_le.mp (Complex.abs_re_le_norm (∑ z ∈ univ.erase 0, f z))).1
  have hh := congrArg Complex.re ht
  rw [Complex.add_re,← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.ofReal_re,
    Complex.ofReal_re] at hh
  linarith

lemma count_le (D : Finset (V p n)) (c : ZMod p) (v : V p n) :
    (pairs D c v).card ≤ (univ.filter fun x : Fin 4 → V p n =>
      (∀ i, x i ∈ D) ∧ x 0 - x 1 + c • (x 2 - x 3) = v).card := by
  let g := fun t : (V p n × V p n) × (V p n × V p n) => ![t.1.1,t.1.2,t.2.1,t.2.2]
  apply card_le_card_of_injOn g
  · intro t ht
    change t ∈ pairs D c v at ht
    simp only [pairs,mem_filter,mem_product] at ht
    refine mem_filter.mpr ⟨mem_univ _,?_,ht.2⟩
    intro i
    fin_cases i
    · exact ht.1.1.1
    · exact ht.1.1.2
    · exact ht.1.2.1
    · exact ht.1.2.2
  · intro x _ y _ h
    exact Prod.ext (Prod.ext (congrFun h 0) (congrFun h 1)) (Prod.ext (congrFun h 2) (congrFun h 3))
end
end ScalarAverage
open ScalarAverage

theorem Conjectures.BenGreen.U4Scalars : (
by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ n : ℕ,
    let V := Fin n → ZMod p
    let N := (p : ℝ)^n
    ∀ D : Finset V, D.Nonempty →
    let η := (D.card : ℝ) / N
    2 * (η⁻¹ - 1)^2 ≤ (p : ℝ) - 1 →
    ∃ c : ZMod p, c ≠ 0 ∧ ∀ v : V,
    let ok := fun x : Fin 4 → V => (∀ i, x i ∈ D) ∧ x 0 - x 1 + c • (x 2 - x 3) = v
    η^4 * N^3 / 2 ≤ ((Finset.univ.filter ok).card : ℝ)) := by
  intro p _ hp n E N D hd η h
  obtain ⟨c,hc,hu⟩ := choose_scale hp D hd h
  refine ⟨c,hc,?_⟩
  intro v ok
  have hn : 0 < N := by unfold N; positivity
  have hh := enough D c v hu
  change _ ≤ N * (pairs D c v).card at hh
  have hl : ((pairs D c v).card:ℝ) ≤ (univ.filter ok).card := by exact_mod_cast count_le D c v
  apply le_trans _ hl
  apply le_of_mul_le_mul_left _ hn
  rw [show η = (D.card:ℝ) / N from rfl]
  convert hh using 1
  field_simp
