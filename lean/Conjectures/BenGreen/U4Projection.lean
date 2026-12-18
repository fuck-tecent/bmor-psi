import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped Classical
namespace Projection
noncomputable section
variable {p n : ℕ} [Fact p.Prime]

abbrev V (p n : ℕ) := Fin n → ZMod p

def chi (z x : V p n) : ℂ := ZMod.stdAddChar (∑ i, z i * x i)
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


abbrev Z (p n : ℕ) := ZMod p × V p n × V p n

def ph (z : Z p n) (t : ZMod p) (x : V p n) :=
  z.1*t + ∑ i, (z.2.1 i + t*z.2.2 i)*x i

def raw (z : Z p n) := ∑ t, ∑ x, ZMod.stdAddChar (-(ph z t x))

def hit (z : Z p n) := z.2.2 ≠ 0 ∧ ∃ t : ZMod p, z.2.1 + t • z.2.2 = 0

lemma scalar_orth (a : ZMod p) :
    (∑ t, ZMod.stdAddChar (a*t)) = if a = 0 then (p:ℂ) else 0 := by
  split
  · subst a
    simp [AddChar.map_zero_eq_one,ZMod.card]
  · rename_i hn
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hn)

lemma ph_scale (z : Z p n) (c t : ZMod p) (x : V p n) :
    ph (c • z) t x = c * ph z t x := by
  simp only [ph,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,mul_add,mul_sum]
  congr 1
  · ring
  refine sum_congr rfl fun i _ => ?_
  ring

lemma expansion (z : Z p n) : raw z =
    ∑ t : ZMod p, if z.2.1 + t • z.2.2 = 0 then
      ZMod.stdAddChar (-z.1*t) * (p:ℂ)^n else 0 := by
  refine sum_congr rfl fun t _ => ?_
  have he (x : V p n) : ZMod.stdAddChar (-(ph z t x)) =
      ZMod.stdAddChar (-z.1*t) * chi x (-(z.2.1 + t • z.2.2)) := by
    rw [ph,neg_add,AddChar.map_add_eq_mul,neg_mul,chi,← sum_neg_distrib]
    congr 2
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.neg_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  simp only [he,← mul_sum,orth,neg_eq_zero,mul_ite,mul_zero]

lemma raw_size (z : Z p n) (hz : z ≠ 0) :
    ‖raw z‖ = if hit z then (p:ℝ)^n else 0 := by
  classical
  rw [expansion]
  by_cases h : z.2.2 = 0
  · rw [ite_eq_right (show ¬hit z from fun hh => hh.1 h)]
    by_cases h₁ : z.2.1 = 0
    · have hu : z.1 ≠ 0 := fun hh => hz (Prod.ext hh (Prod.ext h₁ h))
      simp only [h,h₁,smul_zero,add_zero,ite_true,← sum_mul,scalar_orth,neg_eq_zero,
        ite_eq_right hu,zero_mul,norm_zero]
    · simp [h,h₁]
  · split
    · rename_i hh
      obtain ⟨t,ht⟩ := hh.2
      rw [sum_eq_single_of_mem t (mem_univ _),ite_eq_left ht]
      · simp [ZMod.stdAddChar_apply]
      · intro a _ ha
        refine ite_eq_right fun he => ha ?_
        exact smul_left_injective _ h (add_left_cancel (he.trans ht.symm))
    · rename_i hh
      rw [sum_eq_zero,norm_zero]
      exact fun t _ => ite_eq_right fun he => hh ⟨h,t,he⟩

lemma scaled (z : Z p n) (hz : z ≠ 0) {c : ZMod p} (hc : c ≠ 0) :
    ‖raw (c • z)‖ = if hit z then (p:ℝ)^n else 0 := by
  have he : hit (c • z) ↔ hit z := by
    unfold hit
    simp only [Prod.smul_snd,Prod.smul_fst]
    have he (t : ZMod p) : c • z.2.1 + t • c • z.2.2 = c • (z.2.1 + t • z.2.2) := by
      rw [smul_add,smul_comm t c]
    simp only [he,smul_eq_zero,hc,false_or]
    simp [hc]
  rw [raw_size _ (smul_ne_zero hc hz)]
  simp only [he]

lemma fibers (z : Z p n) (hz : z ≠ 0) (b : ZMod p) :
    ((univ.filter (fun y : ZMod p × V p n => ph z y.1 y.2 = b)).card : ℝ) ≤
      (2*(p : ℝ)-1) * (p : ℝ)^(n+1) / (p : ℝ)^2 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let P := univ.filter (fun y : ZMod p × V p n => ph z y.1 y.2 = b)
  let g := fun c : ZMod p => ZMod.stdAddChar (c*b) * raw (c • z)
  have he (c : ZMod p) : g c = ∑ y : ZMod p × V p n,
      ZMod.stdAddChar ((b-ph z y.1 y.2)*c) := by
    rw [Fintype.sum_prod_type]
    simp only [g,raw,mul_sum,ph_scale,← AddChar.map_add_eq_mul]
    refine sum_congr rfl fun t _ => sum_congr rfl fun x _ => ?_
    congr 1
    ring
  have hs : (∑ c, g c) = (P.card : ℂ) * p := by
    simp only [he]
    rw [sum_comm]
    simp only [scalar_orth,sub_eq_zero,eq_comm (a := b)]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  have h0 : ‖g 0‖ = (p:ℝ)^(n+1) := by
    simp [g,raw,ph,AddChar.map_zero_eq_one,ZMod.card,pow_succ,mul_comm]
  have ht : (∑ c ∈ univ.erase (0 : ZMod p), ‖g c‖) ≤ ((p:ℝ)-1)*(p:ℝ)^n := by
    calc
      _ ≤ ∑ _c ∈ univ.erase (0 : ZMod p), (p:ℝ)^n := by
        refine sum_le_sum fun c hc => ?_
        rw [show g c = ZMod.stdAddChar (c*b) * raw (c • z) from rfl,norm_mul,
          scaled z hz (mem_erase.mp hc).1]
        simp [ZMod.stdAddChar_apply]
        split <;> simp
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,
          Nat.cast_sub hp,Nat.cast_one]
  have hh : (P.card:ℝ)*p ≤ (p:ℝ)^(n+1) + ((p:ℝ)-1)*(p:ℝ)^n := by
    have hn := norm_sum_le univ g
    rw [hs,norm_mul,Complex.norm_natCast,Complex.norm_natCast,
      ← add_sum_erase _ _ (mem_univ 0),h0] at hn
    exact hn.trans (add_le_add_right ht _)
  change (P.card : ℝ) ≤ _
  rw [le_div_iff₀ (by positivity)]
  have hk := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) p)
  rw [pow_succ _ n] at hk ⊢
  linarith

lemma count_hit (p n : ℕ) [Fact p.Prime] :
    ((univ.erase (0 : Z p n)).filter hit).card = p^2 * (p^n - 1) := by
  let S := (univ : Finset (ZMod p)) ×ˢ
    ((univ : Finset (ZMod p)) ×ˢ univ.erase (0 : V p n))
  have hc : S.card = p^2 * (p^n - 1) := by
    simp [S,ZMod.card,sq,mul_assoc]
  rw [← hc,eq_comm]
  have hu (x : ZMod p × ZMod p × V p n) (hx : x ∈ S) : x.2.2 ≠ 0 :=
    (mem_erase.mp (mem_product.mp (mem_product.mp hx).2).2).1
  refine card_bij (fun x _ => (x.1,-(x.2.1 • x.2.2),x.2.2)) ?_ ?_ ?_
  · intro x hx
    have hy := hu x hx
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun he => hy (congrArg (fun w : Z p n => w.2.2) he),
      mem_univ _⟩,hy,x.2.1,neg_add_cancel _⟩
  · rintro ⟨a,t,y⟩ hx ⟨b,s,w⟩ _ he
    have hy : y ≠ 0 := hu _ hx
    simp only [Prod.mk.injEq,neg_inj] at he
    obtain ⟨rfl,he,rfl⟩ := he
    rw [smul_left_injective _ hy he]
  · rintro ⟨a,x,y⟩ hz
    obtain ⟨hy,t,ht⟩ := (mem_filter.mp hz).2
    refine ⟨(a,t,y),mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,
      mem_erase.mpr ⟨hy,mem_univ _⟩⟩⟩,?_⟩
    exact Prod.ext rfl (Prod.ext (eq_neg_of_add_eq_zero_left ht).symm rfl)

lemma moment (r : ℕ) (c : Fin r → ZMod p) (hr : 1 ≤ r) (hc : ∀ j, c j ≠ 0) :
    (∑ z ∈ univ.erase (0 : Z p n),
      ∏ j, ‖((p:ℂ)^(n+1))⁻¹ * raw (c j • z)‖^2) =
        (p:ℝ)^2 * ((p:ℝ)^n - 1) / (p:ℝ)^(2*r) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  calc
    _ = ∑ z ∈ univ.erase (0 : Z p n), if hit z then ((p:ℝ)^(2*r))⁻¹ else 0 := by
      refine sum_congr rfl fun z hz => ?_
      have he (j : Fin r) : ‖((p:ℂ)^(n+1))⁻¹ * raw (c j • z)‖ =
          if hit z then (p:ℝ)⁻¹ else 0 := by
        rw [norm_mul,norm_inv,norm_pow,Complex.norm_natCast,scaled z (mem_erase.mp hz).1 (hc j)]
        split
        · rw [pow_succ]
          field_simp
        · exact mul_zero _
      simp only [he]
      split
      · simp only [prod_const,card_univ,Fintype.card_fin,← pow_mul,inv_pow]
      · simp [zero_pow (Nat.ne_of_gt hr)]
    _ = _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,count_hit,Nat.cast_mul,Nat.cast_pow,
        Nat.cast_sub (Nat.one_le_pow n p hp),Nat.cast_one,Nat.cast_pow,div_eq_mul_inv]

end
end Projection

theorem Conjectures.BenGreen.U4Projection : (
by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ a : ℕ, 1 ≤ a →
    let Y := Fin a → ZMod p
    let Z := ZMod p × Y × Y
    let φ := fun (z : Z) (t : ZMod p) (x : Y) => z.1*t + ∑ i, (z.2.1 i + t*z.2.2 i) * x i
    let F := fun z : Z => ((p : ℂ)^(a+1))⁻¹ * ∑ t, ∑ x, ZMod.stdAddChar (-(φ z t x))
    (∀ z : Z, z ≠ 0 → ∀ b : ZMod p,
     ((Finset.univ.filter (fun y : ZMod p × Y => φ z y.1 y.2 = b)).card : ℝ) ≤
     (2*(p : ℝ)-1) * (p : ℝ)^(a+1) / (p : ℝ)^2) ∧
    (∀ (r : ℕ) (c : Fin r → ZMod p), 1 ≤ r → (∀ j, c j ≠ 0) →
     (∑ z ∈ (Finset.univ : Finset Z).erase 0, ∏ j, ‖F (c j • z)‖^2) =
     (p : ℝ)^2 * ((p : ℝ)^a - 1) / (p : ℝ)^(2*r))) := by
  intro p _ _ a _ Y Z φ F
  exact ⟨Projection.fibers, Projection.moment (n := a)⟩
