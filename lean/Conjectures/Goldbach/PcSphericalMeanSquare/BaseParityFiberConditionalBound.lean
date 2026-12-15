import Mathlib
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseSingleStepFourierMoments4

namespace SphMS
/- Uses the single-step theorem by whymustihaveaname, 6fece00c165651fced7cd293a909b10ef238f28d. -/
namespace Dp
noncomputable section
open Finset
def e (x : ℝ) := Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
def ft (X : ℕ) (F : ℕ → ℂ) (j : ℕ) := ((X:ℂ)⁻¹)*∑ x ∈ Finset.range X, F x * e ((j:ℝ)*x/X)
def Valid (b d m : ℕ) : Prop :=
  (d = 1 ∧ 100 ≤ b ∧ (m = b - 2 ∨ m = b - 1 ∨ m = b)) ∨
  (d = 2 ∧ ((101 ≤ b ∧ Odd b ∧ (m = b - 2 ∨ m = b)) ∨
    (4001 ≤ b ∧ Odd b ∧ Odd m ∧ b - 2 * (b / 50) ≤ m ∧ m ≤ b)))
def energy {ι : Type} [Fintype ι] (v : ι → ℂ) := ∑ i, ‖v i‖^2
def col {ι : Type} (T : Finset ℕ) (v : ℕ → ι → ℂ) (x : ℝ) (i : ι) :=
  (T.card:ℂ)⁻¹ * ∑ a ∈ T, e ((a:ℝ)*x) * v a i
def cost (b : ℕ) := (b:ℝ)^(3/50:ℝ)
def OneStep : Prop :=
  let G : ℕ → ℝ → ℝ := fun m u => ((m : ℝ)⁻¹) * ‖∑ j ∈ Finset.range m, e ((j : ℝ) * u)‖
  let w : ℝ → ℝ := fun u => 1 + (1 / 5 : ℝ) * |Real.sin (Real.pi * u)| ^ ((7 / 4 : ℝ))
  let validScalar : ℕ → ℕ → Prop := fun b m =>
    (100 ≤ b ∧ (m = b - 2 ∨ m = b - 1 ∨ m = b)) ∨
    (4001 ≤ b ∧ Odd b ∧ Odd m ∧ b - 2 * (b / 50) ≤ m ∧ m ≤ b)
  let validVector : ℕ → ℕ → Prop := fun b m =>
    (101 ≤ b ∧ Odd b ∧ (m = b - 2 ∨ m = b)) ∨
    (4001 ≤ b ∧ Odd b ∧ Odd m ∧ b - 2 * (b / 50) ≤ m ∧ m ≤ b)
  (∀ (b m : ℕ) (v : ℝ), validScalar b m →
    ∑ a ∈ Finset.range b, G m (((a : ℝ) + v) / (b : ℝ)) ^ ((7 / 4 : ℝ)) * w (((a : ℝ) + v) / (b : ℝ)) ≤
      (b : ℝ) ^ ((8 / 625 : ℝ)) * w v) ∧
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (b m : ℕ) (v : ℝ) (v₀ v₁ : H),
    validVector b m →
    ∑ a ∈ Finset.range b,
      ‖((m : ℂ)⁻¹) • ∑ j ∈ Finset.range m,
        e ((j : ℝ) * (((a : ℝ) + v) / (b : ℝ))) • (if Even j then v₀ else v₁)‖ ^ ((7 / 4 : ℝ)) ≤
      (b : ℝ) ^ ((3 / 50 : ℝ)) *
        (((m : ℝ)⁻¹) * ∑ j ∈ Finset.range m, ‖if Even j then v₀ else v₁‖ ^ 2) ^ ((7 / 8 : ℝ)))
end
end Dp


namespace Dp
noncomputable section
open Finset
variable {h : ℕ}

def box (T : Fin h → Finset ℕ) := Fintype.piFinset T
def proj (d : ℕ) (r : Fin h → ℕ) (j : Fin h) := HMod.hMod (r j) d
def stable (T : Fin h → Finset ℕ) (d : ℕ) (G : (Fin h → ℕ) → ℂ) :=
  ∀ r ∈ box T, ∀ r' ∈ box T, proj d r = proj d r' → G r = G r'
def vals (b : ℕ) (r : Fin h → ℕ) := ∑ j, r j * b^j.val
def phase (b k : ℕ) (θ : Fin h → ℝ) (z : ℝ) (r : Fin h → ℕ) :=
  ∑ j ∈ univ.filter (fun i : Fin h => i.val < k),
    (r j:ℝ) * (θ j + (b:ℝ)^j.val * z)
def tr (T : Fin h → Finset ℕ) (b k : ℕ) (θ : Fin h → ℝ)
    (G : (Fin h → ℕ) → ℂ) (z : ℝ) :=
  ∑ r ∈ box T, e (phase b k θ z r) * G r
def layer (T : Fin h → Finset ℕ) (G : (Fin h → ℕ) → ℂ) (j : Fin h)
    (x : ℝ) (r : Fin h → ℕ) :=
  ((T j).card:ℂ)⁻¹ * ∑ a ∈ T j, e ((a:ℝ)*x) * G (Function.update r j a)
def mass (T : Fin h → Finset ℕ) (G : (Fin h → ℕ) → ℂ) :=
  ∑ r ∈ box T, ‖G r‖^2

theorem e_add' (x y : ℝ) : e (x+y) = e x * e y := by
  rw [e,e,e,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
theorem e_norm' (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem e_nat' (i : ℕ) : e i = 1 := by
  unfold e
  push_cast
  rw [show (2:ℂ)*Real.pi*i*Complex.I = i*(2*Real.pi*Complex.I) by ring]
  exact Complex.exp_nat_mul_two_pi_mul_I _
theorem e_conj' (x : ℝ) : starRingEnd ℂ (e x) = e (-x) := by
  rw [e,e,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,
    mul_neg,Complex.ofReal_neg,neg_mul]

theorem memBox {T : Fin h → Finset ℕ} {r : Fin h → ℕ} (hr : r ∈ box T)
    {j : Fin h} {a : ℕ} (ha : a ∈ T j) : Function.update r j a ∈ box T := by
  apply Fintype.mem_piFinset.mpr
  intro i
  by_cases hij : i = j
  · subst i; simpa using ha
  rw [Function.update_of_ne hij]
  exact Fintype.mem_piFinset.mp hr i

theorem proj_update {d : ℕ} {r s : Fin h → ℕ} (hr : proj d r = proj d s)
    (j : Fin h) {a c : ℕ} (hac : HMod.hMod a d = HMod.hMod c d) :
    proj d (Function.update r j a) = proj d (Function.update s j c) := by
  funext i
  by_cases hi : i = j
  · subst i; simpa only [proj,Function.update_self]
  simp only [proj,Function.update_of_ne hi]
  exact congrFun hr i

theorem stable_layer {T : Fin h → Finset ℕ} {d : ℕ} {G : (Fin h → ℕ) → ℂ}
    (hg : stable T d G) (j : Fin h) (x : ℝ) : stable T d (layer T G j x) := by
  intro r hr s hs hrs
  unfold layer
  congr 1
  exact sum_congr rfl fun a ha => congrArg (_ * ·)
    (hg _ (memBox hr ha) _ (memBox hs ha) (proj_update hrs j rfl))

theorem swap_sum {α : Type} [AddCommMonoid α] (T : Fin h → Finset ℕ) (j : Fin h)
    (F : (Fin h → ℕ) → α) :
    ∑ r ∈ box T, ∑ a ∈ T j, F (Function.update r j a) = (T j).card • ∑ r ∈ box T, F r := by
  let swap := fun p : (Fin h → ℕ) × ℕ => (Function.update p.1 j p.2, p.1 j)
  have hs : ∀ p ∈ box T ×ˢ T j, swap p ∈ box T ×ˢ T j := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    exact mem_product.mpr ⟨memBox h₁ h₂,Fintype.mem_piFinset.mp h₁ j⟩
  have hi : ∀ p ∈ box T ×ˢ T j, swap (swap p) = p := by
    rintro ⟨r,a⟩ _
    simp [swap]
  have hh := sum_nbij' swap swap hs hs hi hi
    (f:=fun p => F (Function.update p.1 j p.2)) (g:=fun p => F p.1) (fun _ _ => rfl)
  rw [sum_product,sum_product] at hh
  simpa only [sum_const,← smul_sum] using hh

theorem mass_nonneg (T : Fin h → Finset ℕ) (G : (Fin h → ℕ) → ℂ) : 0 ≤ mass T G :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem norm_tr_zero (T : Fin h → Finset ℕ) (G : (Fin h → ℕ) → ℂ)
    (b : ℕ) (θ : Fin h → ℝ) (x : ℝ) :
    ‖tr T b 0 θ G x‖^2 ≤ (box T).card * mass T G := by
  have hi : ‖tr T b 0 θ G x‖ ≤ ∑ r ∈ box T, ‖G r‖ := by
    apply (norm_sum_le ..).trans
    simp only [norm_mul,e_norm',one_mul,le_refl]
  apply (pow_le_pow_left₀ (norm_nonneg _) hi 2).trans
  simpa [mass] using (sum_mul_sq_le_sq_mul_sq (box T) (fun _ => (1:ℝ)) (fun r => ‖G r‖))

theorem split_range (b n : ℕ) (hb : 0 < b) (F : ℕ → ℝ) :
    ∑ a ∈ range (b*n), F a = ∑ j ∈ range b, ∑ i ∈ range n, F (j+b*i) := by
  let A := fun p : ℕ × ℕ => p.1+b*p.2
  let B := fun i : ℕ => (HMod.hMod i b,i/b)
  symm
  rw [← sum_product']
  apply sum_nbij' A B
  · intro p hp
    simp only [mem_product,mem_range] at hp
    have := Nat.mul_le_mul_left b hp.2
    simp only [A,mem_range]
    rw [Nat.mul_succ] at this
    omega
  · intro i hi
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt i hb),mem_range.mpr
      ((Nat.div_lt_iff_lt_mul hb).mpr (by rw [mul_comm];exact mem_range.mp hi))⟩
  · rintro ⟨j,i⟩ hp
    have hj := mem_range.mp (mem_product.mp hp).1
    simp [A,B,Nat.add_mul_div_left _ _ hb,Nat.mod_eq_of_lt hj,Nat.div_eq_of_lt hj]
  · intro i _
    exact Nat.mod_add_div _ _
  · intro p _
    rfl
end
end Dp


namespace Dp
open Finset
open scoped ComplexConjugate

private theorem dft_unit (r : ℝ) : e r = 1 ↔ ∃ n : ℤ, r = (n:ℝ) := by
  have hk : (2:ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have he : ((2*Real.pi*r:ℝ):ℂ)*Complex.I = (r:ℂ)*(2*Real.pi*Complex.I) := by
    push_cast
    ring
  unfold e
  rw [Complex.exp_eq_one_iff,he]
  exact exists_congr fun n => by rw [mul_left_inj' hk, ←Complex.ofReal_intCast, Complex.ofReal_inj]

private theorem dft_mul (X x y j : ℕ) :
    e ((j:ℝ)*y/X) * e (-((j:ℝ)*x/X)) = e (((y:ℝ)-x)/X)^j := by
  unfold e
  rw [← Complex.exp_add, ←Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem dft_ortho {X x y : ℕ} (hX : 0<X) (hx : x<X) (hy : y<X) :
    (∑ j ∈ range X, e ((j:ℝ)*y/X) * e (-((j:ℝ)*x/X))) =
      if y=x then (X:ℂ) else 0 := by
  simp_rw [dft_mul]
  by_cases he : y=x
  · subst y
    simp [e]
  rw [ite_eq_right he]
  have hp : 0 < (X:ℝ) := by exact_mod_cast hX
  let r := ((y:ℝ)-x)/X
  have hz : e r ≠ 1 := by
    intro hz
    obtain ⟨m,hm⟩ := (dft_unit r).mp hz
    have hm1 : -1 < (m:ℝ) := by
      rw [←hm]
      apply (lt_div_iff₀ hp).mpr
      linarith only [show (x:ℝ)<X by exact_mod_cast hx, Nat.cast_nonneg (α:=ℝ) y]
    have hm2 : (m:ℝ) < 1 := by
      rw [←hm]
      apply (div_lt_iff₀ hp).mpr
      linarith only [show (y:ℝ)<X by exact_mod_cast hy, Nat.cast_nonneg (α:=ℝ) x]
    have hml : -1 < m := by exact_mod_cast hm1
    have hmr : m < 1 := by exact_mod_cast hm2
    have hmz : m = 0 := by omega
    rw [hmz,Int.cast_zero] at hm
    exact he (by exact_mod_cast sub_eq_zero.mp ((div_eq_zero_iff.mp hm).resolve_right hp.ne'))
  have hroot : e r ^ X = 1 := by
    have hpow : e r ^ X = e ((X:ℝ)*r) := by
      unfold e
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hpow,dft_unit]
    refine ⟨(y:ℤ)-x,?_⟩
    unfold r
    rw [mul_div_cancel₀ _ hp.ne']
    push_cast
    rfl
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hz)
  rw [geom_sum_mul,hroot,sub_self]

theorem invFt {X x : ℕ} (hX : 0 < X) (hx : x < X) (F : ℕ → ℂ) :
    F x = ∑ j ∈ range X, ft X F j * e (-((j:ℝ)*x/X)) := by
  have hp : (X:ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  symm
  calc
    _ = (X:ℂ)⁻¹ * ∑ j ∈ range X, ∑ y ∈ range X,
          F y * (e ((j:ℝ)*y/X) * e (-((j:ℝ)*x/X))) := by
      simp only [ft,mul_assoc,Finset.sum_mul,Finset.mul_sum]
    _ = (X:ℂ)⁻¹ * ∑ y ∈ range X, F y * (if y=x then (X:ℂ) else 0) := by
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro y hy
      rw [←mul_sum,dft_ortho hX hx (mem_range.mp hy)]
    _ = F x := by
      simp only [mul_ite,mul_zero,sum_ite_eq',mem_range,ite_eq_left hx]
      field_simp

private theorem dft_conj (r : ℝ) : conj (e (-r)) = e r := by
  unfold e
  rw [←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  simp

theorem parsevalFt {X : ℕ} (hX : 0 < X) (F : ℕ → ℂ) :
    (∑ j ∈ range X, ‖ft X F j‖^2) = (X:ℝ)⁻¹ * ∑ x ∈ range X, ‖F x‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,
    Complex.ofReal_pow,← Complex.mul_conj']
  calc
    _ = (X:ℂ)⁻¹ * ∑ j ∈ range X, ∑ x ∈ range X,
          F x * conj (ft X F j * e (-((j:ℝ)*x/X))) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      nth_rw 1 [ft]
      rw [mul_assoc,sum_mul]
      congr 1
      apply sum_congr rfl
      intro x _
      rw [map_mul,dft_conj]
      ring
    _ = _ := by
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro x hx
      rw [← mul_sum,←map_sum,←invFt hX (mem_range.mp hx)]

end Dp


namespace Dp

open Finset

theorem pairing {b h u : ℕ} (hb : 100 ≤ b) (hu : u ≤ h/10000) {B : ℝ} (hB : 0 < B)
    (A D : ℕ → ℝ) (hA : ∀ i, 0 ≤ A i) (hD : ∀ i, 0 ≤ D i)
    (hmax : ∀ i ∈ range (b^h), A i ≤ ((b^h:ℕ):ℝ)^(-(243/1000:ℝ)))
    (h2 : ∑ i ∈ range (b^h), (A i)^2 ≤ B*((b^h:ℕ):ℝ)^(1/50000:ℝ))
    (hp : ∑ i ∈ range (b^h), D i ^ (7/4:ℝ) ≤ ((b:ℝ)^(3/50:ℝ))^h * (b:ℝ)^u) :
    ∑ i ∈ range (b^h), A i * D i ≤ B^(3/7:ℝ) * ((b^h:ℕ):ℝ)^(-(1/3000:ℝ)) := by
  let X := ((b^h:ℕ):ℝ)
  let α : ℝ := 1/50000 - (243/1000)*(1/3)
  let δ : ℝ := 3/50 + 1/10000
  have hb1 : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  have hb0 := zero_lt_one.trans_le hb1
  have hx : 1 ≤ X := by
    dsimp [X]
    rw [Nat.cast_pow]
    exact one_le_pow₀ hb1
  have hx0 := zero_lt_one.trans_le hx
  have hA' : ∑ i ∈ range (b^h), A i ^ (7/3:ℝ) ≤ B*X^α := by
    calc
      _ ≤ ∑ i ∈ range (b^h), (A i)^2 * (X ^ (-(243/1000:ℝ)))^(1/3:ℝ) := by
        apply sum_le_sum
        intro i hi
        rw [show (7/3:ℝ) = 2 + 1/3 by norm_num,
          Real.rpow_add_of_nonneg (hA i) (by norm_num) (by norm_num), Real.rpow_two]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hA i) (hmax i hi) (by norm_num))
          (sq_nonneg _)
      _ ≤ (B*X^(1/50000:ℝ))*(X ^ (-(243/1000:ℝ)))^(1/3:ℝ) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by
        rw [mul_assoc,← Real.rpow_mul hx0.le,← Real.rpow_add hx0]
        unfold α
        congr 2
        ring
  have hD' : ∑ i ∈ range (b^h), D i ^ (7/4:ℝ) ≤ X^δ := by
    have huv : (u:ℝ)*10000 ≤ (h:ℝ) := by
      exact_mod_cast (show u*10000 ≤ h by omega)
    apply hp.trans
    unfold X δ
    rw [Nat.cast_pow,← Real.rpow_natCast_mul hb0.le,← Real.rpow_mul_natCast hb0.le,
      ← Real.rpow_natCast (b:ℝ) u,← Real.rpow_add hb0]
    apply Real.rpow_le_rpow_of_exponent_le hb1
    linarith only [huv]
  have hconj : Real.HolderConjugate (7/3:ℝ) (7/4:ℝ) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hh := Real.inner_le_Lp_mul_Lq_of_nonneg (range (b^h)) (f := A) (g := D)
    hconj (fun i _ => hA i) (fun i _ => hD i)
  rw [show 1/(7/3:ℝ) = 3/7 by norm_num, show 1/(7/4:ℝ) = 4/7 by norm_num] at hh
  have ha : 0 ≤ ∑ i ∈ range (b^h), A i ^ (7/3:ℝ) :=
    sum_nonneg fun i _ => Real.rpow_nonneg (hA i) _
  have hd : 0 ≤ ∑ i ∈ range (b^h), D i ^ (7/4:ℝ) :=
    sum_nonneg fun i _ => Real.rpow_nonneg (hD i) _
  apply hh.trans
  calc
    _ ≤ (B*X^α)^(3/7:ℝ) * (X^δ)^(4/7:ℝ) :=
      mul_le_mul (Real.rpow_le_rpow ha hA' (by norm_num))
        (Real.rpow_le_rpow hd hD' (by norm_num)) (Real.rpow_nonneg hd _) (by positivity)
    _ ≤ B^(3/7:ℝ) * X^(-(1/3000:ℝ)) := by
      rw [Real.mul_rpow hB.le (Real.rpow_nonneg hx0.le _), mul_assoc,
        ← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le hx
      norm_num [α,δ]

end Dp


namespace Dp
noncomputable section
open Finset

private def amp (m : ℕ) (u : ℝ) : ℝ :=
  ((m:ℝ)⁻¹)*‖∑ j ∈ range m, e ((j:ℝ)*u)‖

private def scalarW (u : ℝ) : ℝ :=
  1 + (1/5:ℝ) * |Real.sin (Real.pi*u)| ^ (7/4:ℝ)

private theorem unweighted (ho : OneStep) {b m : ℕ} (hb : 100 ≤ b)
    (hm : m = b-2 ∨ m = b-1 ∨ m = b) (x : ℝ) :
    ∑ j ∈ range b, amp m (((j:ℝ)+x)/b) ^ (7/4:ℝ) ≤ cost b := by
  have hb' : (100:ℝ) ≤ b := by exact_mod_cast hb
  have hs : (6/5:ℝ) ≤ (b:ℝ)^(1/25:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : 25 ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg b),
      show (1/25:ℝ) * ↑(25:ℕ) = 1 by norm_num, Real.rpow_one]
    exact (by norm_num : (6/5:ℝ)^25 ≤ 100).trans hb'
  have hW : scalarW x ≤ (6/5:ℝ) := by
    have hh := Real.rpow_le_one (abs_nonneg _) (Real.abs_sin_le_one (Real.pi*x))
      (by norm_num : (0:ℝ) ≤ 7/4)
    unfold scalarW
    linarith
  calc
    _ ≤ ∑ j ∈ range b, amp m (((j:ℝ)+x)/b) ^ (7/4:ℝ) * scalarW (((j:ℝ)+x)/b) := by
      refine sum_le_sum fun j _ => le_mul_of_one_le_right ?_ ?_
      · unfold amp; positivity
      · unfold scalarW; exact le_add_of_nonneg_right (by positivity)
    _ ≤ (b:ℝ)^(8/625:ℝ) * scalarW x := ho.1 b m x (.inl ⟨hb,hm⟩)
    _ ≤ (b:ℝ)^(8/625:ℝ) * (b:ℝ)^(1/25:ℝ) :=
      mul_le_mul_of_nonneg_left (hW.trans hs) (by positivity)
    _ ≤ cost b := by
      rw [← Real.rpow_add (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

private def stepV {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (m : ℕ) (V : ℕ → H) (y : ℝ) :=
  (m:ℂ)⁻¹ • ∑ j ∈ range m, e ((j:ℝ)*y) • V j

private theorem energy_pow (x : ℝ) (hx : 0 ≤ x) :
    (x^2)^(7/8:ℝ) = x^(7/4:ℝ) := by
  rw [← Real.rpow_natCast_mul hx, show ((↑(2:ℕ):ℝ) * (7/8:ℝ)) = 7/4 by norm_num]

private theorem constant_column (ho : OneStep)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {b m : ℕ} (hb : 100 ≤ b) (hm : m = b-2 ∨ m = b-1 ∨ m = b)
    (V : ℕ → H) (hp : ∀ j ∈ range m, V j = V 0) (x : ℝ) :
    ∑ j ∈ range b, ‖stepV m V (((j:ℝ)+x)/b)‖^(7/4:ℝ) ≤
      cost b * ((m:ℝ)⁻¹ * ∑ a ∈ range m, ‖V a‖^2) ^ (7/8:ℝ) := by
  have hm0 : 0 < m := by omega
  have hstep (y : ℝ) : ‖stepV m V y‖ = amp m y * ‖V 0‖ := by
    have hsum : (∑ j ∈ range m, e ((j:ℝ)*y) • V j) =
        (∑ j ∈ range m, e ((j:ℝ)*y)) • V 0 := by
      rw [sum_smul]
      exact sum_congr rfl fun j hj => by rw [hp j hj]
    rw [stepV, hsum, norm_smul, norm_smul, norm_inv, Complex.norm_natCast, amp, mul_assoc]
  have hav : (m:ℝ)⁻¹ * (∑ a ∈ range m, ‖V a‖^2) = ‖V 0‖^2 := by
    rw [show (∑ a ∈ range m, ‖V a‖^2) = ∑ _ ∈ range m, ‖V 0‖^2 from
      sum_congr rfl fun j hj => by rw [hp j hj], sum_const, card_range, nsmul_eq_mul,
      inv_mul_cancel_left₀ (by positivity : (m:ℝ) ≠ 0)]
  rw [hav, energy_pow _ (norm_nonneg _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (unweighted ho hb hm x)
    (by positivity : 0 ≤ ‖V 0‖^(7/4:ℝ)))
  rw [sum_mul]
  refine sum_le_sum fun j _ => le_of_eq ?_
  rw [hstep, Real.mul_rpow (by unfold amp; positivity) (norm_nonneg _)]

private theorem hilbert_column (ho : OneStep)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {b d m : ℕ} (hv : Valid b d m) (V : ℕ → H)
    (hp : ∀ i ∈ range m, ∀ j ∈ range m, HMod.hMod i d = HMod.hMod j d → V i = V j) (x : ℝ) :
    ∑ j ∈ range b, ‖stepV m V (((j:ℝ)+x)/b)‖^(7/4:ℝ) ≤
      cost b * ((m:ℝ)⁻¹ * ∑ a ∈ range m, ‖V a‖^2) ^ (7/8:ℝ) := by
  rcases hv with ⟨rfl,hb,hm⟩|⟨rfl,hvec⟩
  · exact constant_column ho hb hm V
      (fun j hj => hp j hj 0 (mem_range.mpr (by omega)) (by omega)) x
  have hm : 2 ≤ m := by rcases hvec with h|h <;> omega
  let f (i : ℕ) := if Even i then V 0 else V 1
  have heq (i : ℕ) (hi : i ∈ range m) : V i = f i := by
    unfold f
    simp only [Nat.even_iff]
    split
    · exact hp i hi 0 (mem_range.mpr (by omega)) (by omega)
    · exact hp i hi 1 (mem_range.mpr (by omega)) (by omega)
  have hstep (y : ℝ) : stepV m V y = stepV m f y := by
    unfold stepV
    rw [show (∑ j ∈ range m, e ((j:ℝ)*y) • V j) =
        (∑ j ∈ range m, e ((j:ℝ)*y) • f j) from
      sum_congr rfl fun j hj => by rw [heq j hj]]
  have hav : (∑ j ∈ range m, ‖V j‖^2) = ∑ j ∈ range m, ‖f j‖^2 :=
    sum_congr rfl fun j hj => by rw [heq j hj]
  simp only [hstep,hav]
  exact ho.2 H b m x (V 0) (V 1) hvec

private theorem one_e_add (x y : ℝ) : e (x+y) = e x * e y := by
  unfold e
  rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

set_option maxHeartbeats 500000 in
private theorem translated_column {ι : Type} [Fintype ι] (s m : ℕ) (v : ℕ → ι → ℂ)
    (y : ℝ) : energy (col (Ico s (s+m)) v y) =
      ‖stepV m (fun j => (WithLp.toLp 2 (v (s+j)) : EuclideanSpace ℂ ι)) y‖^2 := by
  let V (j : ℕ) : EuclideanSpace ℂ ι := WithLp.toLp 2 (v (s+j))
  have he (i : ι) : stepV m V y i = (m:ℂ)⁻¹ * ∑ j ∈ range m, e ((j:ℝ)*y) * v (s+j) i := by
    simp only [stepV, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, V]
  have hh (i : ι) : col (Ico s (s+m)) v y i = e ((s:ℝ)*y) * stepV m V y i := by
    rw [col, Nat.card_Ico, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, he, mul_left_comm,
      mul_sum (range m) (fun j => e ((j:ℝ)*y)*v (s+j) i)]
    apply congrArg ((m:ℂ)⁻¹ * ·)
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.cast_add, add_mul, one_e_add, mul_assoc]
  change energy (col (Ico s (s+m)) v y) = ‖stepV m V y‖^2
  rw [energy, EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun i _ => ?_
  have hn : ‖e ((s:ℝ)*y)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [hh i, norm_mul, hn, one_mul]

theorem oneColumn (ho : OneStep) {ι : Type} [Fintype ι] {b d m s : ℕ}
    (hv : Valid b d m) (v : ℕ → ι → ℂ)
    (hp : ∀ a ∈ Ico s (s+m), ∀ c ∈ Ico s (s+m), HMod.hMod a d = HMod.hMod c d → v a = v c) (x : ℝ) :
    (∑ j ∈ range b, energy (col (Ico s (s+m)) v (((j:ℝ)+x)/b)) ^ (7/8:ℝ)) ≤
      cost b * (((m:ℝ)⁻¹ * ∑ a ∈ Ico s (s+m), energy (v a)) ^ (7/8:ℝ)) := by
  let V (j : ℕ) : EuclideanSpace ℂ ι := WithLp.toLp 2 (v (s+j))
  have hmem (i : ℕ) (hi : i ∈ range m) : s+i ∈ Ico s (s+m) :=
    mem_Ico.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (mem_range.mp hi) _⟩
  have hper : ∀ i ∈ range m, ∀ j ∈ range m, HMod.hMod i d = HMod.hMod j d → V i = V j := by
    intro i hi j hj hij
    have hh := hp (s+i) (hmem i hi) (s+j) (hmem j hj)
      (by rw [Nat.add_mod s i, Nat.add_mod s j, hij])
    unfold V
    rw [hh]
  have heq : (∑ a ∈ Ico s (s+m), energy (v a)) = ∑ a ∈ range m, ‖V a‖^2 := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine sum_congr rfl fun j _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  rw [heq]
  refine le_trans (sum_le_sum fun j _ => ?_) (hilbert_column ho hv V hper x)
  rw [translated_column, energy_pow _ (norm_nonneg _)]

end
end Dp


namespace Dp

open Finset

private theorem cancelMass {M N K : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hK : 0 ≤ K)
    (h : M ≤ K * Real.sqrt (N*M)) : (N⁻¹ * M) ^ (1 / 2 : ℝ) ≤ K := by
  rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
  refine ⟨hK, ?_⟩
  rcases hN.eq_or_lt with hN|hN
  · rw [← hN, inv_zero, zero_mul]
    exact sq_nonneg K
  rcases hM.eq_or_lt with hM|hM
  · rw [← hM, mul_zero]
    exact sq_nonneg K
  have hs := pow_le_pow_left₀ hM.le h 2
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hN.le hM.le)] at hs
  rw [inv_mul_le_iff₀ hN]
  apply le_of_mul_le_mul_right _ hM
  linarith only [hs]

theorem fromDual {h d : ℕ} (T : Fin h → Finset ℕ) (f : (Fin h → ℕ) → ℂ)
    {K : ℝ} (hK : 0 ≤ K)
    (hh : ∀ G : (Fin h → ℕ) → ℂ, stable T d G →
      ‖∑ r ∈ box T, f r * G r‖ ≤ K * Real.sqrt ((box T).card * mass T G)) :
    (((box T).card:ℝ)⁻¹ * ∑ z ∈ (box T).image (proj d),
      let fiber := (box T).filter (fun r => proj d r = z)
      (fiber.card:ℝ) * ‖(fiber.card:ℂ)⁻¹ * ∑ r ∈ fiber, f r‖ ^ 2) ^ ((1 / 2 : ℝ)) ≤ K := by
  let F := fun z => (box T).filter (fun r => proj d r = z)
  let H := fun z => ((F z).card:ℂ)⁻¹ * ∑ r ∈ F z, f r
  let G := fun r => starRingEnd ℂ (H (proj d r))
  let M := ∑ z ∈ (box T).image (proj d), ((F z).card:ℝ) * ‖H z‖ ^ 2
  have hs : stable T d G := by
    intro r _ r' _ he
    dsimp only [G]
    rw [he]
  have him : ∀ r ∈ box T, proj d r ∈ (box T).image (proj d) :=
    fun _ hr => mem_image_of_mem _ hr
  have hnorm : mass T G = M := by
    simp only [mass,G,Complex.norm_conj]
    rw [← sum_fiberwise_of_maps_to' him (fun z => ‖H z‖^2)]
    simp only [sum_const,nsmul_eq_mul]
    rfl
  have heq : ∑ r ∈ box T, f r * G r = (M:ℂ) := by
    rw [← sum_fiberwise_of_maps_to him]
    dsimp only [M]
    push_cast
    apply sum_congr rfl
    intro z hz
    have hn : (F z).Nonempty := by
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
      exact ⟨r,mem_filter.mpr ⟨hr,rfl⟩⟩
    have hcard : ((F z).card:ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr hn).ne'
    have hh' : ∑ r ∈ F z, f r = ((F z).card:ℂ) * H z := by
      unfold H
      rw [← mul_assoc,mul_inv_cancel₀ hcard,one_mul]
    calc
      _ = ∑ r ∈ F z, f r * starRingEnd ℂ (H z) := by
        apply sum_congr rfl
        intro r hr
        dsimp only [G]
        rw [(mem_filter.mp hr).2]
      _ = _ := by rw [← sum_mul,hh',mul_assoc,Complex.mul_conj']
  have hM : 0 ≤ M := hnorm ▸ mass_nonneg T G
  have hh' := hh G hs
  rw [heq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hM,hnorm] at hh'
  exact cancelMass hM (Nat.cast_nonneg _) hK hh'

end Dp


namespace Dp
open Finset
open scoped ComplexConjugate

private theorem digit_lt {h b : ℕ} (r : Fin h → ℕ)
    (hr : ∀ j, r j < b) : vals b r < b^h := by
  induction h with
  | zero => simp [vals]
  | succ h ih =>
    have hu := ih (fun j => r j.castSucc) (fun j => hr _)
    have hv := Nat.mul_le_mul_right (b^h) (show r (Fin.last h)+1 ≤ b from hr _)
    unfold vals at hu ⊢
    change (∑ j : Fin h, r j.castSucc * b^j.val) < b^h at hu
    rw [Fin.sum_univ_castSucc,pow_succ']
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [Nat.add_mul,one_mul] at hv
    omega

private theorem phase_reverse {h : ℕ} (b i : ℕ) (θ : Fin h → ℝ) (r : Fin h → ℕ) :
    -phase b h (-θ) ((i:ℝ)/((b^h:ℕ):ℝ)) r =
      -((i:ℝ)*(vals b r:ℝ)/((b^h:ℕ):ℝ)) + ∑ j, θ j * (r j:ℝ) := by
  have hf : univ.filter (fun j : Fin h => j.val < h) = univ :=
    filter_eq_self.mpr (fun j _ => j.isLt)
  unfold phase vals
  rw [hf,Nat.cast_sum,Finset.mul_sum,Finset.sum_div,←sum_neg_distrib,
    ←sum_neg_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [Pi.neg_apply,Nat.cast_mul,Nat.cast_pow]
  ring

theorem link {h b : ℕ} (hb : 100 ≤ b) (T : Fin h → Finset ℕ)
    (hd : ∀ j, ∀ a ∈ T j, a < b) (θ : Fin h → ℝ) (F : ℕ → ℂ)
    (G : (Fin h → ℕ) → ℂ) :
    ‖∑ r ∈ box T, (F (vals b r) * e (∑ j, θ j * (r j:ℝ))) * G r‖ ≤
      ∑ i ∈ range (b^h), ‖ft (b^h) F i‖ *
        ‖tr T b h (-θ) (fun r => starRingEnd ℂ (G r)) ((i:ℝ)/((b^h:ℕ):ℝ))‖ := by
  have hp : 0 < b^h := pow_pos (by omega) _
  have he :
      (∑ r ∈ box T, (F (vals b r) * e (∑ j, θ j * (r j:ℝ))) * G r) =
        ∑ i ∈ range (b^h), ft (b^h) F i *
          conj (tr T b h (-θ) (fun r => conj (G r)) ((i:ℝ)/((b^h:ℕ):ℝ))) := by
    simp only [tr,map_sum,map_mul,starRingEnd_self_apply,e_conj',phase_reverse,e_add',mul_sum]
    rw [sum_comm (s:=range (b^h))]
    apply sum_congr rfl
    intro r hr
    have hx := digit_lt (b:=b) r (fun j => hd j _ (Fintype.mem_piFinset.mp hr j))
    rw [invFt hp hx F,sum_mul,sum_mul]
    apply sum_congr rfl
    intro i _
    ring
  rw [he]
  apply (norm_sum_le ..).trans
  simp only [norm_mul,Complex.norm_conj,le_refl]

end Dp

namespace Dp
open Finset
noncomputable section
variable {h b d : ℕ} {T : Fin h → Finset ℕ}

def pref (h k : ℕ) := univ.filter (fun i : Fin h => i.val < k)

theorem pref_succ (j : Fin h) :
    pref h (j.val+1) = insert j (pref h j.val) := by
  ext i
  simp only [pref,mem_insert,mem_filter,mem_univ,true_and,Fin.ext_iff]
  omega

theorem pref_last (h : ℕ) : pref h h = univ := by
  ext i
  simp [pref]

theorem phase_first (b : ℕ) (θ : Fin h → ℝ) (z : ℝ) (j : Fin h) (r : Fin h → ℕ) :
    phase b (j.val+1) θ z r =
      r j * (θ j + (b:ℝ)^j.val*z) + phase b j.val θ z r := by
  unfold phase
  rw [show (univ.filter fun i : Fin h => i.val < j.val+1) = insert j (pref h j.val)
    from pref_succ j,sum_insert (by simp [pref])]
  rfl

theorem phase_ignore (b : ℕ) (θ : Fin h → ℝ) (z : ℝ) (j : Fin h) (r : Fin h → ℕ) (a : ℕ) :
    phase b j.val θ z (Function.update r j a) = phase b j.val θ z r := by
  apply sum_congr rfl
  intro i hi
  have : i ≠ j := fun he => by subst i; simp at hi
  rw [Function.update_of_ne this]

theorem tr_layer (hn : ∀ j, (T j).Nonempty) (b : ℕ) (θ : Fin h → ℝ)
    (G : (Fin h → ℕ) → ℂ) (j : Fin h) (z x : ℝ) (i : ℕ)
    (hx : θ j + (b:ℝ)^j.val*z = x + i) :
    tr T b (j.val+1) θ G z = tr T b j.val θ (layer T G j x) z := by
  let F := fun r => e (phase b (j.val+1) θ z r) * G r
  have he (r : Fin h → ℕ) (a : ℕ) :
      F (Function.update r j a) =
        e (phase b j.val θ z r) * (e (a*x) * G (Function.update r j a)) := by
    unfold F
    rw [phase_first,phase_ignore,Function.update_self,hx,mul_add,e_add',e_add',
      ← Nat.cast_mul,e_nat',mul_one]
    ring
  symm
  calc
    _ = ((T j).card:ℂ)⁻¹ * ∑ r ∈ box T, ∑ a ∈ T j, F (Function.update r j a) := by
      unfold tr layer
      rw [mul_sum]
      apply sum_congr rfl
      intro r _
      simp only [he,← mul_sum]
      ring
    _ = _ := by
      rw [swap_sum, nsmul_eq_mul, inv_mul_cancel_left₀
        (by exact_mod_cast (card_pos.mpr (hn j)).ne' : ((T j).card:ℂ) ≠ 0)]
      rfl

theorem tr_split (hn : ∀ j, (T j).Nonempty) (hb : 0 < b) (θ : Fin h → ℝ)
    (G : (Fin h → ℕ) → ℂ) (j : Fin h) (x : ℝ) (l i : ℕ) :
    tr T b (j.val+1) θ G (((↑(l+b*i:ℕ):ℝ)+x)/(b:ℝ)^(j.val+1)) =
      tr T b j.val θ (layer T G j (((l:ℝ)+(x+b*θ j))/b))
        (((i:ℝ)+((l:ℝ)+x)/b)/(b:ℝ)^j.val) := by
  have hb' : (b:ℝ) ≠ 0 := by positivity
  rw [show ((↑(l+b*i:ℕ):ℝ)+x)/(b:ℝ)^(j.val+1) =
    ((i:ℝ)+((l:ℝ)+x)/b)/(b:ℝ)^j.val by
      push_cast
      rw [pow_succ]
      field_simp
      ring]
  apply tr_layer hn b θ G j _ _ i
  field_simp
  ring

def allowance (b : ℕ) (U : Finset (Fin h)) (k : ℕ) :=
  (cost b)^k * (b:ℝ)^(U ∩ pref h k).card

theorem allow_step (b : ℕ) (U : Finset (Fin h)) (j : Fin h) :
    allowance b U (j.val+1) =
    allowance b U j.val * (cost b * (if j ∈ U then (b:ℝ) else 1)) := by
  unfold allowance
  rw [pref_succ,pow_succ]
  have hi : j ∉ pref h j.val := by simp [pref]
  by_cases hj : j ∈ U
  · rw [ite_eq_left hj, show U ∩ insert j (pref h j.val) = insert j (U ∩ pref h j.val) by
      ext i; simp; grind, card_insert_of_notMem (by simp [hi]),pow_succ]
    ring
  rw [ite_eq_right hj, show U ∩ insert j (pref h j.val) = U ∩ pref h j.val by
    ext i; simp; grind]
  ring

def MomentStep (b : ℕ) (d : ℕ) (T : Fin h → Finset ℕ) (U : Finset (Fin h)) :=
  ∀ G : (Fin h → ℕ) → ℂ, stable T d G → ∀ j : Fin h, ∀ x : ℝ,
    ∑ l ∈ range b, mass T (layer T G j (((l:ℝ)+x)/b)) ^ (7/8:ℝ) ≤
      (cost b * (if j ∈ U then (b:ℝ) else 1)) * mass T G ^ (7/8:ℝ)

theorem tr_bound (hn : ∀ j, (T j).Nonempty) (hb : 0 < b) (θ : Fin h → ℝ)
    (U : Finset (Fin h)) (hs : MomentStep b d T U) (k : ℕ) (hk : k ≤ h)
    (G : (Fin h → ℕ) → ℂ) (hg : stable T d G) (x : ℝ) :
    ∑ l ∈ range (b^k), ‖tr T b k θ G (((l:ℝ)+x)/(b:ℝ)^k)‖^(7/4:ℝ) ≤
      allowance b U k * (((box T).card:ℝ) * mass T G)^(7/8:ℝ) := by
  induction k generalizing G x with
  | zero =>
    simp only [allowance,pref,Nat.not_lt_zero,filter_false,inter_empty,card_empty,pow_zero,
      one_mul,sum_range_one]
    rw [show (7/4:ℝ) = 2*(7/8:ℝ) by norm_num, Real.rpow_mul (norm_nonneg _),Real.rpow_two]
    exact Real.rpow_le_rpow (sq_nonneg _) (norm_tr_zero T G b θ _) (by norm_num)
  | succ k ih =>
    let j : Fin h := ⟨k,hk⟩
    let M := fun l : ℕ => layer T G j (((l:ℝ)+(x+b*θ j))/b)
    have ht (l : ℕ) : 0 ≤ mass T (M l) := mass_nonneg _ _
    have hA : 0 ≤ allowance b U k := by unfold allowance cost; positivity
    rw [pow_succ' b,split_range _ _ hb]
    calc
      _ ≤ ∑ l ∈ range b, allowance b U k * (((box T).card:ℝ) * mass T (M l))^(7/8:ℝ) := by
        apply sum_le_sum
        intro l _
        apply le_trans _ (ih (by omega) (M l) (stable_layer hg j _) (((l:ℝ)+x)/b))
        apply le_of_eq
        apply sum_congr rfl
        intro i _
        exact congrArg (fun z : ℂ => ‖z‖^(7/4:ℝ)) (tr_split hn hb θ G j x l i)
      _ = allowance b U k * (((box T).card:ℝ)^(7/8:ℝ) *
          ∑ l ∈ range b, mass T (M l)^(7/8:ℝ)) := by
        simp only [Real.mul_rpow (Nat.cast_nonneg _) (ht _),← mul_sum]
      _ ≤ allowance b U k * (((box T).card:ℝ)^(7/8:ℝ) *
          ((cost b * (if j ∈ U then (b:ℝ) else 1)) * mass T G ^ (7/8:ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hs G hg j (x+b*θ j)) (by positivity)) hA
      _ = _ := by
        rw [show allowance b U (k+1) = _ from allow_step b U j,
          Real.mul_rpow (Nat.cast_nonneg _) (mass_nonneg T G)]
        change allowance b U j.val * _ = _
        ring
end
end Dp


namespace Dp
noncomputable section
open Finset

private theorem oneMass {h : ℕ} (T : Fin h → Finset ℕ) (G : (Fin h → ℕ) → ℂ)
    {j : Fin h} {a : ℕ} (ha : T j = {a}) (x : ℝ) :
    mass T (layer T G j x) = mass T G := by
  refine sum_congr rfl fun r hr => ?_
  have hmem : r j ∈ T j := Fintype.mem_piFinset.mp hr j
  have hu : Function.update r j a = r := Function.update_eq_self_iff.mpr
    (mem_singleton.mp (ha ▸ hmem : r j ∈ ({a} : Finset ℕ))).symm
  simp [layer, ha, hu, e_norm']

private theorem stepInterval {h b d s m : ℕ} (ho : OneStep)
    (T : Fin h → Finset ℕ) (G : (Fin h → ℕ) → ℂ) (hg : stable T d G) (j : Fin h)
    (x : ℝ) (hv : Valid b d m) (ht : T j = Ico s (s+m)) :
    ∑ l ∈ range b, mass T (layer T G j (((l:ℝ)+x)/b)) ^ (7/8:ℝ) ≤
      cost b * mass T G ^ (7/8:ℝ) := by
  let v (a : ℕ) (r : ↥(box T)) := G (Function.update r.val j a)
  have hp : ∀ a ∈ Ico s (s+m), ∀ c ∈ Ico s (s+m), HMod.hMod a d = HMod.hMod c d → v a = v c := by
    rw [← ht]
    intro a ha c hc hac
    funext r
    exact hg _ (memBox r.property ha) _ (memBox r.property hc) (proj_update rfl j hac)
  have hcol (y : ℝ) : mass T (layer T G j y) = energy (col (Ico s (s+m)) v y) := by
    rw [← ht]
    exact (sum_attach (box T) (fun r => ‖layer T G j y r‖^2)).symm
  have hm0 : 0 < m := by unfold Valid at hv; omega
  have hav : (m:ℝ)⁻¹ * (∑ a ∈ Ico s (s+m), energy (v a)) = mass T G := by
    have hsum (a : ℕ) : energy (v a) = ∑ r ∈ box T, ‖G (Function.update r j a)‖^2 :=
      sum_attach (box T) (fun r => ‖G (Function.update r j a)‖^2)
    simp only [hsum, ← ht]
    rw [sum_comm, swap_sum T j (fun r => ‖G r‖^2), nsmul_eq_mul,
      ht, Nat.card_Ico, Nat.add_sub_cancel_left,
      inv_mul_cancel_left₀ (by positivity : (m:ℝ) ≠ 0)]
    rfl
  simp only [hcol]
  rw [← hav]
  exact oneColumn ho hv v hp x

theorem steps {h b d : ℕ} (ho : OneStep) (hb : 100 ≤ b) (T : Fin h → Finset ℕ)
    (U : Finset (Fin h)) (hs : ∀ j ∈ U, ∃ a, T j = {a})
    (hl : ∀ j ∉ U, ∃ s m, Valid b d m ∧ T j = Finset.Ico s (s+m)) :
    MomentStep b d T U := by
  intro G hg j x
  by_cases hj : j ∈ U
  · obtain ⟨a,ha⟩ := hs j hj
    have hc : 1 ≤ cost b :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ b by omega)) (by norm_num)
    simp only [ite_eq_left hj, oneMass T G ha, sum_const, card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) hc)
      (Real.rpow_nonneg (mass_nonneg _ _) _)
  · obtain ⟨s,m,hv,ht⟩ := hl j hj
    rw [ite_eq_right hj,mul_one]
    exact stepInterval ho T G hg j x hv ht

end
end Dp

namespace Dp
open Finset
noncomputable section

theorem scaled_pairing {b h u : ℕ} (hb : 100 ≤ b) (hu : u ≤ h/10000) {B : ℝ} (hB : 0 < B)
    (A D : ℕ → ℝ) (hA : ∀ i, 0 ≤ A i) (hD : ∀ i, 0 ≤ D i)
    (hmax : ∀ i ∈ range (b^h), A i ≤ ((b^h:ℕ):ℝ)^(-(243/1000:ℝ)))
    (h2 : ∑ i ∈ range (b^h), (A i)^2 ≤ B*((b^h:ℕ):ℝ)^(1/50000:ℝ))
    (M : ℝ) (hm : 0 ≤ M)
    (hp : ∑ i ∈ range (b^h), D i ^ (7/4:ℝ) ≤ cost b ^ h * (b:ℝ)^u * M ^ (7/8:ℝ)) :
    ∑ i ∈ range (b^h), A i * D i ≤
      B^(3/7:ℝ) * ((b^h:ℕ):ℝ)^(-(1/3000:ℝ)) * Real.sqrt M := by
  rcases hm.eq_or_lt with h | hmpos
  · rw [← h,Real.zero_rpow (by norm_num),mul_zero] at hp
    rw [← h,Real.sqrt_zero,mul_zero]
    apply sum_nonpos
    intro i hi
    have hi' := (single_le_sum (f:=fun i => D i ^ (7/4:ℝ))
      (fun i _ => Real.rpow_nonneg (hD i) _) hi).trans hp
    have : D i = 0 := (hD i).eq_or_lt.elim Eq.symm (fun hh =>
      (hi'.not_gt (Real.rpow_pos_of_pos hh _)).elim)
    simp [this]
  have hh := Real.sqrt_pos.mpr hmpos
  have hs : ∑ i ∈ range (b^h), (D i / Real.sqrt M)^(7/4:ℝ) ≤
      ((b:ℝ)^(3/50:ℝ))^h * (b:ℝ)^u := by
    simp only [Real.div_rpow (hD _) hh.le,← sum_div]
    rw [div_le_iff₀ (by positivity),Real.sqrt_eq_rpow,← Real.rpow_mul hmpos.le,
      show (1/2:ℝ)*(7/4) = 7/8 by norm_num]
    exact hp
  have hn := pairing hb hu hB A (fun i => D i / Real.sqrt M)
    hA (fun i => div_nonneg (hD _) hh.le) hmax h2 hs
  simp only [← mul_div_assoc,← sum_div] at hn
  exact (div_le_iff₀ hh).mp hn

theorem conclude {b h d : ℕ} (hb : 100 ≤ b) (T : Fin h → Finset ℕ) (U : Finset (Fin h))
    (hu : U.card ≤ h/10000) (hd : ∀ j, ∀ a ∈ T j, a < b)
    (hn : ∀ j, (T j).Nonempty) (hs : MomentStep b d T U)
    (θ : Fin h → ℝ) (F : ℕ → ℂ) {B : ℝ} (hB : 0 < B)
    (hmax : ∀ i ∈ range (b^h), ‖ft (b^h) F i‖ ≤ ((b^h:ℕ):ℝ)^(-(243/1000:ℝ)))
    (h2 : ((b^h:ℕ):ℝ)⁻¹ * ∑ i ∈ range (b^h), ‖F i‖^2 ≤ B*((b^h:ℕ):ℝ)^(1/50000:ℝ)) :
    (((box T).card:ℝ)⁻¹ * ∑ z ∈ (box T).image (proj d),
      let fiber := (box T).filter (fun r => proj d r = z)
      (fiber.card:ℝ) * ‖(fiber.card:ℂ)⁻¹ * ∑ r ∈ fiber,
        F (vals b r) * e (∑ j, θ j * (r j:ℝ))‖ ^ 2) ^ (1 / 2 : ℝ) ≤
      B^(3/7:ℝ) * ((b^h:ℕ):ℝ)^(-(1/3000:ℝ)) := by
  have hb0 : 0 < b := by omega
  refine fromDual T (fun r => F (vals b r) * e (∑ j, θ j * (r j:ℝ))) (by positivity) ?_
  intro G hg
  apply (link hb T hd θ F G).trans
  rw [← parsevalFt (pow_pos hb0 _) F] at h2
  let G' := fun r => starRingEnd ℂ (G r)
  have hg' : stable T d G' := fun r hr s hs h => congrArg (starRingEnd ℂ) (hg r hr s hs h)
  apply scaled_pairing hb hu hB (fun i => ‖ft (b^h) F i‖)
    (fun i => ‖tr T b h (-θ) G' ((i:ℝ)/((b^h:ℕ):ℝ))‖)
    (fun i => norm_nonneg _) (fun i => norm_nonneg _) hmax h2 _
    (mul_nonneg (Nat.cast_nonneg _) (mass_nonneg _ _))
  have hh := tr_bound hn hb0 (-θ) U hs h le_rfl G' hg' 0
  have he : mass T G' = mass T G := by simp [mass,G']
  simpa only [allowance,pref_last,inter_univ,add_zero,he,Nat.cast_pow] using hh

end
end Dp

/- Iteration of the vector moment, following Yanqi Chen, Proposition 8. -/
theorem Dp.iterate (ho : Dp.OneStep) : (by
  classical
  exact let e_fn : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
  ∀ (b dstep : ℕ), (100 ≤ b ∧ dstep = 1) ∨ (101 ≤ b ∧ Odd b ∧ dstep = 2) →
    ∀ B₀ : ℝ, 0 < B₀ → ∃ C : ℝ, ∃ h₀ : ℕ, 0 < C ∧ 10000 ≤ h₀ ∧
      ∀ (h : ℕ) (U : Finset (Fin h)) (x₀ s m : Fin h → ℕ) (F : ℕ → ℂ) (θ : Fin h → ℝ),
        h₀ ≤ h → U.card ≤ h / 10000 →
        (∀ j : Fin h, j ∈ U → x₀ j < b) →
        (∀ j : Fin h, j ∉ U → s j + m j ≤ b ∧
          ((dstep = 1 ∧ (m j = b - 2 ∨ m j = b - 1 ∨ m j = b)) ∨
           (dstep = 2 ∧ ((Odd b ∧ (m j = b - 2 ∨ m j = b)) ∨
             (4001 ≤ b ∧ Odd b ∧ Odd (m j) ∧ b - 2 * (b / 50) ≤ m j ∧ m j ≤ b))))) →
        let X : ℕ := b ^ h
        (∀ j ∈ Finset.range X,
          ‖((X : ℂ)⁻¹) * ∑ x ∈ Finset.range X, F x * e_fn ((j : ℝ) * (x : ℝ) / (X : ℝ))‖ ≤
            (X : ℝ) ^ (-(243 / 1000 : ℝ))) →
        (((X : ℝ)⁻¹) * ∑ x ∈ Finset.range X, ‖F x‖ ^ 2 ≤ B₀ * (X : ℝ) ^ ((1 / 50000 : ℝ))) →
        let box : Finset (Fin h → ℕ) :=
          Fintype.piFinset (fun j : Fin h => if j ∈ U then {x₀ j} else Finset.Ico (s j) (s j + m j))
        let val : (Fin h → ℕ) → ℕ := fun d => ∑ j : Fin h, d j * b ^ (j : ℕ)
        let proj : (Fin h → ℕ) → (Fin h → ℕ) := fun d j => Nat.mod (d j) dstep
        (((box.card : ℝ)⁻¹) * ∑ z ∈ box.image proj,
          let fiber := box.filter (fun d => proj d = z)
          (fiber.card : ℝ) * ‖((fiber.card : ℂ)⁻¹) * ∑ d ∈ fiber,
            F (val d) * e_fn (∑ j : Fin h, θ j * (d j : ℝ))‖ ^ 2) ^ ((1 / 2 : ℝ)) ≤
          C * (X : ℝ) ^ (-(1 / 3000 : ℝ))) := by
  classical
  intro e_fn b d hd B hB
  refine ⟨B^(3/7:ℝ),10000,by positivity,le_rfl,?_⟩
  intro h U x₀ s m F θ _ hu hfix hfree X hmax h2 R V P
  have hb : 100 ≤ b := by omega
  let T := fun j : Fin h => if j ∈ U then ({x₀ j} : Finset ℕ) else Finset.Ico (s j) (s j+m j)
  have hc (j : Fin h) (hj : j ∉ U) : Dp.Valid b d (m j) := by
    have ht := (hfree j hj).2
    unfold Dp.Valid
    rcases ht with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Or.inl ⟨h₁,hb,h₂⟩
    · right
      refine ⟨h₁,?_⟩
      rcases h₂ with h₂ | h₂
      · exact Or.inl ⟨by omega,h₂⟩
      exact Or.inr h₂
  have hs : Dp.MomentStep b d T U := Dp.steps ho hb T U
    (fun j hj => ⟨x₀ j,ite_eq_left hj⟩)
    (fun j hj => ⟨s j,m j,hc j hj,ite_eq_right hj⟩)
  have hn (j : Fin h) : (T j).Nonempty := by
    by_cases hj : j ∈ U
    · simp [T,hj]
    have hv := hc j hj
    unfold Dp.Valid at hv
    exact ⟨s j,by simp only [T,ite_eq_right hj,Finset.mem_Ico];omega⟩
  have hlt (j : Fin h) (a : ℕ) (ha : a ∈ T j) : a < b := by
    by_cases hj : j ∈ U
    · simpa only [show a = x₀ j from by simpa [T,hj] using ha] using hfix j hj
    simp only [T,ite_eq_right hj,Finset.mem_Ico] at ha
    exact ha.2.trans_le (hfree j hj).1
  exact Dp.conclude hb T U hu hlt hn hs θ F hB hmax h2



theorem Conjectures.Goldbach.PcParityFiberConditionalBound : (by
  classical
  exact let e_fn : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
  ∀ (b dstep : ℕ), (100 ≤ b ∧ dstep = 1) ∨ (101 ≤ b ∧ Odd b ∧ dstep = 2) →
    ∀ B₀ : ℝ, 0 < B₀ → ∃ C : ℝ, ∃ h₀ : ℕ, 0 < C ∧ 10000 ≤ h₀ ∧
      ∀ (h : ℕ) (U : Finset (Fin h)) (x₀ s m : Fin h → ℕ) (F : ℕ → ℂ) (θ : Fin h → ℝ),
        h₀ ≤ h → U.card ≤ h / 10000 →
        (∀ j : Fin h, j ∈ U → x₀ j < b) →
        (∀ j : Fin h, j ∉ U → s j + m j ≤ b ∧
          ((dstep = 1 ∧ (m j = b - 2 ∨ m j = b - 1 ∨ m j = b)) ∨
           (dstep = 2 ∧ ((Odd b ∧ (m j = b - 2 ∨ m j = b)) ∨
             (4001 ≤ b ∧ Odd b ∧ Odd (m j) ∧ b - 2 * (b / 50) ≤ m j ∧ m j ≤ b))))) →
        let X : ℕ := b ^ h
        (∀ j ∈ Finset.range X,
          ‖((X : ℂ)⁻¹) * ∑ x ∈ Finset.range X, F x * e_fn ((j : ℝ) * (x : ℝ) / (X : ℝ))‖ ≤
            (X : ℝ) ^ (-(243 / 1000 : ℝ))) →
        (((X : ℝ)⁻¹) * ∑ x ∈ Finset.range X, ‖F x‖ ^ 2 ≤ B₀ * (X : ℝ) ^ ((1 / 50000 : ℝ))) →
        let box : Finset (Fin h → ℕ) :=
          Fintype.piFinset (fun j : Fin h => if j ∈ U then {x₀ j} else Finset.Ico (s j) (s j + m j))
        let val : (Fin h → ℕ) → ℕ := fun d => ∑ j : Fin h, d j * b ^ (j : ℕ)
        let proj : (Fin h → ℕ) → (Fin h → ℕ) := fun d j => Nat.mod (d j) dstep
        (((box.card : ℝ)⁻¹) * ∑ z ∈ box.image proj,
          let fiber := box.filter (fun d => proj d = z)
          (fiber.card : ℝ) * ‖((fiber.card : ℂ)⁻¹) * ∑ d ∈ fiber,
            F (val d) * e_fn (∑ j : Fin h, θ j * (d j : ℝ))‖ ^ 2) ^ ((1 / 2 : ℝ)) ≤
          C * (X : ℝ) ^ (-(1 / 3000 : ℝ))) := by
  exact Dp.iterate Conjectures.Goldbach.PcSingleStepFourierMoments
end SphMS
