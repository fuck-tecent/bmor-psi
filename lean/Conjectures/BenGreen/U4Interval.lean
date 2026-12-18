import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Polynomial
open scoped Real
namespace IntervalWeights
noncomputable section

variable {p n k r s : ℕ} [Fact p.Prime]
abbrev V (p n : ℕ) := Fin n → ZMod p

omit [Fact p.Prime] in
lemma sin_pos (hp : 5 ≤ p) : 0 < Real.sin (π / p) := by
  have hp' : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (div_lt_self Real.pi_pos hp')

lemma spacing (hp : 5 ≤ p) {a b : ZMod p} (hab : a ≠ b) :
    2 * Real.sin (π / p) ≤ ‖ZMod.stdAddChar a - ZMod.stdAddChar b‖ := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  let j := (a-b).val
  have hj : 1 ≤ (j:ℝ) := by
    have h : (a-b).val ≠ 0 := by simpa using sub_ne_zero.mpr hab
    exact_mod_cast (show 1 ≤ j by unfold j; omega)
  have hk : (j:ℝ) + 1 ≤ p := by exact_mod_cast (show j+1 ≤ p from (a-b).val_lt)
  let θ := π * j / p
  have hlo : π / p ≤ θ := div_le_div_of_nonneg_right
    (le_mul_of_one_le_right Real.pi_pos.le hj) hp0.le
  have hhi : π / p ≤ π - θ := by
    rw [le_sub_iff_add_le,← add_div,div_le_iff₀ hp0]
    linarith [mul_le_mul_of_nonneg_left hk Real.pi_pos.le]
  have hs : Real.sin (π / p) ≤ Real.sin θ := by
    have hnon : -(π / 2) ≤ π / p := by
      exact le_trans (by linarith [Real.pi_pos] : -(π/2) ≤ 0) (by positivity)
    by_cases h : θ ≤ π / 2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two hnon h hlo
    · rw [← Real.sin_pi_sub θ]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two hnon (by linarith) hhi
  have he : ZMod.stdAddChar a - ZMod.stdAddChar b =
      (ZMod.stdAddChar (a-b)-1) * ZMod.stdAddChar b := by
    rw [sub_mul,one_mul,← AddChar.map_add_eq_mul,sub_add_cancel]
  rw [he,norm_mul,show ‖ZMod.stdAddChar b‖ = 1 by simp [ZMod.stdAddChar_apply],mul_one,
    ZMod.stdAddChar_apply,ZMod.toCircle_apply]
  have hx : 2 * (π:ℂ) * Complex.I * (↑j:ℂ) / p = Complex.I * (↑(2 * θ):ℂ) := by
    unfold θ
    push_cast
    ring
  rw [hx,Complex.norm_exp_I_mul_ofReal_sub_one,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)).trans (le_abs_self _)

lemma lagrange (hp : 5 ≤ p) (hs : 1 ≤ s) (A : Finset (ZMod p)) (ha : A.card = s)
    (v : ZMod p → ZMod p) (hv : Function.Injective v)
    (P : ℂ[X]) (hdeg : P.degree < s) (hP : P.eval 1 = 1) :
    ∃ i ∈ A, Real.sin (π / p)^(s-1) / s ≤ ‖P.eval (ZMod.stdAddChar (v i))‖ := by
  let w := fun i => ZMod.stdAddChar (v i)
  let b := Real.sin (π / p)
  have hb : 0 < b := sin_pos hp
  have hs' : 0 < (s:ℝ) := by positivity
  have hi : Function.Injective w := ZMod.injective_stdAddChar.comp hv
  have hl (i : ZMod p) (hi : i ∈ A) :
      ‖(Lagrange.basis A w i).eval 1‖ ≤ (b⁻¹)^(s-1) := by
    rw [Lagrange.basis,eval_prod,norm_prod]
    calc
      _ ≤ ∏ _j ∈ A.erase i, b⁻¹ := by
        refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => ?_
        have he : 2*b ≤ ‖w i - w j‖ := spacing hp (hv.ne (mem_erase.mp hj).1.symm)
        have hu : ‖(1:ℂ) - w j‖ ≤ 2 := (norm_sub_le _ _).trans (by
          simp [w,ZMod.stdAddChar_apply]; norm_num)
        rw [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,eval_C,norm_mul,norm_inv,
          inv_mul_eq_div,div_le_iff₀ (lt_of_lt_of_le (by positivity) he),inv_mul_eq_div,
          le_div_iff₀ hb]
        exact (mul_le_mul_of_nonneg_right hu hb.le).trans he
      _ = _ := by rw [prod_const,card_erase_of_mem hi,ha]
  by_contra! h
  have hd : P.degree < A.card := by rwa [ha]
  have hx := congrArg (fun Q : ℂ[X] => Q.eval 1) (Lagrange.eq_interpolate hi.injOn hd)
  simp only [hP,Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C] at hx
  have hg : (1:ℝ) < 1 := calc
    _ = ‖∑ i ∈ A, P.eval (w i) * (Lagrange.basis A w i).eval 1‖ := by rw [← hx,norm_one]
    _ ≤ _ := norm_sum_le _ _
    _ < ∑ _i ∈ A, (s:ℝ)⁻¹ := by
      refine sum_lt_sum_of_nonempty (card_pos.mp (by omega)) fun i hi => ?_
      rw [norm_mul]
      calc
        _ ≤ ‖P.eval (w i)‖ * (b⁻¹)^(s-1) :=
          mul_le_mul_of_nonneg_left (hl i hi) (norm_nonneg _)
        _ < (b^(s-1) / s) * (b⁻¹)^(s-1) := mul_lt_mul_of_pos_right (h i hi) (by positivity)
        _ = _ := by rw [inv_pow]; field_simp
    _ = 1 := by rw [sum_const,nsmul_eq_mul,ha,mul_inv_cancel₀ hs'.ne']
  exact (lt_irrefl _ hg)

def row (L : V p k →ₗ[ZMod p] V p n) (i : Fin n) : V p k :=
  fun j => L (Pi.single j 1) i

lemma expand (L : V p k →ₗ[ZMod p] V p n) (i : Fin n) (y : V p k) :
    (∑ j, row L i j * y j) = L y i := by
  have he : (∑ j, y j • (Pi.single j 1 : V p k)) = y := by
    ext j
    simp [Pi.single_apply]
  conv => rhs; rw [← he]
  simp only [map_sum,Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

def ft (w : V p k → ℂ) (z : V p k) :=
  ∑ y, w y * ZMod.stdAddChar (-(∑ j, z j * y j))

def poly (w : V p k → ℂ) (x : V p k → ZMod p) : ℂ[X] :=
  ∑ y, C (w y) * X ^ (x y).val

lemma poly_degree {w : V p k → ℂ} {x : V p k → ZMod p}
    (hx : ∀ y, w y ≠ 0 → (x y).val < s) : (poly w x).degree < s := by
  refine (degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (by simp)).mpr fun y _ => ?_
  by_cases hw : w y = 0
  · simp [hw]
  · exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast hx y hw)

lemma eval_poly (w : V p k → ℂ) (a : V p n) (L : V p k →ₗ[ZMod p] V p n)
    (i : Fin n) (t : ZMod p) :
    ‖(poly w (fun y => a i + L y i)).eval (ZMod.stdAddChar (-t))‖ =
      ‖ft w (t • row L i)‖ := by
  have he : (poly w (fun y => a i + L y i)).eval (ZMod.stdAddChar (-t)) =
      ZMod.stdAddChar (-(t * a i)) * ft w (t • row L i) := by
    rw [poly,eval_finsetSum,ft,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [eval_mul,eval_C,eval_pow,eval_X,← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,
      ZMod.natCast_zmod_val,mul_left_comm (ZMod.stdAddChar _),← AddChar.map_add_eq_mul]
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,expand]
    congr 2
    ring
  rw [he,norm_mul]
  simp [ZMod.stdAddChar_apply]

lemma bad (hp : 5 ≤ p) (hs : 1 ≤ s) (w : V p k → ℂ)
    (a : V p n) (L : V p k →ₗ[ZMod p] V p n) (i : Fin n)
    (hw : ∑ y, w y = 1) (hx : ∀ y, w y ≠ 0 → (a i + L y i).val < s)
    {c : ZMod p} (hc : c ≠ 0) :
    (univ.filter (fun t : ZMod p =>
      ‖ft w (c • t • row L i)‖ < Real.sin (π / p)^(s-1) / s)).card ≤ s-1 := by
  by_contra! h
  have hn : ∀ N : ℕ, s-1 < N → s ≤ N := by omega
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq (hn _ h)
  let P := poly w (fun y => a i + L y i)
  have hP : P.eval 1 = 1 := by simp [P,poly,eval_finsetSum,hw]
  have hv : Function.Injective (fun t => -(c*t)) := fun _ _ he =>
    mul_left_cancel₀ hc (neg_injective he)
  obtain ⟨t,ht,he⟩ := lagrange hp hs A ha _ hv P (poly_degree hx) hP
  unfold P at he
  rw [eval_poly,mul_smul] at he
  exact (not_lt_of_ge he) ((mem_filter.mp (hA ht)).2)

lemma pick (L : V p k →ₗ[ZMod p] V p n) (hL : Function.Injective L) :
    ∃ I : Finset (Fin n), k ≤ I.card ∧
      ∀ i ∈ I, ∃ y, L y i ≠ 0 ∧ ∀ j ∈ I, j ≠ i → L y j = 0 := by
  classical
  let sep := fun I : Finset (Fin n) => ∀ x y, (∀ i ∈ I, L x i = L y i) → x = y
  let T := univ.filter sep
  have ht : T.Nonempty := by
    refine ⟨univ,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    exact fun x y h => hL (funext fun i => h i (mem_univ _))
  obtain ⟨I,hI,hmin⟩ := T.exists_min_image card ht
  have hsep := (mem_filter.mp hI).2
  refine ⟨I,?_,?_⟩
  · have hi : Function.Injective (fun x => fun i : I => L x i) :=
      fun x y he => hsep x y (fun i h => congrFun he ⟨i,h⟩)
    have hc := Fintype.card_le_of_injective _ hi
    simp [ZMod.card] at hc
    exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hc
  · intro i hi
    have hn : ¬ sep (I.erase i) := fun h =>
      (not_le.mpr (card_erase_lt_of_mem hi)) (hmin _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    unfold sep at hn
    push Not at hn
    obtain ⟨x,y,he,hne⟩ := hn
    refine ⟨x-y,?_,?_⟩
    · rw [map_sub,Pi.sub_apply,sub_ne_zero]
      exact fun eq => hne (hsep x y fun j hj => by
        by_cases h : j = i
        · rwa [h]
        exact he j (mem_erase.mpr ⟨h,hj⟩))
    · intro j hj h
      rw [map_sub,Pi.sub_apply,sub_eq_zero]
      exact he j (mem_erase.mpr ⟨h,hj⟩)

lemma lines (L : V p k →ₗ[ZMod p] V p n) (hL : Function.Injective L)
    (G : V p k → ℝ) (hg : ∀ z, 0 ≤ G z)
    (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ i, b ≤ ∑ t ∈ univ.erase (0 : ZMod p), G (t • row L i)) :
    (k:ℝ) * b ≤ ∑ z ∈ univ.erase (0 : V p k), G z := by
  obtain ⟨I,hk,hh⟩ := pick L hL
  let A := I ×ˢ univ.erase (0 : ZMod p)
  let e := fun z : Fin n × ZMod p => z.2 • row L z.1
  have he (i : Fin n) (t : ZMod p) (y : V p k) :
      ∑ j, e (i,t) j * y j = t * L y i := by
    simp only [e,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,expand]
  have hi : Set.InjOn e A := by
    rintro ⟨i,t⟩ h1 ⟨j,u⟩ h2 eq
    obtain ⟨h1,ht⟩ := mem_product.mp h1
    obtain ⟨h2,_⟩ := mem_product.mp h2
    obtain ⟨y,hy,hy'⟩ := hh i h1
    have hw := he i t y
    rw [eq,he] at hw
    have hji : j = i := by
      by_contra hne
      rw [hy' j h2 hne,mul_zero] at hw
      exact mul_ne_zero (mem_erase.mp ht).1 hy hw.symm
    subst j
    rw [mul_right_cancel₀ hy hw]
  have hn : A.image e ⊆ univ.erase (0 : V p k) := by
    intro z hz
    obtain ⟨⟨i,t⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨h1,ht⟩ := mem_product.mp h
    obtain ⟨y,hy,_⟩ := hh i h1
    refine mem_erase.mpr ⟨fun eq => ?_,mem_univ _⟩
    have hw := he i t y
    rw [eq] at hw
    exact mul_ne_zero (mem_erase.mp ht).1 hy (by simpa using hw.symm)
  calc
    _ ≤ (I.card:ℝ) * b := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hb
    _ = ∑ _i ∈ I, b := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ z ∈ A, G (e z) := by
      rw [sum_product]
      exact sum_le_sum fun i _ => h i
    _ ≤ _ := sum_le_sum_of_injOn e hi hn (fun _ _ => le_rfl) (fun z _ _ => hg z)

end
end IntervalWeights
open IntervalWeights

theorem Conjectures.BenGreen.U4Interval : (
by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ r s n k : ℕ, 1 ≤ r → 1 ≤ s → 2*r*(s-1) ≤ p-1 → 0 < k →
    let V := Fin n → ZMod p
    let Y := Fin k → ZMod p
    ∀ (a : V) (L : Y →ₗ[ZMod p] V), Function.Injective L →
    ∀ (c : Fin r → ZMod p) (w : Fin r → Y → ℂ), (∀ j, c j ≠ 0) → (∀ j, (∑ y, w j y) = 1) →
    (∀ j y, w j y ≠ 0 → ∀ i, (a i + L y i).val < s) →
    let F := fun (j : Fin r) (z : Y) => ∑ y : Y, w j y * ZMod.stdAddChar (-(∑ i, z i * y i))
    let γ := (Real.sin (Real.pi / p))^(s-1) / s
    (k : ℝ) * ((p : ℝ)-1) * γ^(2*r) / 2 ≤ ∑ z ∈ (Finset.univ : Finset Y).erase 0, ∏ j, ‖F j (c j • z)‖^2) := by
  intro p _ hp r s n k _ hs hsize _ V Y a L hL c w hc hw hx F γ
  have hγ : 0 ≤ γ := div_nonneg (pow_nonneg (sin_pos hp).le _) (by positivity)
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  let G := fun z : Y => ∏ j, ‖F j (c j • z)‖^2
  have hG (z : Y) : 0 ≤ G z := prod_nonneg (fun _ _ => sq_nonneg _)
  rw [mul_assoc, mul_div_assoc]
  refine lines L hL G hG _ (by have := sub_nonneg.mpr hp'; positivity) ?_
  intro i
  let B := fun j : Fin r => univ.filter (fun t : ZMod p => ‖F j (c j • t • row L i)‖ < γ)
  let T := univ.erase (0 : ZMod p)
  let A := T \ univ.biUnion B
  have hb : (univ.biUnion B).card ≤ r * (s-1) := by
    simpa only [card_univ,Fintype.card_fin] using
      card_biUnion_le_card_mul univ B (s-1) (fun j _ =>
        bad hp hs (w j) a L i (hw j) (fun y hy => hx j y hy i) (hc j))
  have ha : ((p:ℝ)-1) / 2 ≤ A.card := by
    have ht : T.card = p-1 := by simp [T,ZMod.card]
    have hn : T.card ≤ A.card + (univ.biUnion B).card := card_le_card_sdiff_add_card
    rw [mul_assoc] at hsize
    have hu : p ≤ 2*A.card+1 := by omega
    have hcast : (p:ℝ) ≤ 2*(A.card:ℝ)+1 := by exact_mod_cast hu
    linarith
  calc
    _ = ((p:ℝ)-1)/2 * γ^(2*r) := by ring
    _ ≤ (A.card:ℝ) * γ^(2*r) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = ∑ _t ∈ A, ∏ _j : Fin r, γ^2 := by
      rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,sum_const,nsmul_eq_mul]
    _ ≤ ∑ t ∈ A, G (t • row L i) := by
      refine sum_le_sum fun t ht => prod_le_prod₀ (fun _ _ => sq_nonneg _) fun j hj => ?_
      apply pow_le_pow_left₀ hγ
      exact le_of_not_gt fun h => (mem_sdiff.mp ht).2
        (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => hG _)
