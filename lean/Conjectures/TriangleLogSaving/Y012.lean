import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Finset

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.Y012 : ((∃ C : ℝ, 0 < C ∧
  ∀ (A0 CG T : ℝ) (n : ℕ) (γ : Fin n → ℝ),
    0 ≤ A0 → 0 ≤ CG → 2 ≤ T →
    (∀ j : Fin n, 0 < γ j) →
    (∀ u : ℝ, 0 ≤ u →
      ((Finset.univ.filter (fun j : Fin n => u ≤ γ j ∧ γ j < u + 1)).card : ℝ)
        ≤ A0 * Real.log (2 + u)) →
    (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin n × Fin n => T ≤ (γ p.1 + γ p.2) / 2 ∧ (γ p.1 + γ p.2) / 2 < 2 * T),
      CG * Real.rpow (1 + γ p.1 + γ p.2) (-3 / 2 : ℝ))
      ≤ C * CG * A0 ^ 2 * Real.sqrt T * (Real.log (2 * T)) ^ 2) ∧
(∀ A : ℝ, 0 < A → ∃ CA : ℝ, 0 < CA ∧
  ∀ (A0 CG U : ℝ) (n : ℕ) (γ : Fin n → ℝ),
    0 ≤ A0 → 0 ≤ CG → 4 ≤ U →
    (∀ j : Fin n, 0 < γ j) →
    (∀ u : ℝ, 0 ≤ u →
      ((Finset.univ.filter (fun j : Fin n => u ≤ γ j ∧ γ j < u + 1)).card : ℝ)
        ≤ A0 * Real.log (2 + u)) →
    (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin n × Fin n => U * (Real.log U) ^ 2 < (γ p.1 + γ p.2) / 2),
      Real.exp (-(γ p.1 + γ p.2) / U) * CG * Real.rpow (1 + γ p.1 + γ p.2) (-3 / 2 : ℝ))
      ≤ CA * CG * A0 ^ 2 * Real.rpow U (-A))) := by
  constructor
  ·
    refine ⟨256,by norm_num,?_⟩
    intro A C T n g ha hc ht hg hd
    have tp : 0 < T := by linarith
    let L := Real.log (2*T)
    have lp : 0 ≤ L := Real.log_nonneg (by linarith)
    let S := fun R : ℝ => univ.filter (fun i => g i ≤ R)
    let bin := fun k : ℕ => univ.filter (fun i => (k:ℝ) ≤ g i ∧ g i < (k:ℝ)+1)
    have cnt (R : ℝ) (hr : 1 ≤ R) (hR : R ≤ 4*T) :
        ((S R).card : ℝ) ≤ 4*R*A*L := by
      let I := range (⌊R⌋₊+1)
      have sub : S R ⊆ I.biUnion bin := by
        intro i hi
        have le := (mem_filter.mp hi).2
        refine mem_biUnion.mpr ⟨⌊g i⌋₊,mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono le)),?_⟩
        exact mem_filter.mpr ⟨mem_univ _,Nat.floor_le (hg _).le,Nat.lt_floor_add_one _⟩
      have m := (card_le_card sub).trans card_biUnion_le
      have co : ((S R).card : ℝ) ≤ ∑ k ∈ I, ((bin k).card:ℝ) := by exact_mod_cast m
      have ci : (I.card:ℝ) ≤ 2*R := by
        simp only [I,card_range,Nat.cast_add,Nat.cast_one]
        linarith [Nat.floor_le (by linarith : 0 ≤ R)]
      have b (k : ℕ) (hk : k ∈ I) : ((bin k).card:ℝ) ≤ A*(2*L) := by
        have h : (k:ℝ) ≤ R := (Nat.le_floor_iff (by linarith : 0 ≤ R)).mp
          (Nat.le_of_lt_succ (mem_range.mp hk))
        refine (hd k (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ ha)
        unfold L
        rw [two_mul,← Real.log_mul (by positivity : 2*T ≠ 0) (by positivity : 2*T ≠ 0)] <;> try ring
        exact Real.log_le_log (by positivity) (by nlinarith)
      refine co.trans ((sum_le_sum b).trans ?_)
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right ci (by positivity : 0 ≤ A*(2*L))).trans_eq (by ring)

    let P := (univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
      T ≤ (g p.1+g p.2)/2 ∧ (g p.1+g p.2)/2 < 2*T)
    have sub : P ⊆ S (4*T) ×ˢ S (4*T) := by
      intro p hp
      obtain ⟨h,l⟩ := (mem_filter.mp hp).2
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,by linarith [hg p.2]⟩,
        mem_filter.mpr ⟨mem_univ _,by linarith [hg p.1]⟩⟩
    have cn : (P.card:ℝ) ≤ 256 * A^2 * L^2 * (T*Real.sqrt T)*Real.sqrt T := by
      have m := card_le_card sub
      rw [card_product] at m
      have b := cnt (4*T) (by linarith) le_rfl
      have v := mul_le_mul b b (by positivity) (by positivity)
      have c := Nat.cast_le (α:=ℝ) |>.mpr m
      push_cast at c
      rw [show 256 * A^2 * L^2 * (T*Real.sqrt T)*Real.sqrt T =
          256 * A^2 * L^2 * T * (Real.sqrt T)^2 by ring,Real.sq_sqrt tp.le]
      linarith only [c,v]
    have pp : 0 < Real.sqrt T := by positivity
    have pt (p : Fin n × Fin n) (hp : p ∈ P) :
        C * Real.rpow (1+g p.1+g p.2) (-3/2:ℝ) ≤ C * (T * Real.sqrt T)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ hc
      refine (Real.rpow_le_rpow_of_nonpos tp (show T ≤ 1+g p.1+g p.2 by
        linarith [(mem_filter.mp hp).2.1]) (by norm_num : (-3/2:ℝ) ≤ 0)).trans_eq ?_
      rw [show (-3/2:ℝ) = -(1+1/2) by norm_num,Real.rpow_neg tp.le,Real.rpow_add tp,
        Real.rpow_one,Real.sqrt_eq_rpow]
    refine (sum_le_sum pt).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right cn (show 0 ≤ C*(T*Real.sqrt T)⁻¹ by positivity)).trans_eq ?_
    unfold L
    field_simp
    <;> ring
  · intro a pa
    let K := Real.exp ((a+4)^2)
    have kp : 0 < K := Real.exp_pos _
    refine ⟨400*K,by positivity,?_⟩
    intro A C U n g ha hc hu hg hd
    have pu : 0 < U := by linarith
    let E := fun x : ℝ => Real.exp (-x/(4*U))
    let W := fun i => Real.exp (-g i/(2*U))
    have ep (x : ℝ) : 0 < E x := Real.exp_pos _
    have wp (i : Fin n) : 0 < W i := Real.exp_pos _
    have geom (m : ℕ) : (∑ k ∈ range m, E k) ≤ (4*U+1)*(1-E m) := by
      induction m with
      | zero => simp [E]
      | succ k ih =>
        have r : (4*U+1)*E (↑(k+1:ℕ)) ≤ 4*U*E k := by
          unfold E
          push_cast
          rw [show -(k+1:ℝ)/(4*U) = -k/(4*U) - 1/(4*U) by ring,Real.exp_sub,
            ← mul_div_assoc,div_le_iff₀ (Real.exp_pos _)]
          have e : 4*U+1 ≤ 4*U*Real.exp (1/(4*U)) := by
            have l := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/(4*U))) (by positivity : 0 ≤ 4*U)
            rwa [mul_add,mul_one_div_cancel (by positivity),mul_one,add_comm] at l
          linarith only [mul_le_mul_of_nonneg_right e (Real.exp_pos (-(k:ℝ)/(4*U))).le]
        rw [sum_range_succ]
        linarith only [ih,r]
    let b := fun i => ⌊g i⌋₊
    let M := univ.sup b + 1
    have bound : (∑ i, W i) ≤ 20*A*U^2 := by
      have hm : ∀ i ∈ univ, b i ∈ range M := fun i hi =>
        mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=b) hi))
      rw [← sum_fiberwise_of_maps_to hm]
      calc
        _ ≤ ∑ k ∈ range M, (A*(4*U))*E k := by
          apply sum_le_sum
          intro k _
          let D := univ.filter (fun i => b i = k)
          have lo (i : Fin n) (hi : i ∈ D) : (k:ℝ) ≤ g i := by
            rw [← (mem_filter.mp hi).2]
            exact Nat.floor_le (hg i).le
          have sub : D ⊆ univ.filter (fun i => (k:ℝ) ≤ g i ∧ g i < (k:ℝ)+1) := by
            intro i hi
            refine mem_filter.mpr ⟨mem_univ _,lo i hi,?_⟩
            rw [← (mem_filter.mp hi).2]
            exact Nat.lt_floor_add_one _
          have dc : (D.card:ℝ) ≤ A*(4*U*Real.exp (k/(4*U))) := by
            refine (Nat.cast_le.mpr (card_le_card sub)).trans ((hd k (by positivity)).trans
              (mul_le_mul_of_nonneg_left ?_ ha))
            have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (k/(4*U))) (by positivity : 0 ≤ 4*U)
            rw [mul_add,mul_div_cancel₀ _ (by positivity)] at e
            linarith [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 2+k)]
          have we (i : Fin n) (hi : i ∈ D) : W i ≤ Real.exp (-(k:ℝ)/(2*U)) :=
            Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (lo i hi)) (by positivity))
          refine (sum_le_sum we).trans ?_
          rw [sum_const,nsmul_eq_mul]
          refine (mul_le_mul_of_nonneg_right dc (Real.exp_pos _).le).trans_eq ?_
          rw [← mul_assoc, mul_assoc (A*(4*U)),← Real.exp_add]
          unfold E
          congr 2
          ring
        _ ≤ _ := by
          rw [← mul_sum]
          refine (mul_le_mul_of_nonneg_left ((geom M).trans (show (4*U+1)*(1-E M) ≤ 5*U by
            nlinarith [ep M])) (by positivity : 0 ≤ A*(4*U))).trans_eq (by ring)
    let R := K * U^(-(a+4)) * C
    have rp : 0 ≤ R := by unfold R;positivity
    let P := (univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
      U*(Real.log U)^2 < (g p.1+g p.2)/2)
    have est (p : Fin n × Fin n) (hp : p ∈ P) :
        Real.exp (-(g p.1+g p.2)/U)*C * Real.rpow (1+g p.1+g p.2) (-3/2:ℝ)
          ≤ R * (W p.1*W p.2) := by
      have r : Real.rpow (1+g p.1+g p.2) (-3/2:ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hg p.1,hg p.2]) (by norm_num)
      refine (mul_le_of_le_one_right (by positivity) r).trans ?_
      unfold R
      rw [mul_right_comm _ C]
      apply mul_le_mul_of_nonneg_right _ hc
      unfold K W
      rw [Real.rpow_def_of_pos pu,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      have h := (mem_filter.mp hp).2
      have g1 : (Real.log U)^2 ≤ (g p.1+g p.2)/2/U :=
        (le_div_iff₀ pu).mpr (by linarith)
      have g2 : -(g p.1+g p.2)/U =
          -g p.1/(2*U) + -g p.2/(2*U) - (g p.1+g p.2)/2/U := by ring
      linarith only [g2,g1,sq_nonneg (a+4-Real.log U),sq_nonneg (a+4),sq_nonneg (Real.log U)]
    refine (sum_le_sum est).trans ?_
    have e : P ⊆ (univ ×ˢ univ) := filter_subset _ _
    refine (sum_le_sum_of_subset_of_nonneg e (fun p _ _ =>
      mul_nonneg rp (mul_nonneg (wp _).le (wp _).le))).trans ?_
    rw [← mul_sum,sum_product]
    simp only [← mul_sum,← sum_mul]
    have w0 : 0 ≤ ∑ i, W i := sum_nonneg (fun i _ => (wp i).le)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul bound bound w0 (by positivity)) rp).trans_eq ?_
    unfold R
    change K * U^(-(a+4)) * C * (20*A*U^2*(20*A*U^2)) = 400*K*C*A^2*U^(-a)
    rw [show -(a+4) = -a + -(4:ℝ) by ring,Real.rpow_add pu,Real.rpow_neg pu.le (4:ℝ),
      show U^(4:ℝ) = U^(4:ℕ) by norm_cast]
    field_simp
    <;> ring
