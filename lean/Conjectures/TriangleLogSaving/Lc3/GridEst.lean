import Conjectures.TriangleLogSaving.Lc3.Fejer
import Conjectures.TriangleLogSaving.Lc3.Sample

noncomputable section
namespace LC3
open Finset
open scoped Classical

private lemma weighted_triangle {Q : ℕ} (K : Fin Q → ℝ) (hK : ∀ j, 0 ≤ K j)
    (hK' : ∑ j, K j = 1) (z r : ℂ) (w : Fin Q → ℂ) :
    ‖z-r*(∑ j, (K j:ℂ)*w j)‖ ≤ ∑ j, K j*‖z-r*w j‖ := by
  have hC : (∑ j, (K j:ℂ)) = 1 := by
    have hh := congrArg Complex.ofRealHom hK'
    rwa [map_sum,map_one] at hh
  have hs : (∑ j, (K j:ℂ)*(z-r*w j)) = z-r*(∑ j, (K j:ℂ)*w j) := by
    calc
      _ = (∑ j, (K j:ℂ)*z) - (∑ j, r*((K j:ℂ)*w j)) := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl (fun _ _ => by ring)
      _ = _ := by rw [← sum_mul,hC,one_mul,← mul_sum]
  rw [← hs]
  refine (norm_sum_le univ _).trans_eq ?_
  exact sum_congr rfl (fun j _ => by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hK j)])

private def gr (N n : ℕ) : ℂ := (Real.sqrt N:ℂ)/(Real.sqrt n:ℂ)

private lemma gr_norm (N n : ℕ) : ‖gr N n‖ = Real.sqrt N/Real.sqrt n := by
  rw [gr,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (Real.sqrt_nonneg _)]

private lemma gr_near (N n : ℕ) (hn : 0 < n) (hl : (N:ℝ)/4 ≤ n) : ‖gr N n‖ ≤ 2 := by
  rw [gr_norm]
  have hnn : 0 < (n:ℝ) := by exact_mod_cast hn
  apply (div_le_iff₀ (Real.sqrt_pos.2 hnn)).mpr
  calc
    Real.sqrt N ≤ Real.sqrt (4*(n:ℝ)) := Real.sqrt_le_sqrt (by linarith)
    _ = 2*Real.sqrt n := by rw [Real.sqrt_mul (by norm_num : 0 ≤ (4:ℝ))]; norm_num

private lemma gr_far (N n : ℕ) (hn : 1 ≤ n) : ‖gr N n‖ ≤ Real.sqrt N := by
  rw [gr_norm]
  have hnn : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have h1 : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt hnn
  exact div_le_self (Real.sqrt_nonneg _) h1

private lemma grid_density_bound {Q : ℕ} (K : Fin Q → ℝ) (hK : ∀ j, 0 ≤ K j)
    (hK' : ∑ j, K j = 1) (w : Fin Q → ℂ) (N n : ℕ)
    (χ : DirichletCharacter ℂ 73) (z : ℂ) (v : ℕ → ℂ)
    (hv : v n = ∑ j, (K j:ℂ)*w j) :
    ‖χ (n : ZMod 73)*z - liftF N χ v n‖ ≤
      ∑ j, K j * ‖z-gr N n*w j‖ := by
  have he : χ (n : ZMod 73)*z - liftF N χ v n =
     χ (n : ZMod 73)*(z-gr N n*(∑ j, (K j:ℂ)*w j)) := by
    rw [liftF,hv,gr]
    ring
  rw [he,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
    (weighted_triangle K hK hK' z (gr N n) w)

private theorem grid_core (N D T : ℕ) (hN : 100 ≤ N) (ht : 1 ≤ T)
    (d : ℝ) (hd : 0 < d)
    (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    (hs : ∀ n ∉ Icc (N/2) N, a n = 0)
    (w : Fin (200*T) → ℂ) (hw : ∀ j, ‖w j‖ ≤ 1)
    (hloc : ∀ n ∈ Icc 2 (N^43), ∀ j : Fin (200*T),
      ((N:ℝ)/4 ≤ n → n ≤ 2*N → (∀ m : ℕ, Nat.dist n m ≤ D → a n=a m) →
        (∃ m : ℤ, |u N n-(j.val:ℝ)/(200*T:ℕ)-m| < d) →
        ‖a n - gr N n*w j‖ ≤ 4*(D:ℝ)/N) ∧
      ((¬ ((N:ℝ)/4 ≤ n ∧ n ≤ 2*N)) →
        (∃ m : ℤ, |u N n-(j.val:ℝ)/(200*T:ℕ)-m| < 1/(1000*Real.log N)) →
        w j = 0)) :
    let Q := 200*T
    let e := 1/(1000*Real.log N)
    ∃ c : ℤ → ℂ, (∑ k ∈ Icc (-(Q:ℤ)) (Q:ℤ), ‖c k‖) ≤ 3*Real.sqrt Q ∧
       ∀ χ : DirichletCharacter ℂ 73, ∀ n ∈ Icc 2 (N^43),
       let b := ‖χ (n : ZMod 73)*a n - liftF N χ (spec N Q c) n‖
       ((((N:ℝ)/4 ≤ n ∧ n ≤ 2*N) → b ≤ 3 ∧
         ((∀ m : ℕ, Nat.dist n m ≤ D → a n=a m) →
           b ≤ 4*(D:ℝ)/N + 600*(1/(T*d))^398))) ∧
       ((¬ ((N:ℝ)/4 ≤ n ∧ n ≤ 2*N)) → b ≤ Real.sqrt N*200*(1/(T*e))^398) := by
  let Q := 200*T
  let e := 1/(1000*Real.log N)
  have hlog : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hepos : 0 < e := by dsimp only [e]; positivity
  obtain ⟨K,hK,hK',htail,hF⟩ := grid T ht
  obtain ⟨c,hc,hr⟩ := hF w hw
  refine ⟨c,hc,?_⟩
  intro χ n hn
  let angle := u N n
  let k (j : Fin Q) := K angle j
  let g (j : Fin Q) := ‖a n-gr N n*w j‖
  let b := ‖χ (n : ZMod 73)*a n - liftF N χ (spec N Q c) n‖
  have hb : b ≤ ∑ j : Fin Q, k j*g j :=
    grid_density_bound k (hK angle) (hK' angle) w N n χ (a n) (spec N Q c) (hr angle).symm
  have hn1 : 1 ≤ n := by have := (mem_Icc.mp hn).1; omega
  have hnn : 0 < n := by omega
  change (((N:ℝ)/4 ≤ n ∧ n ≤ 2*N) → b ≤ 3 ∧
        ((∀ m : ℕ, Nat.dist n m ≤ D → a n=a m) →
          b ≤ 4*(D:ℝ)/N + 600*(1/(T*d))^398)) ∧
      ((¬ ((N:ℝ)/4 ≤ n ∧ n ≤ 2*N)) →
         b ≤ Real.sqrt N*200*(1/(T*e))^398)
  constructor
  · intro hnear
    have hall (j : Fin Q) : g j ≤ 3 := by
      dsimp only [g]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      have hh := mul_le_mul_of_nonneg_left (hw j) (norm_nonneg (gr N n))
      linarith only [hh,ha n,gr_near N n hnn hnear.1]
    constructor
    · apply hb.trans
      calc
        _ ≤ ∑ j : Fin Q, k j * 3 := sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hall j) (hK angle j))
        _ = 3 := by rw [← sum_mul]; change (∑ j, K angle j)*3 = 3; rw [hK',one_mul]
    · intro hcst
      let A : ℝ := 4*(D:ℝ)/N
      let bad (j : Fin Q) : Prop := ∀ m : ℤ, d ≤ |angle-(j.val:ℝ)/Q-m|
      let z (j : Fin Q) := if bad j then k j else 0
      have hA : 0 ≤ A := by dsimp only [A]; positivity
      have hz : (∑ j : Fin Q, z j) ≤ 200*(1/(T*d))^398 := htail angle d hd
      have he (j : Fin Q) : k j*g j ≤ k j*A + 3*z j := by
        by_cases hj : bad j
        · rw [show z j = k j from ite_eq_left hj]
          have hk : 0 ≤ k j := hK angle j
          have hh := mul_le_mul_of_nonneg_left (hall j) hk
          have hp := mul_nonneg hk hA
          linarith only [hh,hp]
        · rw [show z j = 0 from ite_eq_right hj,mul_zero,add_zero]
          have hcj : ∃ m : ℤ, |angle-(j.val:ℝ)/Q-m| < d := by simpa [bad,not_le] using hj
          exact mul_le_mul_of_nonneg_left ((hloc n hn j).1 hnear.1 hnear.2 hcst hcj) (hK angle j)
      apply hb.trans
      calc
        _ ≤ ∑ j : Fin Q, (k j*A + 3*z j) := sum_le_sum (fun j _ => he j)
        _ = A+3*(∑ j : Fin Q, z j) := by
          rw [sum_add_distrib,← sum_mul,← mul_sum]
          change (∑ j, K angle j)*A + 3*(∑ j, z j) = _
          rw [hK',one_mul]
        _ ≤ _ := by
          dsimp only [A]
          linarith only [hz]
  · intro hfar
    have ha0 : a n = 0 := by
      apply hs n
      intro hm
      apply hfar
      obtain ⟨hl,hh⟩ := mem_Icc.mp hm
      have h1 : (N:ℝ) ≤ 2*(n:ℝ)+1 := by exact_mod_cast (show N ≤ 2*n+1 by omega)
      have hnR : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn1
      exact ⟨by linarith,by omega⟩
    let bad (j : Fin Q) : Prop := ∀ m : ℤ, e ≤ |angle-(j.val:ℝ)/Q-m|
    let z (j : Fin Q) := if bad j then k j else 0
    have hz : (∑ j : Fin Q, z j) ≤ 200*(1/(T*e))^398 := htail angle e hepos
    have he (j : Fin Q) : k j*g j ≤ Real.sqrt N*z j := by
      by_cases hj : bad j
      · rw [show z j = k j from ite_eq_left hj,mul_comm (Real.sqrt N)]
        apply mul_le_mul_of_nonneg_left _ (hK angle j)
        dsimp only [g]
        rw [ha0,zero_sub,norm_neg,norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hw j)).trans (gr_far N n hn1)
      · rw [show z j = 0 from ite_eq_right hj,mul_zero]
        have hcj : ∃ m : ℤ, |angle-(j.val:ℝ)/Q-m| < e := by simpa [bad,not_le] using hj
        have hwj : w j = 0 := (hloc n hn j).2 hfar hcj
        simp [g,ha0,hwj]
    apply hb.trans
    calc
      _ ≤ ∑ j : Fin Q, Real.sqrt N*z j := sum_le_sum (fun j _ => he j)
      _ = Real.sqrt N*(∑ j : Fin Q, z j) := by rw [mul_sum]
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _)

theorem grid_est (N D T : ℕ) (hN : 100≤N) (ht : 1≤T)
    (d : ℝ) (hd : 0<d) (hle : d≤1/(1000*Real.log N))
    (hδ : 400*(N:ℝ)*d*Real.log N ≤ D)
    (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖≤1)
    (hs : ∀ n ∉ Finset.Icc (N/2) N, a n=0) :
    let Q := 200*T
    let e := 1/(1000*Real.log N)
    ∃ c : ℤ → ℂ,
      (∑ k ∈ Finset.Icc (-(Q:ℤ)) (Q:ℤ), ‖c k‖) ≤ 3*Real.sqrt Q ∧
      ∀ χ : DirichletCharacter ℂ 73, ∀ n ∈ Finset.Icc 2 (N^43),
        let b := ‖χ (n : ZMod 73)*a n - liftF N χ (spec N Q c) n‖
        (((N:ℝ)/4 ≤ n ∧ n ≤ 2*N) → b ≤ 3 ∧
          ((∀ m : ℕ, Nat.dist n m ≤ D → a n=a m) → b ≤ 4*(D:ℝ)/N + 600*(1/(T*d))^398)) ∧
        ((¬ ((N:ℝ)/4 ≤ n ∧ n ≤ 2*N)) → b ≤ Real.sqrt N*200*(1/(T*e))^398) := by
  obtain ⟨w,hw,hws⟩ := sample N D (200*T) hN d hd hle hδ a ha hs
  apply grid_core N D T hN ht d hd a ha hs w hw
  intro n hn j
  simpa only [close,gr] using hws n hn j

end LC3
