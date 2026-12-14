import Conjectures.Goldbach.AntoQuatThreeSevenAllspaceOddprimeIffConjecture.Q37SelbergDiscrete
import Conjectures.Goldbach.AntoQuatThreeSevenAllspaceOddprimeIffConjecture.Q37Progression
import Conjectures.Goldbach.AntoQuatThreeSevenAllspaceOddprimeIffConjecture.Q37Window
import New.Main
import Conjectures.Goldbach.AntoQuatThreeSevenAllspaceOddprimeIffConjecture.Q37PowerCut
import Conjectures.Goldbach.AntoQuatThreeSevenAllspaceOddprimeIffConjecture.Q37RightClass
import Conjectures.Goldbach.AntoQuatThreeSevenAllspaceOddprimeIffConjecture.Q37FirstBV
import Conjectures.Goldbach.AntoQuatThreeSevenAllspaceOddprimeIffConjecture.Q37Cells
import Conjectures.Goldbach.AntoQuatThreeSevenAllspaceOddprimeIffConjecture.Q37Geom
import Conjectures.Goldbach.AntoQuatThreeSevenAllspaceOddprimeIffConjecture.Q37Cq
import Conjectures.Goldbach.AntoQuatThreeSevenAllspaceOddprimeIffConjecture.Q37Extract
import Conjectures.Goldbach.AntoQuatThreeSevenAllspaceOddprimeIffConjecture.Q37Arch
import Conjectures.Goldbach.AntoQuatThreeSevenAllspaceOddprimeIffConjecture.Q37Minor
import Conjectures.Goldbach.AntoQuatThreeSevenAllspaceOddprimeIffConjecture.Q37Major
import Conjectures.Goldbach.AntoQuatThreeSevenAllspaceOddprimeIffConjecture.Q37Approx

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,7,21).
-- Short character sums adapted from goldbach-proofs 7e36bd867,
-- SingleNGeneral2sEnergyGrh (SelbergExplicitCore, SelbergGrhMeanSquare) and
-- alexivy, KcOmegaVeryShortAsymptotic (MinorArcsChar, MinorArcs).

namespace Q37
open Finset
open scoped Classical
noncomputable section

theorem shortProgressionMoment :
    ∃ C : ℝ, 0 < C ∧ ∀ (r q : ℕ) [NeZero q] [NeZero (r*q)] (H X j : ℕ)
      (I : Finset ℕ) (b : ℕ → ℤ), 0 < r → 1000 ≤ X → r*q ≤ X → 1 ≤ r*H →
      r*H ≤ X / 100 → Set.InjOn b I →
      (∀ i ∈ I, IsUnit ((b i - (r:ℤ)*j : ℤ) : ZMod (r*q))) →
      (∀ i ∈ I, b i - (r:ℤ)*(H+1) ∈
        Finset.Icc ((X / 4 : ℕ) : ℤ) ((2 * X - 1 : ℕ) : ℤ)) →
      ∑ i ∈ I, ((∑ t ∈ (Icc 1 H).filter (fun t : ℕ => (t : ZMod q) = j),
        ArithmeticFunction.vonMangoldt (b i - (r:ℤ)*t).toNat) -
          (↑(r*H) : ℝ)/(r*q).totient)^2 ≤
        C * (↑(r*H) : ℝ) * X * (Real.log (4 * X + 2 : ℝ)) ^ 6 := by
  obtain ⟨C,hC,hS⟩ := selberg_imprimitive_discrete_L2 (New.zeros_on_line New.grh)
  refine ⟨C,hC,?_⟩
  intro r q _ _ H X j I b hr hX hq h1 hH hi ha hc
  have hb (i) (h : i ∈ I) : 0 ≤ b i - (r:ℤ)*(H+1) :=
    (Int.natCast_nonneg _).trans (Finset.mem_Icc.mp (hc i h)).1
  exact progressionEnergy I hr j b ArithmeticFunction.vonMangoldt hb hi ha hH hc _
    (fun χ => hS (r*q) χ X (r*H) hX hq h1 hH)

theorem shortProgressionMoment_window :
    ∃ C : ℝ, 0 < C ∧ ∀ (D r q : ℕ) [NeZero q] [NeZero (r*q)] (c : ℤ)
      (N H j : ℕ) (I : Finset ℕ), 0 < D → 0 < r → 0 < H → 1000 ≤ D*N →
      100*c.natAbs ≤ D*N → 100*(r*(H+1)) ≤ D*N → r*q ≤ D*N →
      (∀ i ∈ I, IsUnit ((c + (D:ℤ)*(i:ℤ) - (r:ℤ)*j : ℤ) : ZMod (r*q))) →
      (∀ i ∈ I, 3*(N:ℤ) ≤ 4*(i:ℤ) ∧ (i:ℤ) ≤ 5*(N:ℤ)) →
      ∑ i ∈ I, ((∑ t ∈ (Icc 1 H).filter (fun t : ℕ => (t : ZMod q) = j),
        ArithmeticFunction.vonMangoldt (c + (D:ℤ)*(i:ℤ) - (r:ℤ)*t).toNat) -
          (↑(r*H) : ℝ)/(r*q).totient)^2 ≤
        C * (↑(r*H) : ℝ) * (selbergScale D N : ℝ) *
          (Real.log (4 * (selbergScale D N : ℝ) + 2)) ^ 6 := by
  obtain ⟨C,hC,hS⟩ := shortProgressionMoment
  refine ⟨C,hC,?_⟩
  intro D r q _ _ c N H j I hD hr hH hX hc hh hq ha hu
  have hL := scale_left D N
  have hHr : 1 ≤ r * H := Nat.mul_pos hr hH
  have hbig : r * H ≤ selbergScale D N / 100 := by rw [Nat.mul_add, Nat.mul_one] at hh; omega
  exact hS r q H (selbergScale D N) j I (fun i => c+(D:ℤ)*(i:ℤ))
    hr (hX.trans hL) (hq.trans hL) hHr hbig ((base_inj hD c).comp (Nat.cast_injective (R := ℤ))).injOn ha
    (fun i hi => shift_range hX hc hh (hu i hi).1 (hu i hi).2)

end
end Q37


-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,7,21).

namespace Q37
open Q37MaxCore Finset Filter ArithmeticFunction
open scoped Classical
noncomputable section

def APbudget (D A N H : ℕ) (U K C : ℝ) : ℝ :=
  (H:ℝ) * (U * (K * Real.sqrt (6*(D*N):ℝ))) +
    Real.sqrt ((5*(N:ℝ)*U^2) *
      (C * (↑(D*A*H) : ℝ) * (selbergScale D N : ℝ) *
        (Real.log (4 * (selbergScale D N : ℝ) + 2)) ^ 6))

lemma centeringBounds (D r N H q n t : ℕ) (c : ℤ)
    (h0 : 1000 ≤ D*N) (hc : 100*c.natAbs ≤ D*N)
    (hh : 100*(r*(H+1)) ≤ D*N) (hq : 100*(r*q) ≤ D*N)
    (hi : 3*(N:ℤ) ≤ 4*(n:ℤ) ∧ (n:ℤ) ≤ 5*(N:ℤ)) (ht : t ≤ H) :
    (↑(r*q) : ℤ) < c + (D:ℤ)*n - (r:ℤ)*t ∧
      c + (D:ℤ)*n - (r:ℤ)*t ≤ (↑(6*(D*N) : ℕ) : ℤ) := by
  have hlo : 3*(↑(D*N) : ℤ) ≤ 4*((D:ℤ)*n) := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hi.1 (Int.natCast_nonneg D)]
  have hhi : (D:ℤ)*n ≤ 5*(↑(D*N) : ℤ) := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hi.2 (Int.natCast_nonneg D)]
  have ht' : (r:ℤ)*t ≤ (↑(r*(H+1)) : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_left r (ht.trans (Nat.le_succ H))
  have ht0 : 0 ≤ (r:ℤ)*t := by positivity
  omega

set_option maxHeartbeats 900000 in
theorem secondRaw :
    ∃ K C : ℝ, 0 ≤ K ∧ 0 < C ∧ ∀ (P : Params) (N H q i j : ℕ) (U : ℝ) (u : ℕ → ℂ),
      0 < q → 0 < H → 1000 ≤ P.D*N → 100*P.c'.natAbs ≤ P.D*N →
      100*(P.D*P.A*(H+1)) ≤ P.D*N → 100*(P.D*P.A*q) ≤ P.D*N → 0 ≤ U →
      (∀ n ∈ Ioc (3*N/4) (5*N), ‖u n‖ ≤ U) →
      ‖∑ n ∈ (Ioc (3*N/4) (5*N)).filter (fun n : ℕ => (n:ZMod q) = i), u n *
        ((∑ t ∈ (Icc 1 H).filter (fun t : ℕ => (t:ZMod q)=j),
            (θ (P.c' + (P.D:ℤ)*((n:ℤ) - (P.A:ℤ)*t)) : ℂ)) -
          (if IsUnit ((P.c'+(P.D:ℤ)*((i:ℤ)-(P.A:ℤ)*j) : ℤ) : ZMod (P.D*P.A*q)) then
            (P.D:ℂ)*P.A*H/(P.D*P.A*q).totient else 0))‖ ≤
        APbudget P.D P.A N H U K C := by
  obtain ⟨C,hC,hS⟩ := shortProgressionMoment_window
  obtain ⟨K,hK⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨|K|, C, abs_nonneg _, hC, ?_⟩
  intro P N H q i j U u hq0 hH h0 hc hh hq hU hu
  let I := (Ioc (3*N/4) (5*N)).filter (fun n : ℕ => (n:ZMod q) = i)
  let J := (Icc 1 H).filter (fun t : ℕ => (t:ZMod q)=j)
  let V := 6*(P.D*N)
  let b := fun (n t : ℕ) => P.c' + (P.D:ℤ)*n - (↑(P.D*P.A):ℤ)*t
  have b_eq (n t : ℕ) : b n t = P.c' + (P.D:ℤ)*((n:ℤ) - (P.A:ℤ)*t) := by
    unfold b
    push_cast
    ring
  have hi (n) (hn : n ∈ I) : 3*(N:ℤ) ≤ 4*(n:ℤ) ∧ (n:ℤ) ≤ 5*(N:ℤ) := by
    have := mem_Ioc.mp (mem_filter.mp hn).1
    omega
  have hr := Nat.mul_pos P.hD P.hA
  have hmo := Nat.mul_pos hr hq0
  have : NeZero q := ⟨hq0.ne'⟩
  have : NeZero (P.D*P.A*q) := ⟨hmo.ne'⟩
  have hb (t) (ht : t ∈ J) (n) (hn : n ∈ I) :
      (↑(P.D*P.A*q) : ℤ) < b n t ∧ b n t ≤ V :=
    centeringBounds P.D (P.D*P.A) N H q n t _ h0 hc hh hq (hi n hn)
      (mem_Icc.mp (mem_filter.mp ht).1).2
  have hub : ∀ n ∈ I, ‖u n‖ ≤ U := fun n hn => hu n (mem_filter.mp hn).1
  have hu' (n t : ℕ) (hn : n ∈ I) (ht : (t:ZMod q)=j) :
      IsUnit ((b n t : ℤ) : ZMod (P.D*P.A*q)) ↔
        IsUnit ((P.c'+(P.D:ℤ)*((i:ℤ)-(P.A:ℤ)*j) : ℤ) : ZMod (P.D*P.A*q)) := by
    rw [b_eq]
    exact right_unit P (mem_filter.mp hn).2 ht
  simp_rw [← b_eq]
  split
  next h =>
    rw [b_eq] at h
    have hsel := hS P.D (P.D*P.A) q P.c' N H j I P.hD hr hH h0 hc hh (by omega)
      (fun n hn => (hu' n j hn rfl).mpr h) hi
    have hpp := primePower_cut (I := I) (J := J) (V := V) u hU hub b
      (fun t _ n _ m _ he => Nat.cast_injective (R := ℤ)
        (base_inj P.hD P.c' (sub_left_inj.mp he)))
      (fun t ht n hn => ⟨lt_trans (by exact_mod_cast hmo) (hb t ht n hn).1, (hb t ht n hn).2⟩)
    have hJ : (J.card:ℝ) ≤ H := by
      have hj := card_filter_le (Icc 1 H) (fun t : ℕ => (t:ZMod q)=j)
      rw [Nat.card_Icc] at hj
      exact_mod_cast (show J.card ≤ H by unfold J; omega)
    have hI : (I.card:ℝ) ≤ 5*N := by
      have hi' := card_filter_le (Ioc (3*N/4) (5*N)) (fun n : ℕ => (n:ZMod q) = i)
      rw [Nat.card_Ioc] at hi'
      exact_mod_cast (show I.card ≤ 5*N by unfold I; omega)
    have hU2 : (∑ n ∈ I, ‖u n‖^2) ≤ 5*(N:ℝ)*U^2 := by
      refine (sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _) (hub n hn) 2).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hI (sq_nonneg _)
    let e := fun n => (∑ t ∈ J, vonMangoldt (b n t).toNat) -
       (↑(P.D*P.A*H) : ℝ)/(P.D*P.A*q).totient
    have hwt := weightedError I u e _ hsel
    refine le_trans (le_of_eq (congrArg (fun z : ℂ => ‖z‖) ?_))
      ((norm_add_le _ _).trans (add_le_add (hpp.trans ?_) (Real.le_sqrt_of_sq_le
        (hwt.trans (mul_le_mul_of_nonneg_right hU2 (by positivity))))))
    · rw [← sum_add_distrib]
      apply sum_congr rfl
      intro n _
      dsimp only [e]
      push_cast
      ring
    · have hpsi : Chebyshev.psi V - Chebyshev.theta V ≤ |K| * Real.sqrt (6*(P.D*N):ℝ) := by
        have hV : (V:ℝ) = 6*(P.D*N) := by unfold V; push_cast; rfl
        rw [← hV]
        exact (hK _).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpsi hU)
        (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right hJ (by positivity))
  next h =>
    rw [b_eq] at h
    have hz (n) (hn : n ∈ I) : ∑ t ∈ J, (θ (b n t) : ℂ) = 0 := by
      apply sum_eq_zero
      intro t ht
      rw [theta_zero_nonunit hmo (hb t ht n hn).1
        ((hu' n t hn (mem_filter.mp ht).2).not.mpr h), Complex.ofReal_zero]
    have hs : ∑ n ∈ I, u n * ((∑ t ∈ J, (θ (b n t) : ℂ)) - 0) = 0 := by
      apply sum_eq_zero
      intro n hn
      rw [hz n hn, sub_zero, mul_zero]
    rw [hs, norm_zero]
    unfold APbudget
    positivity
end
end Q37


-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,7,21).

namespace Q37.Second
open Finset Filter Q37MaxCore
open scoped Classical
noncomputable section

lemma Xupper (D W T : ℕ) :
    (selbergScale D (W*T^2):ℝ) ≤ 3*(D:ℝ)*(W:ℝ)*(T:ℝ)^2 := by
  simp only [mul_assoc]
  exact_mod_cast scale_right D (W*T^2)

lemma log_bound (D W T : ℕ) (ht : 12*D*W+2 ≤ T) :
    Real.log (4 * (selbergScale D (W*T^2) : ℝ) + 2) ≤ 3 * L T := by
  have htr : (1:ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hxp : 0 < 4*(selbergScale D (W*T^2):ℝ)+2 := by positivity
  have htu : 12*(D:ℝ)*W+2 ≤ T := by exact_mod_cast ht
  have hx' : 4*(selbergScale D (W*T^2):ℝ)+2 ≤ (2*(T:ℝ))^3 := by
    calc
      _ ≤ (12*(D:ℝ)*W+2)*(T:ℝ)^2 := by linarith only [Xupper D W T,one_le_pow₀ (n := 2) htr]
      _ ≤ (T:ℝ)*(T:ℝ)^2 := mul_le_mul_of_nonneg_right htu (sq_nonneg _)
      _ ≤ _ := by linarith only [show 0 ≤ (T:ℝ)^3 by positivity]
  have h := Real.log_le_log hxp hx'
  rw [Real.log_pow] at h
  simpa [L] using h

lemma floor_half {a b : ℝ} (ha : 1 ≤ a) (hb : 2 * a ≤ b) : a ≤ (⌊b⌋₊:ℝ) := by
  linarith only [ha,hb,Nat.lt_floor_add_one b]

lemma floor_410 {x : ℝ} (hl : 2 ≤ x) {k : ℕ} (hk : 411 ≤ k) :
    x ^ 410 ≤ (⌊x^k⌋₊:ℝ) := by
  have hl' : 1 ≤ x := by linarith
  have hp : 1 ≤ x ^ 410 := one_le_pow₀ hl'
  have h1 : 2 * x ^ 410 ≤ x ^ k := by
    calc
      _ ≤ x * x ^ 410 := mul_le_mul_of_nonneg_right hl (by linarith only [hp])
      _ = x ^ (410+1) := (pow_succ' _ _).symm
      _ ≤ x ^ k := pow_le_pow_right₀ hl' hk
  exact floor_half hp h1

lemma H_lower {T : ℕ} (hl : 2 ≤ L T) : L T ^ 410 ≤ (H T:ℝ) := by
  unfold H
  exact floor_410 hl (by decide : 411 ≤ 1000)

def M (D W A : ℕ) (C : ℝ) :=
  Real.sqrt (5*(W:ℝ)*(C*(D*A)*(3*(D:ℝ)*W)*3^6))

lemma root_error (D W A T : ℕ) (C : ℝ) (hC : 0 < C)
    (hl : 2 ≤ L T) (ht : 12*D*W+2 ≤ T) :
    Real.sqrt ((5*(↑(W*T^2) : ℝ)*(L T^2)^2) *
      (C * (↑(D*A*H T) : ℝ) * (selbergScale D (W*T^2) : ℝ) *
        (Real.log (4 * (selbergScale D (W*T^2) : ℝ) + 2)) ^ 6)) ≤
      M D W A C * H T * (T:ℝ)^2 / L T ^ 200 := by
  have hm : 0 ≤ M D W A C := Real.sqrt_nonneg _
  have hlp : 0 < L T := by linarith
  have hx := Xupper D W T
  have hlog : 0 ≤ Real.log (4 * (selbergScale D (W*T^2) : ℝ) + 2) :=
    Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) (selbergScale D (W*T^2))])
  have hlb := log_bound D W T ht
  refine (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  rw [div_pow, le_div_iff₀ (by positivity)]
  have hs : (M D W A C)^2 = 5*(W:ℝ)*(C*(D*A)*(3*(D:ℝ)*W)*3^6) := by
    unfold M
    exact Real.sq_sqrt (by positivity)
  calc
    _ ≤ 5*(↑(W*T^2):ℝ)*(L T^2)^2 *
        (C * (↑(D*A*H T) : ℝ) * (3*(D:ℝ)*W*(T:ℝ)^2) * (3*L T)^6) *
        (L T^200)^2 := by gcongr
    _ = (M D W A C)^2 * (T:ℝ)^4 * H T * L T ^ 410 := by
      rw [hs]
      push_cast
      ring
    _ ≤ (M D W A C)^2 * (T:ℝ)^4 * H T * H T :=
      mul_le_mul_of_nonneg_left (H_lower hl) (by positivity)
    _ = _ := by ring

lemma power_error (D W T : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hl : 2 ≤ L T) (hp : L T ^ 1000 ≤ (T:ℝ)) :
    (H T:ℝ) * (L T ^ 2 * (K * Real.sqrt (6*((D:ℝ)*↑(W*T^2:ℕ))))) ≤
      (K * Real.sqrt (6*(D:ℝ)*W)) * H T * (T:ℝ)^2 / L T ^ 200 := by
  have hlp : 0 < L T := by linarith
  have ht : L T ^ 202 ≤ (T:ℝ) := (pow_le_pow_right₀ (by linarith : 1 ≤ L T)
    (by decide : 202 ≤ 1000)).trans hp
  have he : 6*((D:ℝ)*↑(W*T^2:ℕ)) = 6*(D:ℝ)*W*(T:ℝ)^2 := by push_cast; ring
  rw [he,Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg _),
    le_div_iff₀ (by positivity)]
  calc
    _ = (K * Real.sqrt (6*(D:ℝ)*W)) * H T * (T:ℝ) * L T ^ 202 := by ring
    _ ≤ (K * Real.sqrt (6*(D:ℝ)*W)) * H T * (T:ℝ) * T :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring

end
end Q37.Second


-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,7,21).

namespace Q37
open Q37MaxCore Finset Filter
open scoped Classical
namespace Second

lemma moduli_limit (T R H : ℕ) (ht : 1 ≤ T) (hr : 200*R ≤ T) (hh : H ≤ T) :
    100*(R*(H+1)) ≤ T^2 := by
  calc
    _ ≤ 100*(R*(2*T)) := by gcongr; omega
    _ = (200*R)*T := by ring
    _ ≤ T*T := Nat.mul_le_mul_right _ hr
    _ = _ := (sq T).symm

lemma floor_upper {T : ℕ} {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ (T:ℝ)) : ⌊x⌋₊ ≤ T :=
  Nat.cast_le (α := ℝ) |>.mp ((Nat.floor_le hx).trans ht)

end Second

open Second

set_option maxHeartbeats 800000 in
theorem secondMajor (P : Params) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop, ∀ q ∈ Icc 1 (Qcut T), ∀ i ∈ range q, ∀ j ∈ range q,
      ∀ u : ℕ → ℂ, (∀ n ∈ Ioc (P.lo T) (P.hi T), ‖u n‖ ≤ L T ^ 2) →
        ‖∑ n ∈ (Ioc (P.lo T) (P.hi T)).filter (fun n : ℕ => (n:ZMod q) = i), u n *
          ((∑ t ∈ (Icc 1 (H T)).filter (fun t : ℕ => (t:ZMod q)=j),
              (θ (P.c' + (P.D:ℤ)*((n:ℤ) - (P.A:ℤ)*t)) : ℂ)) -
            (if IsUnit ((P.c'+(P.D:ℤ)*((i:ℤ)-(P.A:ℤ)*j) : ℤ) : ZMod (P.D*P.A*q)) then
              (P.D:ℂ)*P.A*H T/(P.D*P.A*q).totient else 0))‖ ≤
          C * H T * (T:ℝ)^2 / L T ^ 200 := by
  obtain ⟨K,C,hK,hC,raw⟩ := secondRaw
  have hw : 0 < P.W := by unfold Params.W; have := P.ha; omega
  have hd := P.hD
  have ha := P.hA
  have hm : 0 < Second.M P.D P.W P.A C := by unfold Second.M; positivity
  refine ⟨K*Real.sqrt (6*(P.D:ℝ)*P.W) + Second.M P.D P.W P.A C, by positivity, ?_⟩
  filter_upwards [First.h4_eventually_L_ge 2, First.pow_small 1000 1 1 (by norm_num) (by norm_num),
    eventually_ge_atTop 1000, eventually_ge_atTop (100*P.c'.natAbs),
    eventually_ge_atTop (200*(P.D*P.A)), eventually_ge_atTop (12*P.D*P.W+2)]
      with T hl hp ht hc hr hv
  rw [Real.rpow_one, one_mul] at hp
  have hl1 : 1 ≤ L T := by linarith
  have htp : 1 ≤ T := by omega
  have hs : T^2 ≤ P.D*(P.W*T^2) :=
    (Nat.le_mul_of_pos_left _ hw).trans (Nat.le_mul_of_pos_left _ hd)
  have hst : T ≤ P.D*(P.W*T^2) := (Nat.le_self_pow (by decide : 2 ≠ 0) T).trans hs
  have hh : H T ≤ T := floor_upper (by positivity : 0 ≤ L T ^ 1000) hp
  have hH : 0 < H T := Nat.floor_pos.mpr (one_le_pow₀ hl1)
  intro q hq i _ j _ u hu
  obtain ⟨hq0,hq1⟩ := mem_Icc.mp hq
  have hqT : q ≤ T := hq1.trans (floor_upper (by positivity : 0 ≤ L T^20)
    ((pow_le_pow_right₀ hl1 (by decide : 20 ≤ 1000)).trans hp))
  have hqB : 100*(P.D*P.A*q) ≤ P.D*(P.W*T^2) :=
    (Nat.mul_le_mul_left 100 (Nat.mul_le_mul_left _ (Nat.le_succ q))).trans
      ((moduli_limit T _ q htp hr hqT).trans hs)
  unfold Params.lo Params.hi at hu ⊢
  rw [mul_assoc 3,mul_assoc 5] at hu ⊢
  refine (raw P (P.W*T^2) (H T) q i j _ u hq0 hH (ht.trans hst) (hc.trans hst)
    ((moduli_limit T _ _ htp hr hh).trans hs) hqB (sq_nonneg _) hu).trans ?_
  unfold APbudget
  refine (add_le_add (power_error P.D P.W T K hK hl hp)
    (root_error P.D P.W P.A T C hC hl hv)).trans_eq ?_
  rw [add_mul, add_mul, add_div]
end Q37


-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,7,21).

namespace Q37
open Q37MaxCore Finset Filter Joint
open scoped Classical
noncomputable section

set_option maxHeartbeats 800000 in
theorem tiles (P : Params) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop, TileBound P C T := by
  obtain ⟨C,hC,h1⟩ := firstMajor P
  obtain ⟨E,hE,h2⟩ := secondMajor P
  refine ⟨E+((P.D:ℝ)*P.A)*C, by positivity,?_⟩
  filter_upwards [h1,h2,eventually_ready P] with T h1 h2 h
  intro q hq a _ha β hβ i hi j hj
  let u (n : ℕ) : ℂ := (θ (P.pn n):ℂ)*e (-β*(n:ℝ))
  have hu : ∀ n ∈ Ioc (P.lo T) (P.hi T), ‖u n‖ ≤ L T^2 := by
    intro n hn
    obtain ⟨hp,_⟩ := h.size n hn 1 (mem_Icc.mpr ⟨le_rfl,h.hpos⟩)
    unfold u
    rw [norm_mul,h4_norm_e,mul_one]
    exact (Ready.theta_bound hp.1 hp.2).trans (by nlinarith only [h.hL])
  have one := h1 q hq i hi β hβ
  have two := h2 q hq i hi j hj u hu
  have hadj : (if IsUnit ((P.c'+(P.D:ℤ)*((i:ℤ)-(P.A:ℤ)*j) : ℤ) : ZMod (P.D*P.A*q)) then
              (P.D:ℂ)*P.A*H T/(P.D*P.A*q).totient else 0) = D2 P q i j * (H T:ℂ) := by
    unfold D2
    split <;> ring
  rw [hadj] at two
  exact combine_tile (I := (Ioc (P.lo T) (P.hi T)).filter (fun n : ℕ => (n:ZMod q) = i))
    (u := u) (g := fun n => ∑ t ∈ (Icc 1 (H T)).filter (fun t : ℕ => (t:ZMod q)=j),
      (θ (P.pt n t):ℂ)) (d := D1 P q i) (Jm := P.poly.Jint T β)
    (C := C) (E := E) (T := T) (by positivity)
    (d2_bound P i j (mem_Icc.mp hq).1) (h4_norm_e ((a:ℝ)/q * ((P.g j:ℝ) - (i:ℝ)))) one two

end
end Q37


-- Apache-2.0. Adapted from ji-jia, goldbach-proofs 399aceb52,
-- AgocQuatThreeFiveAllspaceOddprimeIffConjecture and its helper modules.
-- Here the norm is (1,3,7,21). The local proof uses the two diagonal
-- offsets (1,1) and (-1,-1) as well as the coordinate axes.
-- The short interval bound uses New.zeros_on_line and New.grh.
-- Quadratic sums adapted from bowenzhu433-tech, goldbach-proofs 712a92994,
-- AgfQuatOneThreeMaximalAllspaceUniversalConjecture, Core and Tracks 1, 2 and 4.
-- Short character sums adapted from goldbach-proofs 7e36bd867,
-- SingleNGeneral2sEnergyGrh (SelbergExplicitCore, SelbergGrhMeanSquare) and
-- alexivy, KcOmegaVeryShortAsymptotic (MinorArcsChar, MinorArcs).

private theorem allParams : ∀ P : Q37.Params, Q37.Success P := by
  intro P
  have hw := Q37.polyBounded P
  have hm := Q37.approx P (Q37.tiles P)
  have hp := Q37MaxTrack4.assembly_from_tracks P.poly (Q37.M P) hw hm
    (Q37MaxTrack1.archMain_real_and_lower P.poly)
    (Q37MaxTrack2.minor_arc_integral_bound P.poly hw) (Q37.cq_eventually P P.ww)
  obtain ⟨T,hr,hpos⟩ := ((Q37.eventually_ready P).and hp).exists
  exact Q37.extract P hr hpos

theorem Conjectures.Goldbach.AntoQuatThreeSevenAllspaceOddprimeIffConjecture : (by
  classical
  exact ∀ q : QuaternionAlgebra ℤ (-3) 0 (-7),
    (∃ p₁ p₂ : QuaternionAlgebra ℤ (-3) 0 (-7),
      let n₁ := p₁.re ^ 2 + 3 * p₁.imI ^ 2 + 7 * p₁.imJ ^ 2 + 21 * p₁.imK ^ 2
      let n₂ := p₂.re ^ 2 + 3 * p₂.imI ^ 2 + 7 * p₂.imJ ^ 2 + 21 * p₂.imK ^ 2
      3 ≤ n₁ ∧ n₁.natAbs.Prime ∧ 3 ≤ n₂ ∧ n₂.natAbs.Prime ∧ p₁ + p₂ = q) ↔
    Even (q.re + q.imI + q.imJ + q.imK)) := by
  intro w
  have h := Q37.finishGeom allParams w
  constructor
  · rintro ⟨p,q,hp,hp',hq,hq',he⟩
    exact h.mp ⟨p,q,⟨by omega,hp'⟩,⟨by omega,hq'⟩,he⟩
  · intro he
    obtain ⟨p,q,⟨hp,hp'⟩,⟨hq,hq'⟩,heq⟩ := h.mpr he
    exact ⟨p,q,by omega,hp',by omega,hq',heq⟩
