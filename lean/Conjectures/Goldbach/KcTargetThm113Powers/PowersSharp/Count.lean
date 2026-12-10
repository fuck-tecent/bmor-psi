import Mathlib
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.Walk

/- Adapted from the corresponding KcTargetThm26BilinearV2 module at
ab23f51302aa74b43b4d5486768e6b49b2c6d06f. The first good-state cutoff is
the strengthened one in Karalis and Cleveland §17.1. -/

/-!
Block B-Min-7: the counting of the relative paths with one common `r` (the new part of the
proof of Proposition 7.2 of Karalis and Cleveland, which replaces the position-by-position
count of ChowlaHadicMomentTransfer).

* the modulus of a loop divides `c₀ ∏ a_j`, so `Sg ≤ 8 D Y (4 Y)^(2R)`;
* a loop with a non-zero weight whose region meets the box has all its positions `w_j` with
  `1/32 ≤ w_j.1 + r₀ w_j.2 ≤ 17` for one point `r₀` of the grid of mesh `1/(64 W)`;
* along such loops each step has at most `(3Y+1)^2 (10Y+1) 544` choices, because the solutions
  `w'` of `det(w, w') = d t` form one coset of `ℤ w`.
-/

namespace KcThm26.SharpMT

open scoped BigOperators
open Classical
open ChowlaMT (distInt r_rel Pset Sg repIdx apOf bpOf boxSet toNat2 bigBox cellBox
  mixedCells mixed1D testAgree depPts)

variable (P : Prm)

/-! ## C1. A generic path count -/

theorem path_card {α : Type*} [DecidableEq α] (S : Finset α) (next : α → Finset α) (K : ℕ)
    (hK : ∀ u, (next u).card ≤ K) (n : ℕ) (S0 : Finset α) :
    ((Fintype.piFinset (fun _ : Fin (n + 1) => S)).filter
      (fun γ => γ 0 ∈ S0 ∧ ∀ j : Fin n, γ j.succ ∈ next (γ j.castSucc))).card ≤
      S0.card * K ^ n := by
  induction n generalizing S0 with
  | zero =>
    have hsub : (Fintype.piFinset (fun _ : Fin (0 + 1) => S)).filter
        (fun γ => γ 0 ∈ S0 ∧ ∀ j : Fin 0, γ j.succ ∈ next (γ j.castSucc)) ⊆
        S0.image (fun u => fun _ : Fin 1 => u) := by
      intro γ hγ
      obtain ⟨-, h0, -⟩ := Finset.mem_filter.mp hγ
      refine Finset.mem_image.mpr ⟨γ 0, h0, ?_⟩
      funext i
      rw [Fin.fin_one_eq_zero i]
    calc _ ≤ (S0.image (fun u => fun _ : Fin 1 => u)).card := Finset.card_le_card hsub
      _ ≤ S0.card := Finset.card_image_le
      _ = S0.card * K ^ 0 := by rw [pow_zero, mul_one]
  | succ n ih =>
    have hsub : (Fintype.piFinset (fun _ : Fin (n + 1 + 1) => S)).filter
        (fun γ => γ 0 ∈ S0 ∧ ∀ j : Fin (n + 1), γ j.succ ∈ next (γ j.castSucc)) ⊆
        S0.biUnion (fun u => ((Fintype.piFinset (fun _ : Fin (n + 1) => S)).filter
          (fun γ => γ 0 ∈ next u ∧ ∀ j : Fin n, γ j.succ ∈ next (γ j.castSucc))).image
            (Fin.cons u)) := by
      intro γ hγ
      obtain ⟨hpi, h0, hst⟩ := Finset.mem_filter.mp hγ
      rw [Fintype.mem_piFinset] at hpi
      refine Finset.mem_biUnion.mpr ⟨γ 0, h0, Finset.mem_image.mpr ⟨Fin.tail γ, ?_,
        Fin.cons_self_tail γ⟩⟩
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => hpi _, ?_, ?_⟩
      · have := hst 0
        simpa [Fin.tail] using this
      · intro j
        have := hst j.succ
        simp only [Fin.tail]
        exact this
    have hb := Finset.card_biUnion_le (s := S0) (t := fun u =>
      ((Fintype.piFinset (fun _ : Fin (n + 1) => S)).filter
          (fun γ => γ 0 ∈ next u ∧ ∀ j : Fin n, γ j.succ ∈ next (γ j.castSucc))).image
            (fun γ : Fin (n + 1) → α => (Fin.cons u γ : Fin (n + 1 + 1) → α)))
    refine (Finset.card_le_card hsub).trans (hb.trans ?_)
    calc _ ≤ ∑ _u ∈ S0, K * K ^ n := by
          refine Finset.sum_le_sum fun u _ => Finset.card_image_le.trans ?_
          exact (ih (next u)).trans (Nat.mul_le_mul_right _ (hK u))
      _ = S0.card * K ^ (n + 1) := by
          rw [Finset.sum_const, smul_eq_mul, pow_succ]
          ring

/-! ## C2. Solutions of a determinant equation with a primitive vector -/

theorem coset_of_det {w v : ℤ × ℤ} (hw : Int.gcd w.1 w.2 = 1)
    (hdet : w.1 * v.2 - w.2 * v.1 = 0) : ∃ n : ℤ, v.1 = n * w.1 ∧ v.2 = n * w.2 := by
  have hb := Int.gcd_eq_gcd_ab w.1 w.2
  rw [hw, Nat.cast_one] at hb
  refine ⟨Int.gcdA w.1 w.2 * v.1 + Int.gcdB w.1 w.2 * v.2, ?_, ?_⟩
  · linear_combination v.1 * hb - Int.gcdB w.1 w.2 * hdet
  · linear_combination v.2 * hb + Int.gcdA w.1 w.2 * hdet

/-- the linear form `w.1 + r w.2` -/
def tau (r : ℝ) (w : ℤ × ℤ) : ℝ := (w.1 : ℝ) + r * (w.2 : ℝ)

/-- a position is in the window of `r` -/
abbrev inWin (r : ℝ) (w : ℤ × ℤ) : Prop := 1 / 32 ≤ tau r w ∧ tau r w ≤ 17

noncomputable section

/-- the integer `det(w, w') / d` of a step -/
def tStep (u u' : (ℤ × ℤ) × ℕ) : ℤ :=
  (u.1.1 * u'.1.2 - u.1.2 * u'.1.1) / (Nat.gcd u.2 u'.2 : ℤ)

/-- the admissible successors of a state, for the window of `r` -/
def nextSt (r : ℝ) (u : (ℤ × ℤ) × ℕ) : Finset ((ℤ × ℤ) × ℕ) :=
  (WC P).filter (fun u' => u ∈ WC P ∧ inWin r u.1 ∧ inWin r u'.1 ∧ stepCond P u u' ∧
    -(5 * (P.Y : ℤ)) ≤ tStep u u' ∧ tStep u u' ≤ 5 * (P.Y : ℤ))

end

theorem card_A_Y_le : (A_Y P).card ≤ 3 * P.Y + 1 := by
  have h : A_Y P ⊆ Finset.Icc P.Y (4 * P.Y) := by
    unfold A_Y AY
    exact Finset.filter_subset _ _
  refine (Finset.card_le_card h).trans ?_
  rw [Nat.card_Icc]
  omega

theorem floor_window {x : ℝ} (h1 : 1 / 32 ≤ x) (h2 : x ≤ 17) :
    ⌊32 * x⌋ ∈ Finset.Icc (1 : ℤ) 544 := by
  rw [Finset.mem_Icc]
  constructor
  · rw [Int.le_floor]; push_cast; linarith
  · rw [Int.floor_le_iff]; push_cast; linarith

theorem card_nextSt_le (r : ℝ) (u : (ℤ × ℤ) × ℕ) (hu : u ∈ WC P) :
    (nextSt P r u).card ≤ (3 * P.Y + 1) * (3 * P.Y + 1) * (10 * P.Y + 1) * 544 := by
  obtain ⟨hw, hc⟩ := Finset.mem_product.mp hu
  have hwp : Int.gcd u.1.1 u.1.2 = 1 := (Finset.mem_filter.mp hw).2
  have hc1 : 1 ≤ u.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).1
  let f : (ℤ × ℤ) × ℕ → (ℕ × ℕ) × (ℤ × ℤ) := fun u' =>
    ((u.2 / Nat.gcd u.2 u'.2, u'.2 / Nat.gcd u.2 u'.2), (tStep u u', ⌊32 * tau r u'.1⌋))
  have hmaps : ∀ u' ∈ nextSt P r u, f u' ∈ (A_Y P ×ˢ A_Y P) ×ˢ
      (Finset.Icc (-(5 * (P.Y : ℤ))) (5 * (P.Y : ℤ)) ×ˢ Finset.Icc (1 : ℤ) 544) := by
    intro u' hu'
    obtain ⟨-, -, -, hwin', hst, ht1, ht2⟩ := Finset.mem_filter.mp hu'
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hst.1, hst.2.1⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, ht2⟩, floor_window hwin'.1 hwin'.2⟩⟩
  have hinj : Set.InjOn f (nextSt P r u : Set ((ℤ × ℤ) × ℕ)) := by
    intro x hx y hy hxy
    obtain ⟨hxW, -, hwin, hwinx, hstx, -, -⟩ := Finset.mem_filter.mp hx
    obtain ⟨-, -, -, hwiny, hsty, -, -⟩ := Finset.mem_filter.mp hy
    simp only [f, Prod.mk.injEq] at hxy
    obtain ⟨⟨hb, ha⟩, ht, hfl⟩ := hxy
    have hdx : Nat.gcd u.2 x.2 ∣ u.2 := Nat.gcd_dvd_left _ _
    have hdy : Nat.gcd u.2 y.2 ∣ u.2 := Nat.gcd_dvd_left _ _
    have hd : Nat.gcd u.2 x.2 = Nat.gcd u.2 y.2 := by
      rw [← Nat.div_div_self hdx (by omega), ← Nat.div_div_self hdy (by omega), hb]
    have hc : x.2 = y.2 := by
      rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right u.2 x.2),
        ← Nat.mul_div_cancel' (Nat.gcd_dvd_right u.2 y.2), ha, hd]
    have hdetx : u.1.1 * x.1.2 - u.1.2 * x.1.1 = (Nat.gcd u.2 x.2 : ℤ) * tStep u x :=
      (Int.mul_ediv_cancel' hstx.2.2.2.2).symm
    have hdety : u.1.1 * y.1.2 - u.1.2 * y.1.1 = (Nat.gcd u.2 y.2 : ℤ) * tStep u y :=
      (Int.mul_ediv_cancel' hsty.2.2.2.2).symm
    have hdet0 : u.1.1 * (x.1.2 - y.1.2) - u.1.2 * (x.1.1 - y.1.1) = 0 := by
      rw [hd] at hdetx
      rw [ht] at hdetx
      linear_combination hdetx - hdety
    obtain ⟨n, hn1, hn2⟩ := coset_of_det (v := (x.1.1 - y.1.1, x.1.2 - y.1.2)) hwp hdet0
    have htau : tau r x.1 - tau r y.1 = (n : ℝ) * tau r u.1 := by
      unfold tau
      have e1 : (x.1.1 : ℝ) - (y.1.1 : ℝ) = (n : ℝ) * (u.1.1 : ℝ) := by exact_mod_cast hn1
      have e2 : (x.1.2 : ℝ) - (y.1.2 : ℝ) = (n : ℝ) * (u.1.2 : ℝ) := by exact_mod_cast hn2
      linear_combination e1 + r * e2
    have habs := Int.abs_sub_lt_one_of_floor_eq_floor hfl
    have hn0 : n = 0 := by
      by_contra hne
      have hn1' : (1 : ℝ) ≤ |(n : ℝ)| := by
        have : (1 : ℤ) ≤ |n| := Int.one_le_abs hne
        exact_mod_cast this
      have h32 : (1 : ℝ) ≤ 32 * tau r u.1 := by linarith [hwin.1]
      have : 32 * tau r x.1 - 32 * tau r y.1 = (n : ℝ) * (32 * tau r u.1) := by
        linear_combination 32 * htau
      rw [this, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 32 * tau r u.1)] at habs
      nlinarith
    subst hn0
    have e1 : x.1.1 = y.1.1 := by linarith
    have e2 : x.1.2 = y.1.2 := by linarith
    exact Prod.ext (Prod.ext e1 e2) hc
  calc (nextSt P r u).card ≤ ((A_Y P ×ˢ A_Y P) ×ˢ
        (Finset.Icc (-(5 * (P.Y : ℤ))) (5 * (P.Y : ℤ)) ×ˢ Finset.Icc (1 : ℤ) 544)).card :=
        Finset.card_le_card_of_injOn f hmaps hinj
    _ = (A_Y P).card * (A_Y P).card * ((10 * P.Y + 1) * 544) := by
        rw [Finset.card_product, Finset.card_product, Finset.card_product, Int.card_Icc,
          Int.card_Icc]
        congr 2
        omega
    _ ≤ (3 * P.Y + 1) * (3 * P.Y + 1) * ((10 * P.Y + 1) * 544) := by
        gcongr <;> exact card_A_Y_le P
    _ = _ := by ring

/-! ## C3. The modulus of a loop -/

theorem C_set_card_le : (C_set P).card ≤ 8 * P.D * P.Y := by
  have h : C_set P ⊆ Finset.Icc 1 (8 * P.D * P.Y) := by
    unfold C_set
    exact Finset.filter_subset _ _
  refine (Finset.card_le_card h).trans ?_
  rw [Nat.card_Icc]
  omega

theorem mem_A_Y_bounds {a : ℕ} (ha : a ∈ A_Y P) : P.Y ≤ a ∧ a ≤ 4 * P.Y := by
  unfold A_Y AY at ha
  exact Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1

theorem Sg_dvd_walk {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) :
    ∀ m (hm : m < 2 * RR P + 1), (γ ⟨m, hm⟩).2 ∣ (γ 0).2 * ∏ j ∈ Finset.range m,
      (if h : j < 2 * RR P then
        (γ (⟨j, h⟩ : Fin (2 * RR P)).succ).2 /
          Nat.gcd (γ (⟨j, h⟩ : Fin (2 * RR P)).castSucc).2 (γ (⟨j, h⟩ : Fin (2 * RR P)).succ).2
      else 1) := by
  intro m
  induction m with
  | zero =>
    intro hm
    rw [Finset.prod_range_zero, mul_one]
    exact dvd_of_eq (congrArg (fun i => (γ i).2) (Fin.ext rfl))
  | succ m ih =>
    intro hm
    have hm' : m < 2 * RR P := by omega
    rw [Finset.prod_range_succ, dif_pos hm', ← mul_assoc]
    have h1 := ih (by omega)
    set j : Fin (2 * RR P) := ⟨m, hm'⟩
    have ec : γ j.castSucc = γ ⟨m, by omega⟩ := congrArg γ (Fin.ext rfl)
    have es : γ j.succ = γ ⟨m + 1, hm⟩ := congrArg γ (Fin.ext rfl)
    rw [ec, es] at *
    have hstep : (γ ⟨m + 1, hm⟩).2 ∣ (γ ⟨m, by omega⟩).2 *
        ((γ ⟨m + 1, hm⟩).2 / Nat.gcd (γ ⟨m, by omega⟩).2 (γ ⟨m + 1, hm⟩).2) := by
      conv_lhs => rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right (γ ⟨m, by omega⟩).2
        (γ ⟨m + 1, hm⟩).2)]
      exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) dvd_rfl
    exact hstep.trans (Nat.mul_dvd_mul h1 dvd_rfl)

theorem Sg_le_walk {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) :
    Sg γ ≤ 8 * P.D * P.Y * (4 * P.Y) ^ (2 * RR P) := by
  obtain ⟨hpi, hvl⟩ := Finset.mem_filter.mp hγ
  rw [Fintype.mem_piFinset] at hpi
  obtain ⟨-, -, hst, -⟩ := hvl
  set af : ℕ → ℕ := fun j => if h : j < 2 * RR P then
        (γ (⟨j, h⟩ : Fin (2 * RR P)).succ).2 /
          Nat.gcd (γ (⟨j, h⟩ : Fin (2 * RR P)).castSucc).2 (γ (⟨j, h⟩ : Fin (2 * RR P)).succ).2
      else 1 with haf
  have hab : ∀ j ∈ Finset.range (2 * RR P), 1 ≤ af j ∧ af j ≤ 4 * P.Y := by
    intro j hj
    have hj' : j < 2 * RR P := Finset.mem_range.mp hj
    have hA := (hst ⟨j, hj'⟩).2.1
    have hb := mem_A_Y_bounds P hA
    simp only [haf, dif_pos hj']
    constructor
    · have hA' := hA
      unfold A_Y AY at hA'
      have := (Finset.mem_filter.mp hA').2.1.ne_zero
      omega
    · exact hb.2
  have hc0 := (Finset.mem_product.mp (hpi 0)).2
  have hc0b : 1 ≤ (γ 0).2 ∧ (γ 0).2 ≤ 8 * P.D * P.Y :=
    Finset.mem_Icc.mp (Finset.mem_filter.mp hc0).1
  set Q := (γ 0).2 * ∏ j ∈ Finset.range (2 * RR P), af j with hQ
  have hQpos : 0 < Q := Nat.mul_pos (by omega)
    (Finset.prod_pos fun j hj => by have := (hab j hj).1; omega)
  have hdiv : ∀ i : Fin (2 * RR P + 1), (γ i).2 ∣ Q := by
    intro i
    have h1 := Sg_dvd_walk P hγ i.1 i.2
    have e : γ ⟨i.1, i.2⟩ = γ i := rfl
    rw [e] at h1
    refine h1.trans (Nat.mul_dvd_mul dvd_rfl ?_)
    exact Finset.prod_dvd_prod_of_subset _ _ _
      (Finset.range_subset_range.mpr (by omega))
  have hSg : Sg γ ∣ Q := by
    unfold Sg
    refine Finset.prod_primes_dvd Q (fun p hp => ?_) (fun p hp => ?_)
    · exact (ChowlaMT.G6_mem_Pset hp).1.prime
    · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hp
      exact (Nat.dvd_of_mem_primeFactors hj).trans (hdiv j)
  refine (Nat.le_of_dvd hQpos hSg).trans ?_
  calc Q ≤ 8 * P.D * P.Y * ∏ _j ∈ Finset.range (2 * RR P), 4 * P.Y :=
        Nat.mul_le_mul hc0b.2 (Finset.prod_le_prod' fun j hj => (hab j hj).2)
    _ = 8 * P.D * P.Y * (4 * P.Y) ^ (2 * RR P) := by
        rw [Finset.prod_const, Finset.card_range]

/-! ## C4. Loops with a non-zero contribution share one window -/

noncomputable section

/-- the number of grid points for `r` -/
def Gn : ℕ := 64 * (W_bound P).toNat

end

theorem W_bound_ge20 : (20 : ℤ) ≤ W_bound P := by
  unfold W_bound
  have h1 : (0 : ℤ) ≤ (P.D : ℤ) := Nat.cast_nonneg _
  have h2 : (0 : ℤ) ≤ (P.Y : ℤ) := Nat.cast_nonneg _
  nlinarith

theorem Gn_cast : (Gn P : ℝ) = 64 * (W_bound P : ℝ) := by
  have h := W_bound_ge20 P
  have h1 : (((W_bound P).toNat : ℕ) : ℤ) = W_bound P := Int.toNat_of_nonneg (by omega)
  have h2 : (((W_bound P).toNat : ℕ) : ℝ) = (W_bound P : ℝ) := by
    rw [← h1]
    rfl
  unfold Gn
  rw [Nat.cast_mul, h2]
  norm_num

noncomputable section

/-- the loops that can contribute -/
def GamNZ : Finset (Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) :=
  (Gam P).filter (fun γ => wt P γ ≠ 0 ∧ (Region P γ ∩ bigBox).Nonempty)

/-- the admissible starting states -/
def S0 : Finset ((ℤ × ℤ) × ℕ) := (WC P).filter (fun u => u.1 = (1, 0))

/-- the walks in the window of the grid point `m` -/
def PathsAt (m : ℕ) : Finset (Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) :=
  (Fintype.piFinset (fun _ : Fin (2 * RR P + 1) => WC P)).filter
    (fun γ => γ 0 ∈ S0 P ∧ ∀ j : Fin (2 * RR P),
      γ j.succ ∈ nextSt P ((m : ℝ) / (Gn P : ℝ)) (γ j.castSucc))

end

theorem relEdge_ne_zero_t (hP : Hyp P) {u u' : (ℤ × ℤ) × ℕ} (hst : stepCond P u u')
    (h : relEdge P u u' ≠ 0) :
    -(5 * (P.Y : ℤ)) ≤ tStep u u' ∧ tStep u u' ≤ 5 * (P.Y : ℤ) := by
  unfold relEdge at h
  have h1 := right_ne_zero_of_mul h
  unfold H_min_rel at h1
  have h2 := left_ne_zero_of_mul h1
  have hψ : P.ψ ((((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (Nat.gcd u.2 u'.2 : ℤ) : ℤ) : ℝ) /
      (P.Y : ℝ)) ≠ 0 := by
    intro h0
    apply h2
    simp only [h0, Complex.ofReal_zero]
  have hneg : (-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (Nat.gcd u.2 u'.2 : ℤ) = -tStep u u' :=
    Int.neg_ediv_of_dvd hst.2.2.2.2
  rw [hneg] at hψ
  have hY : (0 : ℝ) < (P.Y : ℝ) := by exact_mod_cast hP.hY1
  have hlt : |(((-tStep u u' : ℤ)) : ℝ) / (P.Y : ℝ)| < 5 := by
    by_contra hc
    exact hψ (hP.hψ5 _ (not_lt.mp hc))
  rw [abs_div, abs_of_pos hY, div_lt_iff₀ hY, abs_lt] at hlt
  push_cast at hlt
  obtain ⟨hl1, hl2⟩ := hlt
  constructor
  · have : (-(5 * (P.Y : ℝ))) ≤ (tStep u u' : ℝ) := by linarith
    exact_mod_cast this
  · have : (tStep u u' : ℝ) ≤ 5 * (P.Y : ℝ) := by linarith
    exact_mod_cast this

set_option maxRecDepth 20000 in
theorem GamNZ_subset (hP : Hyp P) :
    GamNZ P ⊆ (Finset.range (Gn P + 1)).biUnion (PathsAt P) := by
  intro γ hγ
  have hγ' : γ ∈ Gam P ∧ wt P γ ≠ 0 ∧ (Region P γ ∩ bigBox).Nonempty := by
    unfold GamNZ at hγ
    exact Finset.mem_filter.mp hγ
  have hγG : γ ∈ Gam P := hγ'.1
  have hwt : wt P γ ≠ 0 := hγ'.2.1
  have hne : (Region P γ ∩ bigBox).Nonempty := hγ'.2.2
  clear hγ' hγ
  have hq := hne.some_mem
  have hqR : hne.some ∈ Region P γ := hq.1
  have hqB : hne.some ∈ bigBox := hq.2
  generalize hne.some = q at hqR hqB
  clear hq
  have hpi : ∀ j, γ j ∈ WC P := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hγG).1
  have hvl : validLoop P γ := (Finset.mem_filter.mp hγG).2
  have h0 := hvl.1
  have hst := hvl.2.2.1
  obtain ⟨s, t₀, r⟩ := q
  simp only [ChowlaMT.bigBox, Set.mem_prod, Set.mem_Icc] at hqB
  obtain ⟨⟨hs1, hs2⟩, -, ⟨hr0, hr1⟩⟩ := hqB
  have hW := W_bound_ge20 P
  have hWr : (20 : ℝ) ≤ (W_bound P : ℝ) := by exact_mod_cast hW
  have hG : (Gn P : ℝ) = 64 * (W_bound P : ℝ) := Gn_cast P
  have hGpos : (0 : ℝ) < (Gn P : ℝ) := by rw [hG]; linarith
  set m : ℕ := ⌊r * (Gn P : ℝ)⌋₊ with hm
  have hrG0 : 0 ≤ r * (Gn P : ℝ) := mul_nonneg hr0 hGpos.le
  have hm1 : (m : ℝ) ≤ r * (Gn P : ℝ) := Nat.floor_le hrG0
  have hm2 : r * (Gn P : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmG : m ≤ Gn P := by
    have : (m : ℝ) ≤ (Gn P : ℝ) := by nlinarith
    exact_mod_cast this
  -- the window of each position
  have hwin : ∀ j, inWin ((m : ℝ) / (Gn P : ℝ)) (γ j).1 := by
    intro j
    obtain ⟨hbox, -⟩ := hqR j
    obtain ⟨hb1, hb2, -, -⟩ := hbox
    simp only at hb1 hb2
    have hw2 : |((γ j).1.2 : ℝ)| ≤ (W_bound P : ℝ) := by
      have hm := (Finset.mem_filter.mp (Finset.mem_product.mp (hpi j)).1).1
      obtain ⟨-, hb⟩ := Finset.mem_product.mp hm
      have hb' := Finset.mem_Icc.mp hb
      have : |(γ j).1.2| ≤ W_bound P := abs_le.mpr hb'
      exact_mod_cast this
    have hτ1 : 1 / 16 ≤ tau r (γ j).1 := by
      unfold tau
      by_contra hc
      push_neg at hc
      nlinarith
    have hτ2 : tau r (γ j).1 ≤ 16 := by
      unfold tau
      nlinarith
    have hdiff : |tau ((m : ℝ) / (Gn P : ℝ)) (γ j).1 - tau r (γ j).1| ≤ 1 / 64 := by
      unfold tau
      have e : (((γ j).1.1 : ℝ) + (m : ℝ) / (Gn P : ℝ) * ((γ j).1.2 : ℝ)) -
          (((γ j).1.1 : ℝ) + r * ((γ j).1.2 : ℝ)) =
          ((m : ℝ) / (Gn P : ℝ) - r) * ((γ j).1.2 : ℝ) := by ring
      rw [e, abs_mul]
      have hd : |(m : ℝ) / (Gn P : ℝ) - r| ≤ 1 / (Gn P : ℝ) := by
        rw [abs_le]
        constructor
        · rw [div_sub' hGpos.ne', le_div_iff₀ hGpos]
          · have : -(1 / (Gn P : ℝ)) * (Gn P : ℝ) = -1 := by field_simp
            nlinarith
        · rw [div_sub' hGpos.ne', div_le_div_iff_of_pos_right hGpos]
          nlinarith
      calc |(m : ℝ) / (Gn P : ℝ) - r| * |((γ j).1.2 : ℝ)| ≤
            1 / (Gn P : ℝ) * (W_bound P : ℝ) :=
            mul_le_mul hd hw2 (abs_nonneg _) (by positivity)
        _ = 1 / 64 := by rw [hG]; field_simp
    rw [abs_le] at hdiff
    constructor <;> linarith [hdiff.1, hdiff.2]
  have hrel : ∀ j : Fin (2 * RR P), relEdge P (γ j.castSucc) (γ j.succ) ≠ 0 := by
    have h2 := right_ne_zero_of_mul hwt
    intro j
    exact (Finset.prod_ne_zero_iff.mp h2) j (Finset.mem_univ _)
  refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (by omega), ?_⟩
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hpi, ?_, fun j => ?_⟩
  · refine Finset.mem_filter.mpr ⟨hpi 0, ?_⟩
    rw [G7_zero_eq P]
    exact h0
  · have hs : stepCond P (γ j.castSucc) (γ j.succ) := hst j
    exact Finset.mem_filter.mpr ⟨hpi _, hpi _, hwin _, hwin _, hs, relEdge_ne_zero_t P hP hs (hrel j)⟩

theorem card_S0_le : (S0 P).card ≤ 8 * P.D * P.Y := by
  have h : S0 P ⊆ (C_set P).image (fun c => (((1 : ℤ), (0 : ℤ)), c)) := by
    intro u hu
    obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_image.mpr ⟨u.2, (Finset.mem_product.mp hu1).2, ?_⟩
    rw [← hu2]
  exact (Finset.card_le_card h).trans (Finset.card_image_le.trans (C_set_card_le P))

/-- the bound for the number of steps -/
noncomputable def Kst : ℕ := (3 * P.Y + 1) * (3 * P.Y + 1) * (10 * P.Y + 1) * 544

theorem card_GamNZ_le (hP : Hyp P) :
    (GamNZ P).card ≤ (Gn P + 1) * (8 * P.D * P.Y * Kst P ^ (2 * RR P)) := by
  refine (Finset.card_le_card (GamNZ_subset P hP)).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ m ∈ Finset.range (Gn P + 1), (PathsAt P m).card ≤
        ∑ _m ∈ Finset.range (Gn P + 1), 8 * P.D * P.Y * Kst P ^ (2 * RR P) := by
        refine Finset.sum_le_sum fun m _ => ?_
        have hK : ∀ u, (nextSt P ((m : ℝ) / (Gn P : ℝ)) u).card ≤ Kst P := by
          intro u
          by_cases hu : u ∈ WC P
          · exact card_nextSt_le P _ u hu
          · have : nextSt P ((m : ℝ) / (Gn P : ℝ)) u = ∅ := by
              unfold nextSt
              exact Finset.filter_false_of_mem fun u' _ h => hu h.1
            rw [this]
            exact Nat.zero_le _
        have := path_card (WC P) (nextSt P ((m : ℝ) / (Gn P : ℝ))) (Kst P) hK (2 * RR P) (S0 P)
        refine this.trans ?_
        exact Nat.mul_le_mul_right _ (card_S0_le P)
    _ = (Gn P + 1) * (8 * P.D * P.Y * Kst P ^ (2 * RR P)) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

end KcThm26.SharpMT
