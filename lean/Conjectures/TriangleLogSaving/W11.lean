import Mathlib

namespace Wnt

open Finset

noncomputable section

private def F (A H x : ℕ) : ℕ := min (x-A) (A+2*H-x)
private def z (A H x : ℕ) : ℝ := (F A H x : ℝ) - (F A H (x-1) : ℝ)
private def D (A H h x : ℕ) : ℝ := ∑ a ∈ Finset.Ioc (x-h) x, z A H a
private def M (A H h n : ℕ) : ℝ := ∑ x ∈ Finset.Ico 1 n, D A H h x * D A H h (n-x)

private lemma fLipschitz (A H h x : ℕ) :
    |(F A H x : ℝ) - (F A H (x-h) : ℝ)| ≤ ((min h H : ℕ) : ℝ) := by
  have hu : (F A H x : ℝ) ≤ ((min h H + F A H (x-h) : ℕ) : ℝ) := by
    apply Nat.cast_le.mpr
    unfold F
    omega
  have hl : (F A H (x-h) : ℝ) ≤ ((min h H + F A H x : ℕ) : ℝ) := by
    apply Nat.cast_le.mpr
    unfold F
    omega
  rw [Nat.cast_add] at hu hl
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma zBound (A H a : ℕ) : |z A H a| ≤ 1 := by
  unfold z
  refine (fLipschitz A H 1 a).trans ?_
  exact_mod_cast min_le_left 1 H

private lemma zPrefix (A H x : ℕ) :
    (∑ a ∈ Finset.Ioc 0 x, z A H a) = (F A H x : ℝ) := by
  induction x with
  | zero => simp [F]
  | succ x ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le x), ih, z, Nat.add_sub_cancel]
    ring

private lemma zSum (A H N : ℕ) (hN : A+2*H ≤ N) :
    (∑ a ∈ Finset.Icc 1 N, z A H a) = 0 := by
  have he : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [he, zPrefix, show F A H N = 0 by unfold F; omega, Nat.cast_zero]

private lemma dEq (A H h x : ℕ) :
    D A H h x = (F A H x : ℝ) - (F A H (x-h) : ℝ) := by
  have hs := Finset.sum_Ioc_consecutive (z A H) (Nat.zero_le (x-h)) (Nat.sub_le x h)
  rw [zPrefix, zPrefix] at hs
  unfold D
  linarith

private lemma energy (A H N h : ℕ) :
    (∑ x ∈ Finset.Icc 1 (2*N), (D A H h x)^2) ≤ 4*(H:ℝ)*((min h H:ℕ):ℝ)^2 := by
  let T := Finset.Ioc A (A+2*H) ∪ Finset.Ioc (A+h) (A+h+2*H)
  let U := Finset.Icc 1 (2*N) ∩ T
  have hcard : U.card ≤ 4*H := by
    have hsub : U ⊆ T := Finset.inter_subset_right
    refine (Finset.card_le_card hsub).trans ?_
    unfold T
    refine (Finset.card_union_le _ _).trans ?_
    rw [Nat.card_Ioc, Nat.card_Ioc]
    omega
  have hcast : (U.card : ℝ) ≤ 4*(H:ℝ) := by exact_mod_cast hcard
  calc
    _ = ∑ x ∈ U, (D A H h x)^2 := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left ?_
      intro x hx hxu
      have ht : x ∉ T := fun hxt => hxu (Finset.mem_inter.mpr ⟨hx,hxt⟩)
      simp only [T, Finset.mem_union, Finset.mem_Ioc] at ht
      have hx₁ : F A H x = 0 := by unfold F; omega
      have hx₂ : F A H (x-h) = 0 := by unfold F; omega
      simp [dEq, hx₁, hx₂]
    _ ≤ ∑ _x ∈ U, ((min h H : ℕ) : ℝ)^2 := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [dEq]
      exact sq_le_sq.mpr ((fLipschitz A H h x).trans (le_abs_self _))
    _ = (U.card : ℝ) * ((min h H : ℕ) : ℝ)^2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcast (sq_nonneg _)

private lemma bulkVanish (A H h x : ℕ) (hx : x ≤ A) : D A H h x = 0 := by
  rw [dEq]
  have h₁ : x-A = 0 := by omega
  have h₂ : x-h-A = 0 := by omega
  simp [F, h₁, h₂]

private lemma mZero (A H h n : ℕ) (hn : n ≤ 2*A+1) : M A H h n = 0 := by
  unfold M
  apply sum_eq_zero
  intro x _
  by_cases hx : x ≤ A
  · rw [bulkVanish A H h x hx, zero_mul]
  · rw [bulkVanish A H h (n-x) (by omega), mul_zero]

private lemma bulkRise (A H x : ℕ) (hx : x ≤ A+H) :
    D A H H x = ((x-A : ℕ) : ℝ) := by
  have hf : F A H x = x-A := by
    unfold F
    exact min_eq_left (by omega)
  have hg : F A H (x-H) = 0 := by
    unfold F
    rw [show x-H-A = 0 by omega]
    simp
  rw [dEq, hf, hg, Nat.cast_zero, sub_zero]

private lemma bulkPoint (A H x : ℕ) (hx : x ≤ A+H) (hl : H ≤ 8*(x-A)) :
    (H:ℝ)/8 ≤ D A H H x := by
  rw [bulkRise A H x hx, div_le_iff₀ (by norm_num : (0:ℝ) < 8), mul_comm]
  exact_mod_cast hl

private lemma mLower (A H d : ℕ) (hH : 16 ≤ H) (hd : H/2 ≤ d) (hd' : d ≤ H) :
    (H:ℝ)^3/512 ≤ M A H H (2*A+d) := by
  let J := Icc (A+H/8+1) (A+H/4+1)
  have hj : J ⊆ Ico 1 (2*A+d) := by
    intro x hx
    obtain ⟨hl,hu⟩ := mem_Icc.mp hx
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  have hc : (H:ℝ)/8 ≤ (J.card:ℝ) := by
    have hh : H ≤ 8 * J.card := by
      dsimp only [J]
      rw [Nat.card_Icc]
      omega
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 8), mul_comm]
    exact_mod_cast hh
  have hnn (x : ℕ) : 0 ≤ D A H H x * D A H H (2*A+d-x) := by
    by_cases h1 : x ≤ A
    · rw [bulkVanish A H H x h1, zero_mul]
    by_cases h2 : 2*A+d-x ≤ A
    · rw [bulkVanish A H H _ h2, mul_zero]
    rw [bulkRise A H x (by omega), bulkRise A H (2*A+d-x) (by omega)]
    positivity
  unfold M
  calc
    _ = (H:ℝ)/8 * ((H:ℝ)/8 * ((H:ℝ)/8)) := by ring
    _ ≤ (J.card:ℝ) * ((H:ℝ)/8 * ((H:ℝ)/8)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ∑ _x ∈ J, (H:ℝ)/8 * ((H:ℝ)/8) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ J, D A H H x * D A H H (2*A+d-x) := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hl,hu⟩ := mem_Icc.mp hx
      have h1 := bulkPoint A H x (by omega) (by omega)
      have h2 := bulkPoint A H (2*A+d-x) (by omega) (by omega)
      exact mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hj (fun x _ _ => hnn x)

set_option maxHeartbeats 450000 in
private lemma logEnergy (k R N H h : ℕ) (hk : 4096 ≤ k) (hr : R = 2^k)
    (hn : N = R^2) (hh : H = k*R) (hb : k^6 ≤ R) (hh1 : 1 ≤ h) (hhN : h ≤ N) :
    4*(H:ℝ)*((min h H:ℕ):ℝ)^2 ≤ 64*(h:ℝ)*N*(Real.log (2*(N:ℝ)/h))^2 := by
  have pk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have ph : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by omega)
  have rp : (R:ℝ) = (2:ℝ)^k := by exact_mod_cast hr
  have pr : 0 < (R:ℝ) := by rw [rp]; positivity
  have np : (N:ℝ) = (R:ℝ)^2 := by exact_mod_cast hn
  have hp : (H:ℝ) = (k:ℝ)*R := by exact_mod_cast hh
  have ml : ((min h H:ℕ):ℝ) ≤ h := Nat.cast_le.mpr (min_le_left h H)
  have mr : ((min h H:ℕ):ℝ) ≤ H := Nat.cast_le.mpr (min_le_right h H)
  have l2 : 1/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  by_cases hs : h ≤ H*k^2
  · have sm : (h:ℝ)^2 ≤ (R:ℝ)^3 := by
      have hs' : (h:ℝ) ≤ (H:ℝ)*(k:ℝ)^2 := by exact_mod_cast hs
      have hb' : (k:ℝ)^6 ≤ R := by exact_mod_cast hb
      calc
        _ ≤ ((H:ℝ)*(k:ℝ)^2)^2 := pow_le_pow_left₀ ph.le hs' 2
        _ = (k:ℝ)^6*(R:ℝ)^2 := by rw [hp]; ring
        _ ≤ (R:ℝ)*(R:ℝ)^2 := mul_le_mul_of_nonneg_right hb' (sq_nonneg _)
        _ = _ := by ring
    have ratio : (R:ℝ) ≤ (2*(N:ℝ)/h)^2 := by
      rw [div_pow, le_div_iff₀ (by positivity : 0 < (h:ℝ)^2), np]
      calc
        _ ≤ (R:ℝ)*(R:ℝ)^3 := mul_le_mul_of_nonneg_left sm pr.le
        _ ≤ _ := by nlinarith only [sq_nonneg ((R:ℝ)^2)]
    have big : (k:ℝ)/4 ≤ Real.log (2*(N:ℝ)/h) := by
      have logR : Real.log (R:ℝ) = (k:ℝ)*Real.log 2 := by rw [rp, Real.log_pow]
      have lb := Real.log_le_log pr ratio
      rw [logR, Real.log_pow, Nat.cast_ofNat] at lb
      linarith only [lb, mul_le_mul_of_nonneg_left l2 pk.le]
    have ms : ((min h H:ℕ):ℝ)^2 ≤ (h:ℝ)*H := by
      rw [sq]
      exact mul_le_mul ml mr (by positivity) ph.le
    calc
      _ ≤ 4*(H:ℝ)*((h:ℝ)*H) := mul_le_mul_of_nonneg_left ms (by positivity)
      _ = 64*(h:ℝ)*N*((k:ℝ)/4)^2 := by rw [hp, np]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) big 2) (by positivity)
  · have hg : (H:ℝ)*(k:ℝ)^2 ≤ h := by exact_mod_cast (le_of_not_ge hs)
    have low : 1/2 ≤ Real.log (2*(N:ℝ)/h) := by
      apply l2.trans
      apply Real.log_le_log (by norm_num)
      rw [le_div_iff₀ ph]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hhN) (by norm_num)
    calc
      _ ≤ 4*(H:ℝ)*(H:ℝ)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) mr 2) (by positivity)
      _ = 4*((H:ℝ)*(k:ℝ)^2)*N := by rw [hp, np]; ring
      _ ≤ 4*(h:ℝ)*N := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hg (by norm_num)) (by positivity)
      _ ≤ 64*(h:ℝ)*N*(1/2:ℝ)^2 := by nlinarith only [show 0 ≤ (h:ℝ)*N by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) low 2) (by positivity)

private lemma tower (m : ℕ) (hm : 12 ≤ m) : 6*m ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; omega

private lemma chooseSize (X : ℕ) :
    ∃ k R N H j A : ℕ, X ≤ N ∧ 16 ≤ N ∧ 4096 ≤ k ∧ R = 2^k ∧ N = R^2 ∧
      H = k*R ∧ k^6 ≤ R ∧ 16 ≤ H ∧ 4*H ≤ N ∧ N = 2*A ∧ H = 2^j ∧ j < N := by
  let m := max X 12
  let k : ℕ := 2^m
  let R : ℕ := 2^k
  let N := R^2
  let H := k*R
  have hm : 12 ≤ m := le_max_right _ _
  have hx : X ≤ m := le_max_left _ _
  have hk : 4096 ≤ k := by
    change (2:ℕ)^12 ≤ 2^m
    exact Nat.pow_le_pow_right (by decide) hm
  have hmk : m < k := Nat.lt_two_pow_self
  have hkr : k < R := Nat.lt_two_pow_self
  have hrn : R ≤ N := by
    change R ≤ R^2
    nlinarith
  have hb : k^6 ≤ R := by
    change ((2:ℕ)^m)^6 ≤ 2^k
    rw [← pow_mul, mul_comm m]
    exact Nat.pow_le_pow_right (by decide) (tower m hm)
  have h4 : 4*k ≤ R := calc
    4*k ≤ k^2 := by nlinarith
    _ ≤ k^6 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ R := hb
  have h4H : 4*H ≤ N := by
    change 4*(k*R) ≤ R^2
    rw [← mul_assoc, sq]
    exact Nat.mul_le_mul_right R h4
  have hkj : H = 2^(m+k) := (pow_add (2:ℕ) m k).symm
  have hj : m+k < H := by rw [hkj]; exact Nat.lt_two_pow_self
  have hd : 2 ∣ N := by
    have h2 : 2 ∣ R := dvd_pow_self 2 (by omega : k ≠ 0)
    exact h2.trans (dvd_pow_self R (by decide : 2 ≠ 0))
  exact ⟨k,R,N,H,m+k,N/2,by omega,by omega,hk,rfl,rfl,rfl,hb,by omega,
    h4H,(Nat.mul_div_cancel' hd).symm,hkj,by omega⟩

private lemma logSizes (k R N H : ℕ) (hk : 4096 ≤ k) (hr : R = 2^k)
    (hn : N = R^2) (hh : H = k*R) (hb : k^6 ≤ R) :
    (k:ℝ) ≤ Real.log N ∧ Real.log N ≤ 2*(k:ℝ) ∧ Real.log N ≤ H ∧
    (H:ℝ)*(Real.log N)^2 ≤ N := by
  have he : Real.log N = 2*((k:ℝ)*Real.log 2) := by
    rw [hn, hr, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_pow]
    norm_num
  have h1 : (k:ℝ) ≤ Real.log N := by
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ Real.log 2 by
      linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α := ℝ) k)]
  have h2 : Real.log N ≤ 2*(k:ℝ) := by
    rw [he]
    gcongr
    nlinarith [mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by
      linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg (α := ℝ) k)]
  have hkR : k < R := by rw [hr]; exact Nat.lt_two_pow_self
  have hc : 4*k^3 ≤ R := calc
    4*k^3 ≤ k*k^3 := Nat.mul_le_mul_right _ (by omega)
    _ = k^4 := by ring
    _ ≤ k^6 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ R := hb
  have hc' : 4*(k:ℝ)^3 ≤ R := by exact_mod_cast hc
  refine ⟨h1,h2,h2.trans ?_,?_⟩
  · rw [hh, Nat.cast_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show 2 ≤ R by omega)) (by positivity)
  · have hp := (Nat.cast_nonneg (α := ℝ) k).trans h1
    rw [hn, Nat.cast_pow] at hp h2
    rw [hh, hn, Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ (k:ℝ)*R*(2*(k:ℝ))^2 := by gcongr
      _ = 4*(k:ℝ)^3*R := by ring
      _ ≤ (R:ℝ)^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hc' (by positivity)

private lemma invSum (N : ℕ) (I : Finset ℕ) (hi : I ⊆ range N) :
    (∑ i ∈ I, (1:ℝ)/(2:ℝ)^i) ≤ 64 := by
  calc
    _ ≤ ∑ i ∈ range N, (1:ℝ)/(2:ℝ)^i :=
      sum_le_sum_of_subset_of_nonneg hi (fun i _ _ => by positivity)
    _ = ∑ i ∈ range N, ((1:ℝ)/2)^i := by simp only [div_pow, one_pow]
    _ ≤ 64 := by
      rw [geom_sum_eq (by norm_num : (1:ℝ)/2 ≠ 1)]
      rw [div_le_iff_of_neg (by norm_num : (1:ℝ)/2 - 1 < 0)]
      linarith only [show 0 ≤ ((1:ℝ)/2)^N by positivity]

private lemma tailCount (A H N k R : ℕ) (hH : 16 ≤ H) (hN : 16 ≤ N)
    (hnA : N = 2*A) (hn : N = R^2) (hh : H = k*R)
    (hL : Real.log N ≤ 2*(k:ℝ)) :
    (1:ℝ)/4096*(H:ℝ) ≤ (((Icc 1 H).filter
      (fun d => (1:ℝ)/4096*(Real.log N)^2 <
        |M A H H (N+d) / ((H:ℝ)*N)|)).card:ℝ) := by
  have hph : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hpn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h2 : (H:ℝ)^2 = (k:ℝ)^2 * N := by rw [hh, hn, Nat.cast_pow, Nat.cast_mul, mul_pow]
  have ls := pow_le_pow_left₀ (Real.log_nonneg (show (1:ℝ) ≤ N by
    exact_mod_cast (show 1 ≤ N by omega))) hL 2
  have sub : Icc (H/2) H ⊆ (Icc 1 H).filter
      (fun d => (1:ℝ)/4096*(Real.log N)^2 <
        |M A H H (N+d) / ((H:ℝ)*N)|) := by
    intro d hd
    obtain ⟨hl,hu⟩ := mem_Icc.mp hd
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hu⟩, lt_of_lt_of_le ?_ (le_abs_self _)⟩
    rw [lt_div_iff₀ (by positivity : 0 < (H:ℝ)*N)]
    have lo := mLower A H d hH hl hu
    rw [← hnA] at lo
    calc
      _ ≤ (1:ℝ)/4096*(2*(k:ℝ))^2*((H:ℝ)*N) := by gcongr
      _ = (H:ℝ)^3/1024 := by
        have eq : (H:ℝ)^3 = H*((k:ℝ)^2*N) := by rw [← h2]; ring
        rw [eq]
        ring
      _ < (H:ℝ)^3/512 := by linarith only [show (0:ℝ) < (H:ℝ)^3 by positivity]
      _ ≤ _ := lo
  have hncard : H ≤ 2*(Icc (H/2) H).card := by rw [Nat.card_Icc]; omega
  have hc : (H:ℝ) ≤ 2*((Icc (H/2) H).card:ℝ) := by exact_mod_cast hncard
  exact le_trans (show (1:ℝ)/4096*(H:ℝ) ≤ ((Icc (H/2) H).card:ℝ) by
    linarith only [hc,hph]) (Nat.cast_le.mpr (card_le_card sub))

end

end Wnt

open Wnt



theorem Conjectures.TriangleLogSaving.W11 : (∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ X : ℕ, ∃ N : ℕ, X ≤ N ∧ 16 ≤ N ∧
∃ z : ℕ → ℝ, (∀ a, |z a| ≤ 1) ∧ (∑ a ∈ Finset.Icc 1 N, z a) = 0 ∧
let D := fun h x : ℕ => ∑ a ∈ Finset.Ioc (x-h) x, z a
let M := fun h n : ℕ => ∑ x ∈ Finset.Ico 1 n, D h x * D h (n-x)
let L := Real.log N
let I := (Finset.range N).filter fun i =>
  4*2^i ≤ N ∧ L ≤ (2:ℝ)^i ∧ (2:ℝ)^i*L^2 ≤ N
let A := fun h n : ℕ => M h n / ((h:ℝ)*N)
(∀ h : ℕ, 1 ≤ h → h ≤ N →
 (∑ x ∈ Finset.Icc 1 (2*N), (D h x)^2) ≤ B*h*N*(Real.log (2*(N:ℝ)/h))^2) ∧
(
  ∃ d : ℕ → ℕ,
   (∀ i ∈ I, let h : ℕ := 2^i
             1 ≤ d i ∧ d i ≤ h ∧
             (d i = h ∨ |A h (N+d i) + A h (N-d i)| ≤ 2*L)) ∧
   (∑ i ∈ I, (d i:ℝ)/(2:ℝ)^i) ≤ B
) ∧
 ∃ i ∈ I, let h : ℕ := 2^i
          1 ≤ c*L ∧
          c*(h:ℝ) ≤ (((Finset.Icc 1 h).filter
            (fun d => c*L^2 < |A h (N+d)|)).card:ℝ)) := by
  refine ⟨64, 1/4096, by norm_num, by norm_num, ?_⟩
  intro X
  obtain ⟨k,R,N,H,j,A,hx,hN,hk,hr,hn,hh,hb,hH,h4,hnA,hj,hjN⟩ := chooseSize X
  obtain ⟨hL1,hL2,hL3,hL4⟩ := logSizes k R N H hk hr hn hh hb
  refine ⟨N,hx,hN,z A H,zBound A H,zSum A H N (by omega),?_⟩
  intro D' M' L I V
  refine ⟨?_,?_,?_⟩
  · intro h h1 h2
    exact (energy A H N h).trans (logEnergy k R N H h hk hr hn hh hb h1 h2)
  · refine ⟨fun _ => 1,?_,?_⟩
    · intro i _
      refine ⟨le_rfl, (show 1 ≤ (2:ℕ)^i by exact Nat.succ_le_of_lt (by positivity)), Or.inr ?_⟩
      change |M A H (2^i) (N+1) / (((2^i:ℕ):ℝ)*N) +
        M A H (2^i) (N-1) / (((2^i:ℕ):ℝ)*N)| ≤ 2*Real.log N
      rw [mZero A H _ (N+1) (by omega), mZero A H _ (N-1) (by omega),
        zero_div, add_zero, abs_zero]
      exact mul_nonneg (by norm_num) ((Nat.cast_nonneg k).trans hL1)
    · simpa only [Nat.cast_one] using invSum N I (Finset.filter_subset _ _)
  · have hjI : j ∈ I := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjN,?_,?_,?_⟩
      · rwa [← hj]
      · simpa only [hj, Nat.cast_pow, Nat.cast_ofNat] using hL3
      · simpa only [hj, Nat.cast_pow, Nat.cast_ofNat] using hL4
    refine ⟨j,hjI,?_⟩
    dsimp only
    rw [← hj]
    refine ⟨?_, tailCount A H N k R hH hN hnA hn hh hL2⟩
    change 1 ≤ 1/4096*Real.log N
    have hk' : (4096:ℝ) ≤ k := by exact_mod_cast hk
    linarith only [hk',hL1]
