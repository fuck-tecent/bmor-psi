import Conjectures.Goldbach.Ms03WeightedBonferroniAndTwoClassApSieve
import Conjectures.Goldbach.Ge05BoxCrt
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.ExponentialBounds

theorem gsSum {α : Type} (F : Finset α) (P : Finset ℕ) (h : ℕ → α → Prop)
    [∀ p, DecidablePred (h p)] (m : ℕ)
    (bon : ∀ (P : Finset ℕ) (x : ℕ → ℝ) (m : ℕ),
      (∀ p ∈ P, 0 ≤ x p ∧ x p ≤ 1) →
      P.prod (fun p => 1 - x p) ≤ (Finset.Icc 0 (2*m)).sum
        (fun k => (-1 : ℝ)^k * (P.powersetCard k).sum (fun I => I.prod x))) :
    ((F.filter (fun x => ∀ p ∈ P, ¬ h p x)).card : ℝ) ≤
    ∑ k ∈ Finset.Icc 0 (2*m), (-1:ℝ)^k * ∑ I ∈ P.powersetCard k,
      ((F.filter (fun x => ∀ p ∈ I, h p x)).card : ℝ) := by
  classical
  have hp (a : α) : (if ∀ p ∈ P, ¬ h p a then (1:ℝ) else 0) ≤
      ∑ k ∈ Finset.Icc 0 (2*m), (-1:ℝ)^k * ∑ I ∈ P.powersetCard k,
        if ∀ p ∈ I, h p a then (1:ℝ) else 0 := by
    have h01 (p : ℕ) : 1 - (if h p a then (1:ℝ) else 0) =
        if ¬ h p a then (1:ℝ) else 0 := by by_cases hp : h p a <;> simp [hp]
    have h' := bon P (fun p => if h p a then (1:ℝ) else 0) m
      (fun p _ => by by_cases hp : h p a <;> simp [hp])
    simpa only [h01, Finset.prod_boole] using h'
  have ht := Finset.sum_le_sum (s := F) (fun a _ => hp a)
  rw [Finset.sum_boole, Finset.sum_comm] at ht
  refine ht.trans_eq (Finset.sum_congr rfl fun k _ => ?_)
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [Finset.sum_boole]

open Finset

theorem gsBound (P : Finset ℕ) (W m : ℕ) (hW : 3 ≤ W) (hp : P.card ≤ W)
    (F G : Finset ℕ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (hb : ∀ k ∈ Finset.Icc 0 (2*m), ∀ I ∈ P.powersetCard k, |F I - G I| ≤ C) :
    (∑ k ∈ Finset.Icc 0 (2*m), (-1:ℝ)^k * ∑ I ∈ P.powersetCard k, F I) ≤
    (∑ k ∈ Finset.Icc 0 (2*m), (-1:ℝ)^k * ∑ I ∈ P.powersetCard k, G I) +
      (W:ℝ)^(2*m+1) * C := by
  have hw : (3 : ℝ) ≤ W := by exact_mod_cast hW
  have hgeo (n : ℕ) : (∑ k ∈ Icc 0 n, (W : ℝ)^k) ≤ (W : ℝ)^(n+1) := by
    induction n with
    | zero => simp; linarith
    | succ n ih =>
      rw [sum_Icc_succ_top (by omega), pow_succ (W : ℝ) (n+1)]
      nlinarith only [ih, hw, show 0 ≤ (W : ℝ)^(n+1) by positivity]
  rw [← sub_le_iff_le_add', ← sum_sub_distrib]
  apply le_trans _ (mul_le_mul_of_nonneg_right (hgeo (2*m)) hc)
  rw [Finset.sum_mul]
  refine sum_le_sum fun k hk => ?_
  rw [← mul_sub, ← sum_sub_distrib]
  apply (le_abs_self _).trans
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (hb k hk)).trans
  rw [sum_const, nsmul_eq_mul, card_powersetCard]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast ((Nat.choose_le_pow P.card k).trans (Nat.pow_le_pow_left hp k))) hc

theorem gsAsymp (d : ℕ) :
    ∃ W₀ : ℕ, 3 ≤ W₀ ∧ ∀ W R : ℕ, W₀ ≤ W →
    W ^ ⌈(Real.log (Real.log W))^2⌉₊ ≤ R →
    ∃ m : ℕ, W^(2*m) ≤ R ∧
      (2:ℝ)^d * (W:ℝ)^(4*m+1) ≤ (R:ℝ) / (2 * (Real.log W)^5) ∧
      500 * Real.log (Real.log W) ≤ (m : ℝ) := by
  have hlim : Filter.Tendsto (fun W : ℕ => Real.log (Real.log (W : ℝ)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
    (hlim.eventually (Filter.eventually_ge_atTop ((d:ℝ) + 3000)))
  refine ⟨max N 3, le_max_right _ _, ?_⟩
  intro W R hW hR
  have hw3 : 3 ≤ W := (le_max_right _ _).trans hW
  have hw2 : (2:ℝ) ≤ W := by exact_mod_cast (show 2 ≤ W by omega)
  have hwpos : (0:ℝ) < W := by linarith
  have hl : 0 < Real.log W := Real.log_pos (by linarith)
  let t := Real.log (Real.log (W:ℝ))
  have ht : (d:ℝ) + 3000 ≤ t := hN W ((le_max_left _ _).trans hW)
  have ht3 : 3000 ≤ t := by linarith only [ht,Nat.cast_nonneg (α := ℝ) d]
  let m := ⌈500 * t⌉₊
  let k := ⌈t^2⌉₊
  have hm : (m:ℝ) < 500*t+1 := Nat.ceil_lt_add_one (by linarith only [ht3])
  have hk : t^2 ≤ (k:ℝ) := Nat.le_ceil _
  have hmk : d + (4*m+1) + (1+5) ≤ k := by
    have hreal : (d:ℝ) + (4*(m:ℝ)+1) + (1+5) ≤ (k:ℝ) := by
      nlinarith only [ht,ht3,hm,hk,mul_le_mul_of_nonneg_right ht3
        (show 0 ≤ t by linarith only [ht3])]
    exact_mod_cast hreal
  refine ⟨m,(Nat.pow_le_pow_right (by omega : 0 < W) (by omega : 2*m ≤ k)).trans hR,
    ?_,Nat.le_ceil _⟩
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (W:ℝ)^d * (W:ℝ)^(4*m+1) * ((W:ℝ)^1 * (W:ℝ)^5) := by
      rw [pow_one]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hw2 d) (by positivity))
        (mul_le_mul hw2 (pow_le_pow_left₀ hl.le (Real.log_le_self hwpos.le) 5)
          (by positivity) hwpos.le) (by positivity) (by positivity)
    _ = (W:ℝ)^(d+(4*m+1)+(1+5)) := by simp only [pow_add]
    _ ≤ (W:ℝ)^k := pow_le_pow_right₀ (by linarith) hmk
    _ ≤ (R:ℝ) := by exact_mod_cast hR

theorem gsTail (W m : ℕ) (hw : 3 ≤ W) (hm : 500 * Real.log (Real.log W) ≤ (m : ℝ)) :
    (10 * Real.log (Real.log W))^(2*m+1) / ((2*m+1).factorial:ℝ) ≤ 1 / (2 * (Real.log W)^5) := by
  let L := Real.log (Real.log W)
  have h : 1 ≤ Real.log W := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact (Real.exp_one_lt_d9.le).trans (by linarith [show (3:ℝ) ≤ W by exact_mod_cast hw])
  have hl : 0 ≤ L := Real.log_nonneg h
  have hp : 0 < Real.log W := by linarith
  have h25 : Real.exp (25*L) ≤ (2:ℝ)^(2*m) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_exp,Real.log_pow]
    push_cast
    change 500 * L ≤ (m : ℝ) at hm
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) m]
  have h20 : Real.exp (20*L) * (Real.log W)^5 ≤ (2:ℝ)^(2*m) := by
    rw [show (Real.log W)^5 = Real.exp (5*L) by unfold L; rw [← Real.exp_log (pow_pos hp 5), Real.log_pow]; norm_num ,
      ← Real.exp_add, show 20*L+5*L=25*L by ring]
    exact h25
  have hb := Real.pow_div_factorial_le_exp (20*L) (show 0 ≤ 20*L by positivity) (2*m+1)
  calc
    _ = ((20*L)^(2*m+1) / ((2*m+1).factorial:ℝ)) / (2:ℝ)^(2*m+1) := by
      change (10*L)^(2*m+1) / _ = _
      rw [show 20*L=2*(10*L) by ring, mul_pow]
      field_simp
      simp only [mul_pow]; ring
    _ ≤ Real.exp (20*L) / (2:ℝ)^(2*m+1) := div_le_div_of_nonneg_right hb (by positivity)
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ (2:ℝ) (2*m)]
      linarith

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.Ge05BoxSieve : (by
  classical
  exact
    let box := fun (d R : ℕ) (b : Fin d → ℤ) =>
      Fintype.piFinset (fun i => Finset.Ico (b i) (b i + R))
    let hit := fun (d : ℕ) (E : ∀ p : ℕ, Finset (Fin d → ZMod p)) (p : ℕ) (x : Fin d → ℤ) =>
      (fun i => (x i : ZMod p)) ∈ E p
    let μ := fun (d : ℕ) (E : ∀ p : ℕ, Finset (Fin d → ZMod p)) (p : ℕ) =>
      ((E p).card : ℝ) / (p : ℝ)^d
    ∀ d : ℕ, 1 ≤ d →
    ∃ W₀ : ℕ, 3 ≤ W₀ ∧ ∀ W R : ℕ, W₀ ≤ W →
      W ^ ⌈(Real.log (Real.log W))^2⌉₊ ≤ R →
      ∀ (P : Finset ℕ) (b : Fin d → ℤ) (E : ∀ p : ℕ, Finset (Fin d → ZMod p)),
      (∀ p ∈ P, p.Prime ∧ p ≤ W) →
      (∑ p ∈ P, μ d E p) ≤ 10 * Real.log (Real.log W) →
      (((box d R b).filter (fun x => ∀ p ∈ P, ¬ hit d E p x)).card : ℝ) ≤
        (R : ℝ)^d * ((∏ p ∈ P, (1 - μ d E p)) + 1 / (Real.log W)^5)) := by
  classical
  intro box hit μ d hd
  obtain ⟨W₀,h₀,h⟩ := gsAsymp d
  refine ⟨W₀,h₀,?_⟩
  intro W R hW hR P b E hp hmass
  obtain ⟨m,hpow,herr,hm⟩ := h W R hW hR
  have hw := h₀.trans hW
  have bon := Conjectures.Goldbach.Ms03WeightedBonferroniAndTwoClassApSieve.1
  have hμ (p : ℕ) (h : p ∈ P) : 0 ≤ μ d E p ∧ μ d E p ≤ 1 := by
    have hpos := (hp p h).1.pos
    let _ : NeZero p := ⟨hpos.ne'⟩
    have hcard : (E p).card ≤ p^d := by
      apply (E p).card_le_univ.trans
      simp [ZMod.card]
    unfold μ
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hcard)⟩
  let F := fun I : Finset ℕ => (((box d R b).filter (fun x => ∀ p ∈ I, hit d E p x)).card : ℝ)
  let G := fun I : Finset ℕ => (R : ℝ)^d * ∏ p ∈ I, μ d E p
  let C := (2:ℝ)^d * (W:ℝ)^(2*m) * (R:ℝ)^(d-1)
  have hb (k : ℕ) (hk : k ∈ Finset.Icc 0 (2*m)) (I : Finset ℕ) (hi : I ∈ P.powersetCard k) :
      |F I - G I| ≤ C := by
    obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hi
    have hmod : ∏ p ∈ I, p ≤ W^(2*m) := by
      calc
        _ ≤ ∏ _p ∈ I, W := Finset.prod_le_prod' (fun p h => (hp p (hsub h)).2)
        _ = W^k := by rw [Finset.prod_const,hcard]
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (Finset.mem_Icc.mp hk).2
    have hh := Conjectures.Goldbach.Ge05BoxCrt d hd I R b E (fun p h => (hp p (hsub h)).1)
      (hmod.trans hpow)
    refine le_trans hh ?_
    unfold C
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hmod) (by positivity)) (by positivity)
  have hpc : P.card ≤ W := by
    have hsub : P ⊆ Finset.Icc 1 W := fun p h =>
      Finset.mem_Icc.mpr ⟨(hp p h).1.pos,(hp p h).2⟩
    simpa [Nat.card_Icc] using Finset.card_le_card hsub
  have h1 := gsSum (box d R b) P (hit d E) m (fun P x m h => (bon P x m h).1)
  have h2 := gsBound P W m hw hpc F G C (by unfold C; positivity) hb
  refine (h1.trans h2).trans ?_
  let T : ℝ := ∑ k ∈ Finset.Icc 0 (2*m), (-1:ℝ)^k * ∑ I ∈ P.powersetCard k, ∏ p ∈ I, μ d E p
  have eq : (∑ k ∈ Finset.Icc 0 (2*m), (-1:ℝ)^k * ∑ I ∈ P.powersetCard k, G I) =
      (R:ℝ)^d * T := by
    unfold T G
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.mul_sum, mul_left_comm]
  have hT : T - (∏ p ∈ P, (1 - μ d E p)) ≤ 1 / (2 * (Real.log W)^5) := by
    have hh := (bon P (μ d E) (2*m) hμ).2.2
    refine (abs_le.mp (hh.1.trans hh.2)).2.trans ?_
    apply le_trans _ (gsTail W m hw hm)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀
      (Finset.sum_nonneg (fun i hi => (hμ i hi).1)) hmass _) (by positivity)
  have hE : (W:ℝ)^(2*m+1)*C ≤ (R:ℝ)^d * (1 / (2 * (Real.log W)^5)) := by
    unfold C
    calc
      _ = (2:ℝ)^d * (W:ℝ)^(4*m+1) * (R:ℝ)^(d-1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right herr (show 0 ≤ (R:ℝ)^(d-1) by positivity)
      _ = _ := by rw [show (R:ℝ)^d = (R:ℝ)^(d-1)*R by rw [← pow_succ,Nat.sub_add_cancel hd]]; ring
  rw [eq]
  have hm' := mul_le_mul_of_nonneg_left hT (show 0 ≤ (R:ℝ)^d by positivity)
  rw [show 1 / (Real.log W)^5 = 2 * (1 / (2 * (Real.log W)^5)) by ring]
  linarith only [hm',hE]
