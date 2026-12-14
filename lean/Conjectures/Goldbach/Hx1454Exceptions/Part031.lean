import Conjectures.Goldbach.Hx1454Exceptions.Part002
import Conjectures.Goldbach.Hx1454Exceptions.Part027
import Conjectures.Goldbach.Hx1454Exceptions.Part030

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.TablePowerScales -/
section
namespace HXEX19.TablePower

open EndpointPowers

variable (p : Params) {Q S N P B : ℝ} {K : ℕ}

set_option maxRecDepth 16384 in
private theorem scale_gap_large (hgap : (2 : ℝ)^629 < Q^p.gap) : 2048 < Q^p.gap := by
  calc
    (2048 : ℝ) = 2^11 := by norm_num
    _ ≤ 2^629 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    _ < _ := hgap

set_option maxRecDepth 16384 in
theorem S_lower (hQ : 1 < Q) (hgap : (2 : ℝ)^629 < Q^p.gap) (hS : S = Q^p.a) :
    2048 ≤ S := by
  rw [hS]
  apply (scale_gap_large p hgap).le.trans
  apply Real.rpow_le_rpow_of_exponent_le hQ.le
  unfold Params.gap
  linarith only [p.hu, p.hw, p.scales.2.2.1]

set_option maxRecDepth 16384 in
theorem four_mul_S_sq_lt_P (hQ : 1 < Q) (hgap : (2 : ℝ)^629 < Q^p.gap)
    (hS : S = Q^p.a) (hP : Q^(1-p.u) ≤ P) : 4 * S^2 < P := by
  have hq : 0 < Q := zero_lt_one.trans hQ
  have hs : 0 < S := by rw [hS]; positivity
  have h4 : 4 < Q^p.gap := lt_trans (by norm_num) (scale_gap_large p hgap)
  calc
    4 * S^2 < Q^p.gap * S^2 := mul_lt_mul_of_pos_right h4 (pow_pos hs 2)
    _ ≤ Q^(1-p.u) := by
      rw [hS, ← Real.rpow_mul_natCast hq.le, ← Real.rpow_add hq]
      apply Real.rpow_le_rpow_of_exponent_le hQ.le
      push_cast
      unfold Params.gap
      linarith only [p.hw, p.scales.2.2.2.1]
    _ ≤ P := hP

set_option maxRecDepth 16384 in
theorem Q_lt_S_cube (hQ : 1 < Q) (hgap : (2 : ℝ)^629 < Q^p.gap) (hS : S = Q^p.a) :
    Q < S^3 := by
  have hg : 0 < p.gap := by
    have h1 : 1 < Q^p.gap := lt_trans (by norm_num) (scale_gap_large p hgap)
    exact lt_of_not_ge fun h => h1.not_ge (Real.rpow_le_one_of_one_le_of_nonpos hQ.le h)
  calc
    Q = Q^(1 : ℝ) := (Real.rpow_one Q).symm
    _ < S^3 := by
      rw [hS, ← Real.rpow_mul_natCast (zero_lt_one.trans hQ).le]
      apply Real.rpow_lt_rpow_of_exponent_lt hQ
      push_cast
      unfold Params.gap at hg
      unfold Params.a
      linarith only [hg, p.hu, p.dlo]

set_option maxRecDepth 16384 in
theorem Q_sq_lt_S_sixth (hQ : 1 < Q) (hgap : (2 : ℝ)^629 < Q^p.gap)
    (hS : S = Q^p.a) : Q^2 < S^6 := by
  calc
    Q^2 < (S^3)^2 := pow_lt_pow_left₀ (Q_lt_S_cube p hQ hgap hS)
      (zero_lt_one.trans hQ).le (by norm_num)
    _ = S^6 := by ring

set_option maxRecDepth 16384 in
theorem S_fifth_le_Q_sq (hQ : 1 < Q) (hS : S = Q^p.a) : S^5 ≤ Q^2 := by
  rw [hS, ← Real.rpow_mul_natCast (zero_lt_one.trans hQ).le, ← Real.rpow_two]
  apply Real.rpow_le_rpow_of_exponent_le hQ.le
  push_cast
  linarith only [p.scales.2.2.2.1]

set_option maxRecDepth 16384 in
theorem B_eq_rpow (hQ : 1 < Q) (hS : S = Q^p.a) (hB : B = Q^2 / S) :
    B = Q^p.b := by
  rw [hB, hS, Params.b, Real.rpow_sub (zero_lt_one.trans hQ), Real.rpow_two]

set_option maxRecDepth 16384 in
theorem S_fourth_le_B (hQ : 1 < Q) (hS : S = Q^p.a) (hB : B = Q^2 / S) :
    S^4 ≤ B := by
  have hs : 0 < S := hS.symm ▸ Real.rpow_pos_of_pos (zero_lt_one.trans hQ) p.a
  rw [hB, le_div_iff₀ hs, ← pow_succ]
  exact S_fifth_le_Q_sq p hQ hS

set_option maxRecDepth 16384 in
theorem N_le_B (hQ : 1 < Q) (hS : S = Q^p.a) (hN : N = Q^(p.ν-p.u))
    (hB : B = Q^2 / S) : N ≤ B := by
  obtain ⟨_, _, _, _, _, _, hnb⟩ := p.sample_tests (r := 1) (by linarith only [p.hu]) le_rfl
  rw [hN, B_eq_rpow p hQ hS hB]
  exact Real.rpow_le_rpow_of_exponent_le hQ.le hnb

set_option maxRecDepth 16384 in
theorem mul_128_S_le_B (hQ : 1 < Q) (hgap : (2 : ℝ)^629 < Q^p.gap)
    (hS : S = Q^p.a) (hB : B = Q^2 / S) : 128 * S ≤ B := by
  have hl := S_lower p hQ hgap hS
  have hs : 1 ≤ S := by linarith only [hl]
  calc
    128 * S ≤ S * S := mul_le_mul_of_nonneg_right (by linarith only [hl]) (zero_le_one.trans hs)
    _ = S^2 := (sq S).symm
    _ ≤ S^4 := pow_le_pow_right₀ hs (by norm_num)
    _ ≤ B := S_fourth_le_B p hQ hS hB

set_option maxRecDepth 16384 in
theorem one_le_PS_div_Q (hQ : 1 < Q) (hS : S = Q^p.a) (hP : Q^(1-p.u) ≤ P) :
    1 ≤ P * S / Q := by
  have hq : 0 < Q := zero_lt_one.trans hQ
  rw [one_le_div hq, hS]
  calc
    Q = Q^(1 : ℝ) := (Real.rpow_one Q).symm
    _ ≤ Q^(1-p.u+p.a) := Real.rpow_le_rpow_of_exponent_le hQ.le
      (by linarith only [p.scales.2.2.1, p.budget, p.hw])
    _ = Q^(1-p.u) * Q^p.a := Real.rpow_add hq _ _
    _ ≤ P * Q^p.a := mul_le_mul_of_nonneg_right hP (by positivity)

set_option maxRecDepth 16384 in
theorem PS_div_Q_le_S (hQ : 1 < Q) (hS : S = Q^p.a) (hPQ : P ≤ Q) :
    P * S / Q ≤ S := by
  have hq : 0 < Q := zero_lt_one.trans hQ
  rw [div_le_iff₀ hq, mul_comm S Q, hS]
  exact mul_le_mul_of_nonneg_right hPQ (by positivity)

set_option maxRecDepth 16384 in
theorem mul_16_Q_div_P_le_B (hQ : 1 < Q) (hgap : (2 : ℝ)^629 < Q^p.gap)
    (hS : S = Q^p.a) (hP : Q^(1-p.u) ≤ P) (hB : B = Q^2 / S) : 16 * Q / P ≤ B := by
  have hq : 0 < Q := zero_lt_one.trans hQ
  have hp : 0 < P := (Real.rpow_pos_of_pos hq _).trans_le hP
  have hr : Q / P ≤ S := by
    rw [div_le_iff₀ hp, mul_comm S P]
    exact (one_le_div hq).mp (one_le_PS_div_Q p hQ hS hP)
  calc
    16 * Q / P = 16 * (Q / P) := mul_div_assoc _ _ _
    _ ≤ 128 * S := mul_le_mul (by norm_num) hr (by positivity) (by norm_num)
    _ ≤ B := mul_128_S_le_B p hQ hgap hS hB

set_option maxRecDepth 16384 in
theorem grid_lower (hK : K = ⌈1024 * B⌉₊) : 1024 * B ≤ (K : ℝ) := by
  rw [hK]
  exact Nat.le_ceil _

set_option maxRecDepth 16384 in
theorem grid_upper (hQ : 1 < Q) (hS : S = Q^p.a) (hB : B = Q^2 / S)
    (hK : K = ⌈1024 * B⌉₊) : (K : ℝ) ≤ 2 * 1024 * B := by
  have hb : 1 ≤ B := by
    rw [B_eq_rpow p hQ hS hB]
    exact Real.one_le_rpow hQ.le (by linarith only [p.scales.2.2.2.2.1])
  rw [hK]
  linarith only [hb, Nat.ceil_lt_add_one (show 0 ≤ 1024 * B by positivity)]

set_option maxRecDepth 16384 in
theorem grid_le_Q_sq (hQ : 1 < Q) (hgap : (2 : ℝ)^629 < Q^p.gap)
    (hS : S = Q^p.a) (hB : B = Q^2 / S) (hK : K = ⌈1024 * B⌉₊) : (K : ℝ) ≤ Q^2 := by
  have hl := S_lower p hQ hgap hS
  have hs : 0 < S := by linarith only [hl]
  have hb : 0 ≤ B := by rw [hB]; positivity
  calc
    (K : ℝ) ≤ 2 * 1024 * B := grid_upper p hQ hS hB hK
    _ ≤ S * B := mul_le_mul_of_nonneg_right (by linarith only [hl]) hb
    _ = Q^2 := by rw [hB, mul_div_cancel₀ _ hs.ne']

end HXEX19.TablePower
end

/- Goldbach19.SampleTrim -/
section
namespace HXEX19.Sample

open Finset

variable {I A : Finset (ℕ × ℕ)} {J : Finset ℕ} {g : ℕ × ℕ → ℕ} {K S : ℕ}
  {T U R W L μ : ℝ}

private theorem count_on_fiber {P Q : ℕ × ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    {b : Prop} [Decidable b] (h : ∀ w, Q w → (P w ↔ b)) :
    (((I.filter P).filter Q).card : ℝ) = if b then ((I.filter Q).card : ℝ) else 0 := by
  rw [filter_comm, filter_congr (p := P) (q := fun _ => b)
    (fun w hw => h w (mem_filter.mp hw).2), filter_const]
  split <;> simp

private theorem n_subtable (h : A ⊆ I) (g : ℕ × ℕ → ℕ) (y : ℕ) :
    n A g y ≤ n I g y :=
  Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h))

private theorem tagEnergy_subtable (h : A ⊆ I) (g : ℕ × ℕ → ℕ) (K S : ℕ) :
    tagEnergy A g K S ≤ tagEnergy I g K S := by
  refine sum_le_sum fun y _ => sum_le_sum fun p _ => ?_
  unfold np
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr
    (card_le_card (filter_subset_filter _ h))) 2

private theorem n_eq_sum_tags (hI : I ⊆ table J S) (g : ℕ × ℕ → ℕ) (y : ℕ) :
    n I g y = ∑ p ∈ band S, np I g y p := by
  have hm : ∀ w ∈ I.filter (fun w => g w = y), w.2 ∈ band S :=
    fun _ hw => (mem_product.mp (hI (mem_filter.mp hw).1)).2
  unfold n np
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := band S) hm, Nat.cast_sum]
  simp only [filter_filter]

theorem trim_cells (hg : ∀ w ∈ I, g w < K) (hT : 0 ≤ T)
    (h15 : ∀ D ⊆ I, energy D g K ≤ 42*T*D.card + 46*U) :
    ∃ A ⊆ I, (∀ y, n A g y ≤ 128*T) ∧ energy I g K ≤ energy A g K + 69*U := by
  let A := I.filter fun w => n I g (g w) ≤ 128*T
  let D := I.filter fun w => ¬ n I g (g w) ≤ 128*T
  have hD : D ⊆ I := filter_subset _ _
  have ha (y : ℕ) : n A g y = if n I g y ≤ 128*T then n I g y else 0 := by
    apply count_on_fiber
    intro w hw
    rw [hw]
  have hd (y : ℕ) : n D g y = if ¬ n I g y ≤ 128*T then n I g y else 0 := by
    apply count_on_fiber
    intro w hw
    rw [hw]
  refine ⟨A, filter_subset _ _, fun y => ?_, ?_⟩
  · rw [ha]
    split
    · assumption
    · positivity
  have hsplit : energy I g K = energy A g K + energy D g K := by
    unfold energy
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : n I g y ≤ 128*T <;> simp [ha, hd, h]
  have hcount : (D.card : ℝ) = ∑ y ∈ range K, n D g y := by
    have hm : ∀ w ∈ D, g w ∈ range K := fun w hw => mem_range.mpr (hg w (hD hw))
    rw [card_eq_sum_card_fiberwise (f := g) (t := range K) hm, Nat.cast_sum]
    rfl
  have hmass : 128*T*D.card ≤ energy D g K := by
    rw [hcount, mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [hd]
    split
    · next h =>
        rw [sq]
        exact mul_le_mul_of_nonneg_right (le_of_not_ge h) (Nat.cast_nonneg _)
    · simp
  rw [hsplit]
  linarith only [hmass, h15 D hD, mul_nonneg hT (Nat.cast_nonneg D.card)]

theorem trim_tags (hI : I ⊆ table J S) (hμ : 0 ≤ μ) (hR : ∀ y, n I g y ≤ R) (K : ℕ) :
    ∃ A ⊆ I, (∀ y p, np A g y p ≤ μ) ∧
      μ * (energy I g K - energy A g K) ≤ 2*R * tagEnergy I g K S := by
  let A := I.filter fun w => np I g (g w) w.2 ≤ μ
  have hA : A ⊆ I := filter_subset _ _
  have ha (y p : ℕ) : np A g y p = if np I g y p ≤ μ then np I g y p else 0 := by
    apply count_on_fiber
    intro w hw
    rw [hw.1, hw.2]
  refine ⟨A, hA, fun y p => ?_, ?_⟩
  · rw [ha]
    split <;> assumption
  unfold energy tagEnergy
  rw [← sum_sub_distrib, mul_sum, mul_sum]
  refine sum_le_sum fun y _ => ?_
  have hcost : μ * (n I g y - n A g y) ≤ ∑ p ∈ band S, (np I g y p)^2 := by
    rw [n_eq_sum_tags hI, n_eq_sum_tags (hA.trans hI), ← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun p _ => ?_
    rw [ha]
    split
    · rw [sub_self, mul_zero]
      exact sq_nonneg _
    · next h =>
        rw [sub_zero, sq]
        exact mul_le_mul_of_nonneg_right (le_of_not_ge h) (Nat.cast_nonneg _)
  have hn := n_subtable hA g y
  have hr : 0 ≤ R := (show 0 ≤ n I g y from Nat.cast_nonneg _).trans (hR y)
  calc
    _ = (n I g y + n A g y) * (μ * (n I g y - n A g y)) := by ring
    _ ≤ _ := mul_le_mul (by linarith only [hn, hR y]) hcost
      (mul_nonneg hμ (sub_nonneg.mpr hn)) (by positivity)

theorem trim (hI : I ⊆ table J S) (hg : ∀ w ∈ I, g w < K)
    (hW : 0 < W) (h11 : W ≤ energy I g K) (hT : 0 ≤ T) (hTS : T ≤ S)
    (h15 : ∀ D ⊆ I, energy D g K ≤ 42*T*D.card + 46*(S:ℝ)*J.card*L)
    (h16 : tagEnergy I g K S ≤ 1024*(S:ℝ)*J.card)
    (hbudget : 69*(S:ℝ)*J.card*L ≤ W/4) (hμ : μ = 2^20*(S:ℝ)^2*J.card/W) :
    ∃ A ⊆ I, (∀ y, n A g y ≤ 128*T) ∧ (∀ y p, np A g y p ≤ μ) ∧
      W/2 ≤ energy A g K := by
  have hpos : 0 < μ := by
    obtain ⟨w, hw⟩ : I.Nonempty := by
      by_contra he
      have : W ≤ 0 := by simpa [not_nonempty_iff_eq_empty.mp he, energy, n] using h11
      exact hW.not_ge this
    obtain ⟨hj, hp⟩ := mem_product.mp (hI hw)
    have hN : 0 < J.card := card_pos.mpr ⟨_, hj⟩
    have hS : 0 < S := (card_pos.mpr ⟨_, hp⟩).trans_le (card_band_le S)
    rw [hμ]
    positivity
  obtain ⟨B, hB, hcap, hfirst⟩ := trim_cells (U := (S:ℝ)*J.card*L) hg hT
    (fun D hD => by simpa only [mul_assoc] using h15 D hD)
  obtain ⟨A, hA, htag, hsecond⟩ := trim_tags (hB.trans hI) hpos.le hcap K
  refine ⟨A, hA.trans hB, fun y => (n_subtable hA g y).trans (hcap y), htag, ?_⟩
  have hloss : energy B g K - energy A g K ≤ W/4 := by
    apply (mul_le_mul_iff_right₀ hpos).mp
    calc
      _ ≤ 2*(128*T) * tagEnergy B g K S := hsecond
      _ ≤ 2*(128*T) * (1024*(S:ℝ)*J.card) := mul_le_mul_of_nonneg_left
        ((tagEnergy_subtable hB g K S).trans h16) (by positivity)
      _ ≤ 2*(128*(S:ℝ)) * (1024*(S:ℝ)*J.card) :=
        mul_le_mul_of_nonneg_right (by linarith only [hTS]) (by positivity)
      _ = μ * (W/4) := by rw [hμ]; field_simp; ring
  linarith only [h11, hfirst, hbudget, hloss]

theorem trim_table {X : ℕ} {t : AddCircle (1:ℝ)} (hK : 0 < K)
    (hW : 0 < W) (h11 : W ≤ energy (table J S) (bin X K t) K)
    (hT : 0 ≤ T) (hTS : T ≤ S)
    (h15 : ∀ D ⊆ table J S, energy D (bin X K t) K ≤ 42*T*D.card + 46*(S:ℝ)*J.card*L)
    (h16 : tagEnergy (table J S) (bin X K t) K S ≤ 1024*(S:ℝ)*J.card)
    (hbudget : 69*(S:ℝ)*J.card*L ≤ W/4) :
    ∃ A ⊆ table J S, (∀ y, n A (bin X K t) y ≤ 128*T) ∧
      (∀ y p, np A (bin X K t) y p ≤ 2^20*(S:ℝ)^2*J.card/W) ∧
      W/2 ≤ energy A (bin X K t) K :=
  trim (Subset.refl _) (fun w _ => cell_lt hK (Collision.orbitLabel X t w))
    hW h11 hT hTS h15 h16 hbudget rfl

end HXEX19.Sample
end

/- Goldbach19.TablePowerTrim -/
section
namespace HXEX19.TablePower

open EndpointPowers

variable (p : Params) {Q S N W V L R : ℝ}

theorem multiplicity_power (hQ : 0 < Q) : Q * Q^(-p.g) = Q^(2*p.v) := by
  rw [show 2*p.v = 1 + -p.g by linarith only [p.scales.2.1], Real.rpow_add hQ,
    Real.rpow_one]

private theorem trim_scales (hQ : 1 ≤ Q) (hS : S = Q^p.a) :
    Q^(2*p.v) ≤ S * Q^(-p.u) ∧ 1 ≤ S * (Q^(-p.u))^3 := by
  have hq := zero_lt_one.trans_le hQ
  rw [hS, ← Real.rpow_add hq, ← Real.rpow_mul_natCast hq.le, ← Real.rpow_add hq]
  constructor
  · apply Real.rpow_le_rpow_of_exponent_le hQ
    have hs := (p.sample_tests (r := 1) (sub_le_self _ p.hu) le_rfl).2.2.2.2.2.1
    linarith only [hs, p.hu]
  · apply Real.one_le_rpow hQ
    push_cast
    linarith only [p.scales.2.2.1, p.budget, p.hw]

theorem trim_budget (hQ : 1 ≤ Q) (hS : S = Q^p.a) (hN : 0 < N)
    (hL : L ≤ Q^(2*p.v)) (hW : 2^227*N*S^2*Q^(-p.u) ≤ W) :
    0 < W ∧ 69*S*N*L ≤ W/4 := by
  have hq := zero_lt_one.trans_le hQ
  have hs : 0 < S := hS.symm ▸ Real.rpow_pos_of_pos hq _
  have hu := Real.rpow_pos_of_pos hq (-p.u)
  refine ⟨lt_of_lt_of_le (by positivity) hW, ?_⟩
  calc
    69*S*N*L ≤ 69*S*N*(S*Q^(-p.u)) :=
      mul_le_mul_of_nonneg_left (hL.trans (trim_scales p hQ hS).1) (by positivity)
    _ = 69 * (N*S^2*Q^(-p.u)) := by ring
    _ ≤ (2^227 / 4) * (N*S^2*Q^(-p.u)) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (2^227*N*S^2*Q^(-p.u))/4 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hW (by norm_num)

theorem retained_moments (hQ : 1 ≤ Q) (hS : S = Q^p.a) (hN : 0 < N)
    (hW : 2^227*N*S^2*Q^(-p.u) ≤ W) (hkeep : W/2 ≤ V) (hR : R ≤ 128*S) :
    0 < V ∧ 2*R*N ≤ V ∧ 2^27*S^5*N^3 ≤ V^3 := by
  have hq := zero_lt_one.trans_le hQ
  have hs : 0 < S := hS.symm ▸ Real.rpow_pos_of_pos hq _
  have hu := Real.rpow_pos_of_pos hq (-p.u)
  obtain ⟨hm, hc⟩ := trim_scales p hQ hS
  have h1 : 1 ≤ S * Q^(-p.u) := by
    have hv : 0 ≤ 2 * p.v := by unfold Params.v; linarith only [p.hw]
    exact (Real.one_le_rpow hQ hv).trans hm
  have hlow : 512 * (N*S^2*Q^(-p.u)) ≤ V := by
    calc
      _ ≤ (2^227/2)*(N*S^2*Q^(-p.u)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2^227*N*S^2*Q^(-p.u))/2 := by ring
      _ ≤ _ := (div_le_div_of_nonneg_right hW (by norm_num)).trans hkeep
  refine ⟨lt_of_lt_of_le (by positivity) hlow, ?_, ?_⟩
  · calc
      2*R*N ≤ 2*(128*S)*N := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hR (by norm_num)) hN.le
      _ ≤ 512*S*N := by linarith only [mul_pos hs hN]
      _ ≤ 512*S*N*(S*Q^(-p.u)) := le_mul_of_one_le_right (by positivity) h1
      _ = 512*(N*S^2*Q^(-p.u)) := by ring
      _ ≤ _ := hlow
  · calc
      2^27*S^5*N^3 ≤ 2^27*S^5*N^3*(S*(Q^(-p.u))^3) :=
        le_mul_of_one_le_right (by positivity) hc
      _ = (512*(N*S^2*Q^(-p.u)))^3 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hlow 3

end HXEX19.TablePower
end

/- Goldbach19.TablePowerSample -/
section
namespace HXEX19.TablePower

open EndpointPowers Finset Sample

variable {J : Finset ℕ} {S K : ℕ} {g : ℕ × ℕ → ℕ} {T W L Q : ℝ}
  {I : Finset (ℕ × ℕ)}

structure Retained (J : Finset ℕ) (S K : ℕ) (g : ℕ × ℕ → ℕ) (T W : ℝ)
    (I : Finset (ℕ × ℕ)) : Prop where
  sub : I ⊆ table J S
  valid : ∀ w ∈ I, g w < K
  cells : ∀ y, n I g y ≤ 128*T
  tags : ∀ y s, np I g y s ≤ 2^20*(S:ℝ)^2*J.card/W
  tagSq : tagEnergy I g K S ≤ 2^10*(S:ℝ)*J.card
  keep : W/2 ≤ energy I g K
  pos : 0 < energy I g K
  cap : energy I g K ≤ 128*((J.card:ℝ)*S^2)
  cut : 2*(128*T)*J.card ≤ energy I g K
  big : 2^27*(S:ℝ)^5*J.card^3 ≤ (energy I g K)^3

theorem Retained.one_le_mu (h : Retained J S K g T W I) :
    1 ≤ 2^20*(S:ℝ)^2*J.card/W := by
  obtain ⟨w, hw⟩ : I.Nonempty := by
    by_contra he
    have hz : energy I g K = 0 := by simp [not_nonempty_iff_eq_empty.mp he, energy, n]
    exact h.pos.ne' hz
  refine le_trans ?_ (h.tags (g w) w.2)
  unfold np
  have hc : 1 ≤ (I.filter fun u => g u = g w ∧ u.2 = w.2).card :=
    card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, rfl, rfl⟩⟩
  exact_mod_cast hc

theorem retained_cap (hI : I ⊆ table J S) (hg : ∀ w ∈ I, g w < K)
    (hc : ∀ y, n I g y ≤ 128*T) (hTS : T ≤ S) :
    energy I g K ≤ 128*((J.card:ℝ)*S^2) := by
  have hsum : (∑ y ∈ range K, n I g y) = (I.card:ℝ) := by
    rw [card_eq_sum_card_fiberwise (s := I) (t := range K) (f := g)
      (fun w hw => mem_range.mpr (hg w hw)), Nat.cast_sum]
    rfl
  have hcard : (I.card:ℝ) ≤ J.card*(S:ℝ) := by
    have h := card_le_card hI
    rw [table, card_product] at h
    exact_mod_cast h.trans (Nat.mul_le_mul_left _ (card_band_le S))
  calc
    energy I g K ≤ ∑ y ∈ range K, (128*(S:ℝ))*n I g y := by
      refine sum_le_sum fun y _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right ((hc y).trans
        (mul_le_mul_of_nonneg_left hTS (by norm_num))) (Nat.cast_nonneg _)
    _ = 128*(S:ℝ)*I.card := by rw [← mul_sum, hsum]
    _ ≤ 128*(S:ℝ)*(J.card*(S:ℝ)) := mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = _ := by ring

theorem exists_retained (p : Params) (hQ : 1 ≤ Q) (hS : (S:ℝ) = Q^p.a)
    (hN : (J.card:ℝ) = Q^(p.ν-p.u)) (hL : L ≤ Q^(2*p.v))
    (hT : 0 ≤ T) (hTS : T ≤ S) (hg : ∀ w ∈ table J S, g w < K)
    (hW : 2^227*(J.card:ℝ)*S^2*Q^(-p.u) ≤ W) (h11 : W ≤ energy (table J S) g K)
    (h15 : ∀ D ⊆ table J S, energy D g K ≤ 42*T*D.card + 46*(S:ℝ)*J.card*L)
    (h16 : tagEnergy (table J S) g K S ≤ 1024*(S:ℝ)*J.card) :
    ∃ I, Retained J S K g T W I := by
  have hn : 0 < (J.card:ℝ) := hN.symm ▸ Real.rpow_pos_of_pos (zero_lt_one.trans_le hQ) _
  obtain ⟨hw, hbudget⟩ := trim_budget p hQ hS hn hL hW
  obtain ⟨I, hi, hc, ht, he⟩ := Sample.trim (Subset.refl _) hg hw h11 hT hTS
    h15 h16 hbudget rfl
  have hgi : ∀ w ∈ I, g w < K := fun w hw => hg w (hi hw)
  obtain ⟨hv, hcut, hbig⟩ := retained_moments p hQ hS hn hW he
    (mul_le_mul_of_nonneg_left hTS (by norm_num : (0:ℝ) ≤ 128))
  refine ⟨I, hi, hgi, hc, ht, ?_, he, hv, retained_cap hi hgi hc hTS, hcut, hbig⟩
  rw [show (2:ℝ)^10 = 1024 by norm_num]
  refine le_trans ?_ h16
  refine sum_le_sum fun y _ => sum_le_sum fun s _ => ?_
  unfold np
  exact pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hi))) 2

end HXEX19.TablePower
end

/- Goldbach19.TablePowerGrid -/
section
namespace HXEX19.TablePower

open EndpointPowers Finset ArcChoice Sample

variable (p : Params) {Q P V W τ L : ℝ} {X S K : ℕ} {J : Finset ℕ}
  {ψ : ℝ → ℝ} {δ : ℝ} {t : AddCircle (1:ℝ)}

set_option maxRecDepth 16384 in
theorem folding_scales (hQ : 0 < Q) (hτ : 0 < τ) (hv : V^2/(4*τ) = Q^(3-2*p.v)) :
    2*τ*Q^3/V^2 = Q^(2*p.v)/2 ∧ 4*τ*Q^2/V^2 = Q^(-p.g) := by
  have ht : 0 < Q^(3-2*p.v) := Real.rpow_pos_of_pos hQ _
  have he := (div_eq_iff (show 4*τ ≠ 0 by positivity)).mp hv
  rw [he]
  have h₃ : Q^(2*p.v) * Q^(3-2*p.v) = Q^3 := by
    rw [← Real.rpow_add hQ, show 2*p.v + (3-2*p.v) = ↑(3:ℕ) by push_cast; ring,
      Real.rpow_natCast]
  have h₂ : Q^(-p.g) * Q^(3-2*p.v) = Q^2 := by
    rw [← Real.rpow_add hQ, show -p.g + (3-2*p.v) = 2 by linarith only [p.scales.2.1],
      Real.rpow_two]
  constructor
  · rw [← h₃]; field_simp; norm_num
  · rw [← h₂]; field_simp

set_option maxRecDepth 16384 in
theorem grid_inputs (hQ : 1 < Q) (hgap : (2:ℝ)^629 < Q^p.gap)
    (hX : Q^2 = 4*(X:ℝ)) (hS : (S:ℝ) = Q^p.a) (hN : (J.card:ℝ) = Q^(p.ν-p.u))
    (hK : K = ⌈1024 * (4*(X:ℝ)/S)⌉₊) :
    (J.card:ℝ) ≤ 4*(X:ℝ)/S ∧ 16 ≤ 4*(X:ℝ)/S ∧ 4*(X:ℝ)/S ≤ K ∧
    4*S < K ∧ K ≤ 4*X ∧ 4*X < S^6 := by
  have hB : 4*(X:ℝ)/S = Q^2/S := by rw [hX]
  have hs := S_lower p hQ hgap hS
  have hb := mul_128_S_le_B p hQ hgap hS hB
  have hk := grid_lower hK
  refine ⟨N_le_B p hQ hS hN hB, by linarith only [hs, hb],
    by linarith only [hs, hb, hk], ?_, ?_, ?_⟩
  · exact_mod_cast (show 4*(S:ℝ) < K by linarith only [hs, hb, hk])
  · exact_mod_cast (grid_le_Q_sq p hQ hgap hS hB hK).trans_eq hX
  · exact_mod_cast hX.symm.trans_lt (Q_sq_lt_S_sixth p hQ hgap hS)

set_option maxRecDepth 16384 in
theorem exists_retained_grid (hx : 0 < X) (hb : Block ψ X δ t J V P)
    (hQ : 1 < Q) (hgap : (2:ℝ)^629 < Q^p.gap) (hX : Q^2 = 4*(X:ℝ))
    (hS : (S:ℝ) = Q^p.a) (hN : (J.card:ℝ) = Q^(p.ν-p.u))
    (hPQ : P ≤ Q) (hK : K = ⌈1024 * (4*(X:ℝ)/S)⌉₊) (hL : L ≤ Q^(2*p.v))
    (hW : 2^227*(J.card:ℝ)*S^2*Q^(-p.u) ≤ W)
    (h11 : W ≤ energy (table J S) (bin X K t) K)
    (h15 : ∀ D ⊆ table J S, energy D (bin X K t) K ≤
      42*(P*S/Q)*D.card + 46*(S:ℝ)*J.card*L) :
    ∃ I, Retained J S K (bin X K t) (P*S/Q) W I ∧ LiftGraph.TwoCells I (bin X K t) := by
  obtain ⟨hn, h16, hk, h4, _, hy⟩ := grid_inputs p hQ hgap hX hS hN hK
  have hkp : 0 < K := (Nat.zero_le _).trans_lt h4
  have hp := zero_lt_one.trans_le hb.2.2.1
  have hq := zero_lt_one.trans hQ
  obtain ⟨I, hi⟩ := exists_retained p hQ.le hS hN hL (by positivity : 0 ≤ P*S/Q)
    (PS_div_Q_le_S p hQ hS hPQ) (fun w _ => cell_lt hkp (Collision.orbitLabel X t w))
    hW h11 h15 (tagEnergy_le (Subset.refl _) hb.1 hn h16 hk hy)
  exact ⟨I, hi, two_cells hx hb hi.sub hk h4⟩

end HXEX19.TablePower
end
