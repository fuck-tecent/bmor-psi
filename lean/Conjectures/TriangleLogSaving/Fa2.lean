import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.MetricSpace.Basic
import Conjectures.TriangleLogSaving.Fr1
import Conjectures.TriangleLogSaving.Fr2
import Conjectures.TriangleLogSaving.Fa2.Summability
import Conjectures.TriangleLogSaving.Fa2.Bessel

open scoped BigOperators Classical
open Conjectures.TriangleLogSaving.Fa2

theorem Conjectures.TriangleLogSaving.Fa2 : (let c : ℕ → ℕ → ℝ := fun a n => if n = 0 then 0 else
  ∏ p ∈ n.primeFactors, (-1:ℝ)^(n.factorization p - 1) *
    ((if p ∣ a then 0 else ((p:ℝ)/((p:ℝ)-1))^2) - 1)
let μ : ℕ → ℝ := fun n => (ArithmeticFunction.moebius n:ℝ)
let J := fun (A B : ℕ) (H : ℝ) =>
  let g : ℝ := Nat.gcd A B
  let t := Int.fract (H/g)
  g^2/((A:ℝ)*B)*t*(1-t)
let K := fun (d e : ℕ) (H : ℝ) =>
  let R := Finset.Icc 1 ⌊H^2⌋₊
  ∑ r ∈ R, ∑ s ∈ R, μ r * μ s * J (d*r^2) (e*s^2) H
∀ a : ℕ, 1 ≤ a → ∃ A : ℝ, 0 < A ∧
∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
let I := Finset.Icc 1 D
|(∑ d ∈ I, ∑ e ∈ I, c a d * c a e * K d e H)/Real.sqrt H - A| ≤ ε) := by
  intro c μ J K a ha
  have hfr1 := Conjectures.TriangleLogSaving.Fr1
  dsimp only at hfr1
  rcases hfr1 with ⟨_, hI_pos, hFr1_de⟩
  set Ival : ℝ := ∫ y in Set.Ioi (0 : ℝ), Int.fract (1 / y ^ 2) * (1 - Int.fract (1 / y ^ 2))
  let fTerm : ℕ × ℕ → ℝ := fun p =>
    if 1 ≤ p.1 ∧ 1 ≤ p.2 then cFn a p.1 * cFn a p.2 * (Ival * ∑' z : ℕ × ℕ, LFn p.1 p.2 z) else 0
  have hs_abs : Summable (fun p : ℕ × ℕ => |fTerm p|) := by
    have h := summable_double_c_L ha Ival (le_of_lt hI_pos)
    refine h.congr fun p => ?_
    dsimp [fTerm]
    split_ifs <;> simp
  have hs : Summable fTerm := Summable.of_abs hs_abs
  set A : ℝ := ∑' p : ℕ × ℕ, fTerm p
  have hconv : ∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
      ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
      let I := Finset.Icc 1 D
      |(∑ d ∈ I, ∑ e ∈ I, cFn a d * cFn a e * KFn d e H) / Real.sqrt H - A| ≤ ε := by
    intro ε hε
    have hhas : HasSum fTerm A := hs.hasSum
    change Filter.Tendsto (fun s : Finset (ℕ × ℕ) => ∑ b ∈ s, fTerm b) Filter.atTop (nhds A) at hhas
    rw [Metric.tendsto_atTop] at hhas
    obtain ⟨F0, hF0⟩ := hhas (ε / 2) (half_pos hε)
    set D0 : ℕ := max 1 (F0.sup (fun p => max p.1 p.2))
    refine ⟨D0, le_max_left 1 _, fun D hD => ?_⟩
    set I := Finset.Icc 1 D
    set Fbox := I ×ˢ I
    have hS_close : |∑ d ∈ I, ∑ e ∈ I, cFn a d * cFn a e * (Ival * ∑' z : ℕ × ℕ, LFn d e z) - A| ≤ ε / 2 := by
      have hclose := hF0 (Fbox ∪ F0) Finset.subset_union_right
      rw [Real.dist_eq] at hclose
      have hsum_eq : ∑ p ∈ Fbox ∪ F0, fTerm p =
          ∑ d ∈ I, ∑ e ∈ I, cFn a d * cFn a e * (Ival * ∑' z : ℕ × ℕ, LFn d e z) := by
        have hdrop : ∑ p ∈ Fbox ∪ F0, fTerm p = ∑ p ∈ Fbox, fTerm p := by
          symm
          refine Finset.sum_subset Finset.subset_union_left fun p hp hnot => ?_
          have hpF0 : p ∈ F0 := (Finset.mem_union.mp hp).resolve_left hnot
          have hle_sup : max p.1 p.2 ≤ F0.sup (fun q => max q.1 q.2) :=
            Finset.le_sup (f := fun q : ℕ × ℕ => max q.1 q.2) hpF0
          have hp1D : p.1 ≤ D := le_trans (le_max_left _ _) (le_trans hle_sup (le_trans (le_max_right 1 _) hD))
          have hp2D : p.2 ≤ D := le_trans (le_max_right _ _) (le_trans hle_sup (le_trans (le_max_right 1 _) hD))
          have hnot_pos : ¬ (1 ≤ p.1 ∧ 1 ≤ p.2) := by
            intro hpos
            exact hnot (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hpos.1, hp1D⟩,
              Finset.mem_Icc.mpr ⟨hpos.2, hp2D⟩⟩)
          dsimp [fTerm]
          simp only [hnot_pos, ↓reduceIte]
        rw [hdrop, Finset.sum_product]
        refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
        dsimp [fTerm]
        simp only [hd1, he1, and_self, ↓reduceIte]
      rw [hsum_eq] at hclose
      exact le_of_lt hclose
    set M : ℝ := 1 + ∑ d ∈ I, ∑ e ∈ I, |cFn a d * cFn a e|
    have hM_pos : 0 < M := by
      have : 0 ≤ ∑ d ∈ I, ∑ e ∈ I, |cFn a d * cFn a e| :=
        Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun e _ => abs_nonneg _
      linarith
    set δ : ℝ := ε / (2 * M)
    have hδ_pos : 0 < δ := div_pos hε (by linarith)
    have hex_H : ∀ p : ℕ × ℕ, ∃ H1 : ℝ, 2 ≤ H1 ∧
        (p ∈ Fbox → ∀ H : ℝ, H1 ≤ H →
          |KFn p.1 p.2 H / Real.sqrt H - Ival * ∑' z : ℕ × ℕ, LFn p.1 p.2 z| ≤ δ) := by
      intro p
      by_cases hp : p ∈ Fbox
      · rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        have h1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hp1).1
        have h2 : 1 ≤ p.2 := (Finset.mem_Icc.mp hp2).1
        obtain ⟨H1, hH1_ge, hH1⟩ := (hFr1_de p.1 p.2 h1 h2).2 δ hδ_pos
        exact ⟨H1, hH1_ge, fun _ => hH1⟩
      · exact ⟨2, le_rfl, fun h => absurd h hp⟩
    choose Hfn hHfn_ge hHfn using hex_H
    set H0 : ℝ := 2 + ∑ p ∈ Fbox, Hfn p
    have hH0_ge2 : 2 ≤ H0 := by
      have : 0 ≤ ∑ p ∈ Fbox, Hfn p := Finset.sum_nonneg fun p _ => by linarith [hHfn_ge p]
      linarith
    refine ⟨H0, hH0_ge2, fun H hH => ?_⟩
    have hH_ge_each : ∀ p ∈ Fbox, Hfn p ≤ H := by
      intro p hp
      have hle : Hfn p ≤ ∑ q ∈ Fbox, Hfn q :=
        Finset.single_le_sum (fun q _ => by linarith [hHfn_ge q]) hp
      linarith
    have hdiff_H : |(∑ d ∈ I, ∑ e ∈ I, cFn a d * cFn a e * KFn d e H) / Real.sqrt H -
        ∑ d ∈ I, ∑ e ∈ I, cFn a d * cFn a e * (Ival * ∑' z : ℕ × ℕ, LFn d e z)| ≤ ε / 2 := by
      have hrew : (∑ d ∈ I, ∑ e ∈ I, cFn a d * cFn a e * KFn d e H) / Real.sqrt H -
          ∑ d ∈ I, ∑ e ∈ I, cFn a d * cFn a e * (Ival * ∑' z : ℕ × ℕ, LFn d e z) =
          ∑ d ∈ I, ∑ e ∈ I, cFn a d * cFn a e *
            (KFn d e H / Real.sqrt H - Ival * ∑' z : ℕ × ℕ, LFn d e z) := by
        rw [Finset.sum_div]
        simp_rw [Finset.sum_div]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => by ring
      rw [hrew]
      calc
        |∑ d ∈ I, ∑ e ∈ I, cFn a d * cFn a e *
            (KFn d e H / Real.sqrt H - Ival * ∑' z : ℕ × ℕ, LFn d e z)|
          ≤ ∑ d ∈ I, |∑ e ∈ I, cFn a d * cFn a e *
              (KFn d e H / Real.sqrt H - Ival * ∑' z : ℕ × ℕ, LFn d e z)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d ∈ I, ∑ e ∈ I, |cFn a d * cFn a e *
              (KFn d e H / Real.sqrt H - Ival * ∑' z : ℕ × ℕ, LFn d e z)| :=
            Finset.sum_le_sum fun d _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d ∈ I, ∑ e ∈ I, |cFn a d * cFn a e| * δ := by
            refine Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun e he => ?_
            rw [abs_mul]
            have hp : (d, e) ∈ Fbox := Finset.mem_product.mpr ⟨hd, he⟩
            exact mul_le_mul_of_nonneg_left (hHfn (d, e) hp H (hH_ge_each (d, e) hp)) (abs_nonneg _)
        _ = (∑ d ∈ I, ∑ e ∈ I, |cFn a d * cFn a e|) * δ := by
            simp_rw [← Finset.sum_mul]
        _ ≤ M * δ := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (le_of_lt hδ_pos)
        _ = ε / 2 := by dsimp [δ]; field_simp [ne_of_gt hM_pos]
    have htri : |(∑ d ∈ I, ∑ e ∈ I, cFn a d * cFn a e * KFn d e H) / Real.sqrt H - A| ≤
        |(∑ d ∈ I, ∑ e ∈ I, cFn a d * cFn a e * KFn d e H) / Real.sqrt H -
          ∑ d ∈ I, ∑ e ∈ I, cFn a d * cFn a e * (Ival * ∑' z : ℕ × ℕ, LFn d e z)| +
        |∑ d ∈ I, ∑ e ∈ I, cFn a d * cFn a e * (Ival * ∑' z : ℕ × ℕ, LFn d e z) - A| := by
      have := abs_add_le
        ((∑ d ∈ I, ∑ e ∈ I, cFn a d * cFn a e * KFn d e H) / Real.sqrt H -
          ∑ d ∈ I, ∑ e ∈ I, cFn a d * cFn a e * (Ival * ∑' z : ℕ × ℕ, LFn d e z))
        (∑ d ∈ I, ∑ e ∈ I, cFn a d * cFn a e * (Ival * ∑' z : ℕ × ℕ, LFn d e z) - A)
      simpa using this
    exact le_trans htri (by linarith only [hdiff_H, hS_close])
  have hA_pos : 0 < A := by
    have hfr2 := Conjectures.TriangleLogSaving.Fr2 a ha
    dsimp only at hfr2
    rcases hfr2 with ⟨η, hη, D1, hD1, hFr2_D⟩
    obtain ⟨D0, hD0, hD0_conv⟩ := hconv (η / 2) (half_pos hη)
    set D := max D0 D1
    have hD_ge1 : 1 ≤ D := le_trans hD0 (le_max_left _ _)
    obtain ⟨H1, hH1_ge, hH1⟩ := hFr2_D D (le_max_right _ _)
    obtain ⟨H2, hH2_ge, hH2⟩ := hD0_conv D (le_max_left _ _)
    set H := max H1 H2
    have hH_ge2 : 2 ≤ H := le_trans hH1_ge (le_max_left _ _)
    have hH_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr (by linarith only [hH_ge2])
    have hlow_fr2 : η * Real.sqrt H ≤
        ∑ l ∈ (Finset.Icc ⌈Real.sqrt (2 * H)⌉₊ ⌊Real.sqrt (3 * H)⌋₊).filter
            (fun l => Squarefree l ∧ Nat.Coprime l a),
          ((∑ d ∈ Finset.Icc 1 D, ∑ r ∈ Finset.Icc 1 ⌊H ^ 2⌋₊,
              if l ^ 2 ∣ d * r ^ 2 then cFn a d * muFn r / ((d : ℝ) * r ^ 2) else 0) *
            (l : ℝ) ^ 2 * Real.sin (Real.pi * H / (l : ℝ) ^ 2) / Real.pi) ^ 2 :=
      hH1 H (le_max_left _ _)
    have hlow_bessel := fa2_lower_bound_from_bessel (a := a) hD_ge1 hH_ge2
    dsimp only at hlow_bessel
    have hlow_sum : 2 * η * Real.sqrt H ≤
        ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, cFn a d * cFn a e * KFn d e H := by
      have h2 := mul_le_mul_of_nonneg_left hlow_fr2 (by norm_num : (0 : ℝ) ≤ 2)
      rw [← mul_assoc] at h2
      exact le_trans h2 hlow_bessel
    have hlow_div : 2 * η ≤
        (∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, cFn a d * cFn a e * KFn d e H) / Real.sqrt H := by
      rw [le_div_iff₀ hH_pos]
      exact hlow_sum
    have hclose := hH2 H (le_max_right _ _)
    dsimp only at hclose
    have habs_le := (abs_le.mp hclose).2
    linarith only [hη, hlow_div, habs_le]
  have hc_eq : ∀ n : ℕ, c a n = cFn a n := fun _ => rfl
  have hK_eq : ∀ (d e : ℕ) (H : ℝ), K d e H = KFn d e H := fun _ _ _ => rfl
  refine ⟨A, hA_pos, fun ε hε => ?_⟩
  obtain ⟨D0, hD0, hD0_conv⟩ := hconv ε hε
  refine ⟨D0, hD0, fun D hD => ?_⟩
  obtain ⟨H0, hH0, hH0_conv⟩ := hD0_conv D hD
  refine ⟨H0, hH0, fun H hH => ?_⟩
  simpa only [hc_eq, hK_eq] using hH0_conv H hH
