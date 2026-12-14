import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanQuotientDenseDivisors.LargeDCounts
import Conjectures.Goldbach.AlpogeAquilaGrhShortVonMangoldtRow.Core

open Finset

namespace GoldbachDenseDivisors

noncomputable section

def regime1Pred (N : ℕ) (x y : ℕ × ℕ) : Prop :=
  min (x.1 * x.2) (y.1 * y.2) ≤ ⌊(N : ℝ) ^ ((3 : ℝ) / 100)⌋₊

theorem not_regime1Pred (N : ℕ) (x y : ℕ × ℕ) :
    ¬ regime1Pred N x y ↔
      ⌊(N : ℝ) ^ ((3 : ℝ) / 100)⌋₊ < prodNat x ∧
      ⌊(N : ℝ) ^ ((3 : ℝ) / 100)⌋₊ < prodNat y := by
  rw [regime1Pred, not_le, lt_min_iff]

def regime1CountAt : MomentKernel := fun N a q t D k l R I =>
  if min k l ≤ ⌊(N : ℝ) ^ ((3 : ℝ) / 100)⌋₊ then countAt N a q t D k l R I else 0

def frozenMomentRegime1 (N a h V W R : ℕ) : ℝ :=
  frozenMoment regime1CountAt N a h V W R

theorem regime1_count_partition (N a h V W R : ℕ) :
    frozenMoment countAt N a h V W R =
      frozenMomentRegime1 N a h V W R +
      frozenMoment (fun N a q t D k l R I =>
        if ⌊(N : ℝ) ^ ((3 : ℝ) / 100)⌋₊ < k ∧ ⌊(N : ℝ) ^ ((3 : ℝ) / 100)⌋₊ < l
        then countAt N a q t D k l R I else 0) N a h V W R := by
  unfold frozenMomentRegime1 frozenMoment totalForm regime1CountAt
  simp only [← sum_add_distrib, ← mul_add]
  refine sum_congr rfl fun q _ => sum_congr rfl fun t _ => sum_congr rfl fun v _ =>
    sum_congr rfl fun z _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hp : regime1Pred N x y
  · have hn := mt (not_regime1Pred N x y).mpr (not_not_intro hp)
    simp only [regime1Pred] at hp
    rw [ite_eq_left hp, ite_eq_right hn, add_zero]
  · have hy := (not_regime1Pred N x y).mp hp
    simp only [regime1Pred] at hp
    rw [ite_eq_right hp, ite_eq_left hy, zero_add]

theorem regime1_gap_of_divisors {N a q t r k l : ℕ} (hN : k.Coprime N)
    (hq : a*r*q < N) (ht : a*r*t < N)
    (hk : k ∣ N-a*r*q) (hl : l ∣ N-a*r*t) :
    k.gcd l ∣ max q t - min q t := by
  let g := k.gcd l
  have h₁ : a*r*q ≡ N [MOD g] :=
    (Nat.modEq_iff_dvd' hq.le).mpr ((Nat.gcd_dvd_left k l).trans hk)
  have h₂ : a*r*t ≡ N [MOD g] :=
    (Nat.modEq_iff_dvd' ht.le).mpr ((Nat.gcd_dvd_right k l).trans hl)
  have hunit : g.Coprime (a*r*q) :=
    (show (a*r*q).Coprime g from
      h₁.gcd_eq.trans (hN.coprime_dvd_left (Nat.gcd_dvd_left k l)).symm).symm
  have he := Nat.ModEq.cancel_left_of_coprime (Nat.coprime_mul_iff_right.mp hunit).1
    (h₁.trans h₂.symm)
  rcases le_total q t with h | h
  · rw [max_eq_right h, min_eq_left h]
    exact (Nat.modEq_iff_dvd' h).mp he
  · rw [max_eq_left h, min_eq_right h]
    exact (Nat.modEq_iff_dvd' h).mp he.symm

def regime1Q (N a R : ℕ) : Finset ℕ :=
  (Icc 1 ((N-1)/(a*R))).filter (fun q : ℕ =>
    q.Coprime N ∧ (N : ℝ)^(49/100 : ℝ) < (q : ℝ))

def regime1V (N V W q : ℕ) : Finset ℕ :=
  q.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N)

def regime1Weight (N h U V W M q r : ℕ) : ℝ :=
  ∑ v ∈ (regime1V N V W q).filter (fun v => M < (q/v)*r), A_fn N h U q v

def regime1Factors (N a J K : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc (J+1) N) ×ˢ (Icc (J+1) N)).filter (fun x : ℕ × ℕ =>
    prodNat x ≤ N ∧ (prodNat x).Coprime (a*N) ∧ K < prodNat x)

private theorem sourcePairs_regime1 (N a q J K : ℕ) :
    sourcePairs N a q J K = (regime1Factors N a J K).filter (fun x => (prodNat x).Coprime q) := by
  ext x
  simp only [sourcePairs, regime1Factors, S_fn, mem_filter, Nat.coprime_mul_iff_right, prodNat]
  tauto

def regime1Line (N a r q k : ℕ) : Prop :=
  a*r*q < N ∧ k ∣ N-a*r*q

instance (N a r q k : ℕ) : Decidable (regime1Line N a r q k) := by
  unfold regime1Line; infer_instance

private theorem regime1_coprime_on_line {N a r q k : ℕ} (hN : k.Coprime N)
    (h : regime1Line N a r q k) : k.Coprime q := by
  have he : a*r*q ≡ N [MOD k] := (Nat.modEq_iff_dvd' h.1.le).mpr h.2
  exact (Nat.coprime_mul_iff_left.mp (he.gcd_eq.trans hN.symm)).2.symm

def regime1Periods (R G G₀ Y k l : ℕ) : Prop :=
  R ≤ G * k.lcm l ∧ k.gcd l ≤ G₀ ∧ k.lcm l ≤ R ∧ R < k.lcm l * Y

instance (R G G₀ Y k l : ℕ) : Decidable (regime1Periods R G G₀ Y k l) := by
  unfold regime1Periods; infer_instance

def regime1Separated (U H q t : ℕ) : Prop :=
  q.gcd t ≤ U ∧ (q+H < t ∨ t+H < q)

instance (U H q t : ℕ) : Decidable (regime1Separated U H q t) := by
  unfold regime1Separated; infer_instance

def regime1SignedProgression (N a h U V W M R H r t k : ℕ) : ℝ :=
  ∑ q ∈ (regime1Q N a R).filter (fun q =>
    regime1Separated U H q t ∧ regime1Line N a r q k),
    regime1Weight N h U V W M q r

def regime1Bilinear (N a h U V W M J K R G G₀ H Y : ℕ)
    (P : ℕ → ℕ → Prop) [∀ k, DecidablePred (P k)] : ℝ :=
  let X := regime1Factors N a J K
  ∑ r ∈ (Ico R (2*R)).filter (fun r => r.Coprime (h*N)),
    ∑ t ∈ regime1Q N a R, regime1Weight N h U V W M t r *
      ∑ y ∈ X.filter (fun y => regime1Line N a r t (prodNat y)),
        w_fn y * ∑ x ∈ X.filter (fun x =>
          P (prodNat x) (prodNat y) ∧ regime1Periods R G G₀ Y (prodNat x) (prodNat y)),
          w_fn x * regime1SignedProgression N a h U V W M R H r t (prodNat x)

private def mark (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

private theorem sum_mark {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P]
    (f : α → ℝ) : ∑ x ∈ S.filter P, f x = ∑ x ∈ S, mark (P x) * f x := by
  rw [sum_filter]
  exact sum_congr rfl fun x _ => by by_cases h : P x <;> simp only [mark, h, ite_true,
    ite_false, one_mul, zero_mul]

private lemma mark_and (p q : Prop) [Decidable p] [Decidable q] :
    mark (p ∧ q) = mark p * mark q := by
  by_cases hp : p <;> simp only [mark, hp, true_and, false_and, ite_true, ite_false, one_mul, zero_mul]

private theorem regime1_switch {α β γ δ : Type*} (Q T I : Finset ℕ)
    (V : ℕ → Finset α) (Z : ℕ → Finset β) (X : Finset γ) (Y : Finset δ)
    (f : ℕ → ℕ → α → β → γ → δ → ℕ → ℝ) :
    (∑ q ∈ Q, ∑ t ∈ T, ∑ v ∈ V q, ∑ z ∈ Z t, ∑ x ∈ X, ∑ y ∈ Y, ∑ r ∈ I,
      f q t v z x y r) =
    ∑ r ∈ I, ∑ t ∈ T, ∑ z ∈ Z t, ∑ y ∈ Y, ∑ x ∈ X, ∑ q ∈ Q, ∑ v ∈ V q,
      f q t v z x y r := by
  simp_rw [sum_comm (s := Y) (t := I), sum_comm (s := X) (t := I),
    sum_comm (s := Z _) (t := I), sum_comm (s := V _) (t := I),
    sum_comm (s := T) (t := I), sum_comm (s := Q) (t := I),
    sum_comm (s := Q) (t := T), sum_comm (s := V _) (t := Z _),
    sum_comm (s := Q) (t := Z _), sum_comm (s := X) (t := Y),
    sum_comm (s := V _) (t := Y), sum_comm (s := Q) (t := Y),
    sum_comm (s := V _) (t := X), sum_comm (s := Q) (t := X)]

private theorem regime1_cell {N a q t D J K M R G G₀ Y v z : ℕ} {x y : ℕ × ℕ}
    (hx : x ∈ regime1Factors N a J K) (hy : y ∈ regime1Factors N a J K) :
    let k := prodNat x
    let l := prodNat y
    let I := (Ico R (2*R)).filter (fun r : ℕ =>
      M < (q/v)*r ∧ M < (t/z)*r ∧ a*r*q < N ∧ a*r*t < N)
    mark (k.Coprime q) * mark (l.Coprime t) * mark (pairOK R G G₀ (max q t-min q t) k l) *
      F_AA_count N a q t D k l R Y I =
    ∑ r ∈ Ico R (2*R), mark (M < (q/v)*r) * mark (M < (t/z)*r) * mark (r.Coprime D) *
      mark (regime1Line N a r q k) * mark (regime1Line N a r t l) * mark (regime1Periods R G G₀ Y k l) := by
  intro k l I
  have hx' := (mem_filter.mp hx).2
  have hy' := (mem_filter.mp hy).2
  have hk : 0 < k := (Nat.zero_le K).trans_lt hx'.2.2
  have hl : 0 < l := (Nat.zero_le K).trans_lt hy'.2.2
  obtain ⟨hka,hkN⟩ := Nat.coprime_mul_iff_right.mp hx'.2.1
  obtain ⟨hla,hlN⟩ := Nat.coprime_mul_iff_right.mp hy'.2.1
  change k.Coprime a at hka
  change k.Coprime N at hkN
  change l.Coprime a at hla
  change l.Coprime N at hlN
  let valid := k.Coprime q ∧ l.Coprime t ∧ pairOK R G G₀ (max q t-min q t) k l
  have forces {r : ℕ} (u : regime1Line N a r q k) (v' : regime1Line N a r t l)
      (p : regime1Periods R G G₀ Y k l) : valid :=
    ⟨regime1_coprime_on_line hkN u, regime1_coprime_on_line hlN v',
      p.1, p.2.1, regime1_gap_of_divisors hkN u.1 v'.1 u.2 v'.2⟩
  by_cases hv : valid
  · obtain ⟨hc,hd,hok⟩ := hv
    change k.Coprime q at hc
    change l.Coprime t at hd
    rw [count_eq_simultaneous I hk hl (Nat.coprime_mul_iff_right.mpr ⟨hka,hc⟩)
      (Nat.coprime_mul_iff_right.mpr ⟨hla,hd⟩) hok.2.2]
    by_cases hp : k.lcm l ≤ R ∧ R < k.lcm l * Y
    · have hp' : regime1Periods R G G₀ Y k l := ⟨hok.1,hok.2.1,hp⟩
      rw [show mark (k.Coprime q) = 1 from ite_eq_left hc,
        show mark (l.Coprime t) = 1 from ite_eq_left hd,
        show mark (pairOK R G G₀ (max q t-min q t) k l) = 1 from ite_eq_left hok,
        ite_eq_left hp]
      simp only [show mark (regime1Periods R G G₀ Y k l) = 1 from ite_eq_left hp', one_mul,mul_one]
      rw [show ((I.filter (fun r => r.Coprime D ∧ (a*q*r) % k = N % k ∧
          (a*t*r) % l = N % l)).card : ℝ) = ∑ _r ∈ I.filter (fun r => r.Coprime D ∧
          (a*q*r) % k = N % k ∧ (a*t*r) % l = N % l), (1 : ℝ) by simp only [sum_const,nsmul_eq_mul,mul_one]]
      unfold I
      rw [filter_filter, sum_filter]
      refine sum_congr rfl fun r _ => ?_
      by_cases hq : a*r*q < N <;> by_cases ht : a*r*t < N
      · have hq' := Nat.modEq_iff_dvd' (n := k) hq.le
        have ht' := Nat.modEq_iff_dvd' (n := l) ht.le
        change (a*r*q) % k = N % k ↔ _ at hq'
        change (a*r*t) % l = N % l ↔ _ at ht'
        simp only [mul_right_comm a q r, mul_right_comm a t r, hq', ht']
        change mark _ = _
        simp only [regime1Line, hq, ht, and_self, and_true, true_and, mark_and]; ring
      all_goals simp only [mark,regime1Line,hq,ht,true_and,false_and,and_false,ite_false,mul_zero,zero_mul]
    · have hnp : ¬regime1Periods R G G₀ Y k l := fun s => hp s.2.2
      simp only [mark,hp,hnp,ite_false,mul_zero,sum_const_zero]
  · have hh : mark (k.Coprime q) * mark (l.Coprime t) *
        mark (pairOK R G G₀ (max q t-min q t) k l) = 0 := by
      rw [mul_assoc, ← mark_and, ← mark_and]; exact ite_eq_right hv
    rw [hh, zero_mul]
    symm
    apply sum_eq_zero
    intro r _
    by_cases u : regime1Line N a r q k
    · by_cases v' : regime1Line N a r t l
      · have hp : ¬regime1Periods R G G₀ Y k l := fun p => hv (forces u v' p)
        simp only [mark,hp,ite_false,mul_zero]
      · simp only [mark,v',ite_false,mul_zero,zero_mul]
    · simp only [mark,u,ite_false,mul_zero,zero_mul]

private theorem regime1_weight_mul (N h U V W M t r : ℕ) (b : ℝ) :
    regime1Weight N h U V W M t r * b =
      ∑ z ∈ regime1V N V W t, mark (M < (t/z)*r) * A_fn N h U t z * b := by
  unfold regime1Weight
  rw [sum_mark, sum_mul]

theorem regime1_total_eq_bilinear (N a h U V W M J K R G G₀ H Y : ℕ)
    (P : ℕ → ℕ → Prop) [∀ k, DecidablePred (P k)] :
    totalForm N a h U V W M J K R G G₀ H (fun q t k l I =>
      if P k l then F_AA_count N a q t (h*N) k l R Y I else 0) =
    regime1Bilinear N a h U V W M J K R G G₀ H Y P := by
  let Q := regime1Q N a R
  let VQ := regime1V N V W
  let X := regime1Factors N a J K
  let T := Ico R (2*R)
  let A := A_fn N h U
  let coeff (q t v z : ℕ) (x y : ℕ × ℕ) :=
    mark (regime1Separated U H q t) * (A q v * A t z * w_fn x * w_fn y) *
      mark (P (prodNat x) (prodNat y))
  let f (q t v z : ℕ) (x y : ℕ × ℕ) (r : ℕ) :=
    coeff q t v z x y * (mark (M < (q/v)*r) * mark (M < (t/z)*r) *
      mark (r.Coprime (h*N)) * mark (regime1Line N a r q (prodNat x)) *
      mark (regime1Line N a r t (prodNat y)) *
      mark (regime1Periods R G G₀ Y (prodNat x) (prodNat y)))
  calc
    _ = ∑ q ∈ Q, ∑ t ∈ Q, ∑ v ∈ VQ q, ∑ z ∈ VQ t, ∑ x ∈ X, ∑ y ∈ X, ∑ r ∈ T,
          f q t v z x y r := by
      let I (q t v z : ℕ) := T.filter (fun r : ℕ =>
        M < (q/v)*r ∧ M < (t/z)*r ∧ a*r*q < N ∧ a*r*t < N)
      have hY (t k q : ℕ) : (S_fn N a t J).filter (fun y =>
          K < prodNat y ∧ R ≤ G * k.lcm (prodNat y) ∧ k.gcd (prodNat y) ≤ G₀ ∧
          k.gcd (prodNat y) ∣ max q t - min q t) =
          (sourcePairs N a t J K).filter (fun y => pairOK R G G₀ (max q t-min q t) k (prodNat y)) := by
        unfold sourcePairs; rw [filter_filter]; rfl
      change (∑ q ∈ Q, ∑ t ∈ Q.filter (regime1Separated U H q), ∑ v ∈ VQ q, ∑ z ∈ VQ t,
        ∑ x ∈ sourcePairs N a q J K, ∑ y ∈ (S_fn N a t J).filter _,
          A q v * A t z * w_fn x * w_fn y * (if P (prodNat x) (prodNat y) then
            F_AA_count N a q t (h*N) (prodNat x) (prodNat y) R Y (I q t v z) else 0)) = _
      simp_rw [hY, sourcePairs_regime1]
      simp only [sum_mark, mul_sum]
      refine sum_congr rfl fun q _ => sum_congr rfl fun t _ => sum_congr rfl fun v _ =>
        sum_congr rfl fun z _ => sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
      have hp (p : Prop) [Decidable p] (c : ℝ) : (if p then c else 0) = mark p * c := by
        by_cases h : p <;> simp only [mark,h,ite_false,ite_true,one_mul,zero_mul]
      dsimp only [f]
      rw [← mul_sum, ← regime1_cell hx hy, hp]
      dsimp only [coeff]
      ring
    _ = _ := (regime1_switch Q Q T VQ VQ X X f).trans (by
      unfold regime1Bilinear
      simp only [regime1_weight_mul]
      simp only [regime1SignedProgression, regime1Weight, sum_mark, mul_sum, mark_and]
      refine sum_congr rfl fun r _ => sum_congr rfl fun t _ => sum_congr rfl fun z _ =>
        sum_congr rfl fun y _ => sum_congr rfl fun x _ => sum_congr rfl fun q _ =>
        sum_congr rfl fun v _ => ?_
      dsimp only [f, coeff, A]
      ring)

private theorem regime1_reverse {α β γ δ : Type*} (A : Finset α) (B : Finset β)
    (C : Finset γ) (D : Finset δ) (f : α → β → γ → δ → ℝ) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, f a b c d) =
      ∑ d ∈ D, ∑ c ∈ C, ∑ b ∈ B, ∑ a ∈ A, f a b c d := by
  simp_rw [sum_comm (s := C) (t := D), sum_comm (s := B) (t := D),
    sum_comm (s := A) (t := D), sum_comm (s := B) (t := C),
    sum_comm (s := A) (t := C), sum_comm (s := A) (t := B)]

theorem regime1Bilinear_swap (N a h U V W M J K R G G₀ H Y : ℕ)
    (P : ℕ → ℕ → Prop) [∀ k, DecidablePred (P k)] :
    regime1Bilinear N a h U V W M J K R G G₀ H Y P =
      regime1Bilinear N a h U V W M J K R G G₀ H Y (fun k l => P l k) := by
  unfold regime1Bilinear
  refine sum_congr rfl fun r _ => ?_
  simp only [regime1SignedProgression, sum_mark, mul_sum, mark_and]
  apply (regime1_reverse _ _ _ _ _).trans
  refine sum_congr rfl fun t _ => sum_congr rfl fun y _ => sum_congr rfl fun x _ =>
    sum_congr rfl fun q _ => ?_
  have hsep : regime1Separated U H t q ↔ regime1Separated U H q t := by
    rw [regime1Separated, regime1Separated, Nat.gcd_comm t q, or_comm]
  have hperiod : regime1Periods R G G₀ Y (prodNat y) (prodNat x) ↔
      regime1Periods R G G₀ Y (prodNat x) (prodNat y) := by
    rw [regime1Periods, regime1Periods, Nat.lcm_comm (prodNat y), Nat.gcd_comm (prodNat y)]
  simp only [mark,hsep,hperiod]
  ring

theorem regime1Bilinear_cut (N a h U V W M J K R G G₀ H Y Z : ℕ) :
    regime1Bilinear N a h U V W M J K R G G₀ H Y (fun k l => min k l ≤ Z) =
      regime1Bilinear N a h U V W M J K R G G₀ H Y (fun k _ => k ≤ Z) +
      regime1Bilinear N a h U V W M J K R G G₀ H Y (fun k l => Z < l ∧ k ≤ Z) := by
  rw [regime1Bilinear_swap _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun k l => Z < l ∧ k ≤ Z)]
  unfold regime1Bilinear
  simp only [sum_mark, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun t _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun x _ => ?_
  by_cases hk : prodNat x ≤ Z
  · have hn := not_lt.mpr hk
    have hmin := (min_le_left (prodNat x) (prodNat y)).trans hk
    simp only [mark,hk,hn,hmin,true_and,false_and,ite_false,zero_mul,mul_zero,add_zero]
  · have hlt : Z < prodNat x := Nat.lt_of_not_ge hk
    have he : min (prodNat x) (prodNat y) ≤ Z ↔ prodNat y ≤ Z := by
      rw [min_le_iff]; tauto
    simp only [mark,he,hk,hlt,false_and,true_and,ite_false,zero_mul,mul_zero,zero_add]

private theorem regime1_weight_bound {N h U V W M t r : ℕ} (ht : t ≤ N)
    {B : ℝ} (hB : 0 ≤ B) (hτ : ∀ n ≤ N, (n.divisors.card : ℝ) ≤ B) :
    |regime1Weight N h U V W M t r| ≤ B^2 := by
  let S := (regime1V N V W t).filter (fun v => M < t/v*r)
  have hcard : (S.card : ℝ) ≤ B :=
    (by exact_mod_cast card_le_card (Subset.trans (filter_subset _ _) (filter_subset _ _)) :
      (S.card : ℝ) ≤ (t.divisors.card : ℝ)).trans (hτ t ht)
  calc
    _ ≤ ∑ v ∈ S, |A_fn N h U t v| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ S, B := sum_le_sum fun v _ => (A_fn_abs_le ..).trans
      (hτ (t/v) ((Nat.div_le_self _ _).trans ht))
    _ = S.card * B := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right hcard hB

private theorem regime1_source_harmonic {N a J K : ℕ} (hN : 3 ≤ N) :
    ∑ x ∈ regime1Factors N a J K, |w_fn x| / (prodNat x : ℝ) ≤ 2*(Real.log N)^2 := by
  have hh := sum_y_dvd_w_le 1 N (by decide) hN
  simp only [one_dvd, and_true, Nat.cast_one, div_one] at hh
  apply (sum_le_sum_of_subset_of_nonneg (t := ((Icc 1 N) ×ˢ (Icc 1 N)).filter
    (fun x : ℕ × ℕ => x.1*x.2 ≤ N)) ?_ (fun _ _ _ => by positivity)).trans hh
  intro x hx
  obtain ⟨hb,hk,_⟩ := mem_filter.mp hx
  obtain ⟨hx₁,hx₂⟩ := mem_product.mp hb
  exact mem_filter.mpr ⟨mem_product.mpr ⟨Icc_subset_Icc_left (by omega : 1 ≤ J+1) hx₁,
    Icc_subset_Icc_left (by omega : 1 ≤ J+1) hx₂⟩,hk⟩

theorem regime1_divisor_mass {N a J K r t : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (hτ : ∀ n ≤ N, (n.divisors.card : ℝ) ≤ B) :
    ∑ y ∈ (regime1Factors N a J K).filter (fun y => regime1Line N a r t (prodNat y)),
      |w_fn y| ≤ B * Real.log N := by
  let s := N-a*r*t
  let S := (regime1Factors N a J K).filter (fun y => regime1Line N a r t (prodNat y))
  by_cases ht : a*r*t < N
  · have hs : 0 < s := Nat.sub_pos_of_lt ht
    have hsN : s ≤ N := Nat.sub_le _ _
    have hsub : S ⊆ s.divisors ×ˢ s.divisors := by
      intro y hy
      have h := (mem_filter.mp hy).2.2
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right y.1 y.2).trans h,hs.ne'⟩,
        Nat.mem_divisors.mpr ⟨(dvd_mul_left y.2 y.1).trans h,hs.ne'⟩⟩
    calc
      _ ≤ ∑ y ∈ S, ArithmeticFunction.vonMangoldt y.2 := by
        apply sum_le_sum
        intro y _
        rw [w_fn,abs_mul,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        apply mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := y.1)
      _ ≤ ∑ y ∈ s.divisors ×ˢ s.divisors, ArithmeticFunction.vonMangoldt y.2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ = (s.divisors.card : ℝ) * Real.log s := by
        rw [sum_product]; simp only [ArithmeticFunction.vonMangoldt_sum,sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul (hτ _ hsN) (Real.log_le_log (by exact_mod_cast hs) (by exact_mod_cast hsN))
        (Real.log_natCast_nonneg _) hB
  · have he : S = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy => ht (mem_filter.mp hy).2.1
    change (∑ y ∈ S, _) ≤ _
    rw [he,sum_empty]
    exact mul_nonneg hB (Real.log_natCast_nonneg _)

theorem regime1Bilinear_bound {N a h U V W M J K R G G₀ H Y Z : ℕ}
    (P : ℕ → ℕ → Prop) [∀ k, DecidablePred (P k)] (hP : ∀ k l, P k l → k ≤ Z)
    (hN : 3 ≤ N) (ha : 1 ≤ a) {B E : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hτ : ∀ n ≤ N, (n.divisors.card : ℝ) ≤ B)
    (hrow : ∀ r ∈ Ico R (2*R), r.Coprime (h*N) → ∀ t ∈ regime1Q N a R,
      ∀ k : ℕ, K < k → k ≤ Z → k.Coprime (a*N) →
        |regime1SignedProgression N a h U V W M R H r t k| ≤ E / (k : ℝ)) :
    |regime1Bilinear N a h U V W M J K R G G₀ H Y P| ≤ 2*N*B^3*(Real.log N)^3*E := by
  let T := (Ico R (2*R)).filter (fun r => r.Coprime (h*N))
  let Q := regime1Q N a R
  let X := regime1Factors N a J K
  let X' (l : ℕ) := X.filter (fun x =>
    P (prodNat x) l ∧ regime1Periods R G G₀ Y (prodNat x) l)
  let Z' := 2*(Real.log N)^2*E
  let tall := B^2*(B*Real.log N*Z')
  have hL := Real.log_natCast_nonneg N
  have hZ : 0 ≤ Z' := by dsimp [Z']; positivity
  have htall : 0 ≤ tall := by dsimp [tall]; positivity
  have hqcard : Q.card * R ≤ N := by
    have hQ : Q ⊆ Icc 1 ((N-1)/(a*R)) := filter_subset _ _
    have hc : Q.card ≤ (N-1)/(a*R) := by simpa [Nat.card_Icc] using card_le_card hQ
    exact (Nat.mul_le_mul hc (Nat.le_mul_of_pos_left R ha)).trans
      ((Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _))
  have htcard : T.card ≤ R := (card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)
  have weighted {ι : Type} (S : Finset ι) (w g : ι → ℝ) {c : ℝ}
      (hw : ∀ i ∈ S, |g i| ≤ c) :
      |∑ i ∈ S, w i * g i| ≤ (∑ i ∈ S, |w i|) * c := by
    rw [sum_mul]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hw i hi) (abs_nonneg _))
  unfold regime1Bilinear
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (Q.card : ℝ)*tall)
    fun r hr => ?_).trans ?_)
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => tall) fun t ht => ?_).trans_eq ?_)
    · have htn := (mem_Icc.mp (mem_filter.mp ht).1).2.trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
      rw [abs_mul]
      apply mul_le_mul (regime1_weight_bound htn hB hτ) _ (abs_nonneg _) (sq_nonneg _)
      apply (weighted _ _ _ ?_).trans (mul_le_mul_of_nonneg_right (regime1_divisor_mass hB hτ) hZ)
      intro y _
      let S := X' (prodNat y)
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ x ∈ S, (|w_fn x| / (prodNat x : ℝ)) * E := by
          apply sum_le_sum
          intro x hx
          obtain ⟨hs,hp,_⟩ := mem_filter.mp hx
          obtain ⟨_,_,hcop,hk⟩ := mem_filter.mp hs
          rw [abs_mul]
          apply (mul_le_mul_of_nonneg_left (hrow r (mem_filter.mp hr).1 (mem_filter.mp hr).2 t ht
            _ hk (hP _ _ hp) hcop) (abs_nonneg _)).trans_eq
          ring
        _ ≤ _ := by
          rw [← sum_mul]
          apply mul_le_mul_of_nonneg_right _ hE
          apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
          exact regime1_source_harmonic hN
    · rw [sum_const, nsmul_eq_mul]
  · rw [sum_const, nsmul_eq_mul, ← mul_assoc]
    have hcard : (T.card : ℝ)*Q.card ≤ N := by
      exact_mod_cast (Nat.mul_comm T.card Q.card ▸
        (Nat.mul_le_mul_left Q.card htcard).trans hqcard : T.card * Q.card ≤ N)
    apply (mul_le_mul_of_nonneg_right hcard htall).trans_eq
    dsimp only [tall, Z']; ring

theorem regime1_total_bound_of_progressions {N a h U V W M J K R G G₀ H Y Z : ℕ}
    (hN : 3 ≤ N) (ha : 1 ≤ a) {B E : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hτ : ∀ n ≤ N, (n.divisors.card : ℝ) ≤ B)
    (hrow : ∀ r ∈ Ico R (2*R), r.Coprime (h*N) → ∀ t ∈ regime1Q N a R,
      ∀ k : ℕ, K < k → k ≤ Z → k.Coprime (a*N) →
        |regime1SignedProgression N a h U V W M R H r t k| ≤ E / (k : ℝ)) :
    |totalForm N a h U V W M J K R G G₀ H (fun q t k l I =>
      if min k l ≤ Z then F_AA_count N a q t (h*N) k l R Y I else 0)| ≤
      4*N*B^3*(Real.log N)^3*E := by
  rw [regime1_total_eq_bilinear, regime1Bilinear_cut]
  apply (abs_add_le ..).trans
  apply (add_le_add (regime1Bilinear_bound _ (fun _ _ h => h) hN ha hB hE hτ hrow)
    (regime1Bilinear_bound _ (fun _ _ h => h.2) hN ha hB hE hτ hrow)).trans_eq
  ring

def regime1ProgressionBudget (δ : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    ∀ a h V W R : ℕ, rowAssumptions N a h V W R →
    ∀ r ∈ Ico R (2*R), r.Coprime (h*N) → ∀ t ∈ regime1Q N a R, ∀ k : ℕ,
      ⌊(N : ℝ)^(1/250 : ℝ)⌋₊ < k → k ≤ ⌊(N : ℝ)^(3/100 : ℝ)⌋₊ → k.Coprime (a*N) →
      |regime1SignedProgression N a h ⌊(N : ℝ)^(1/100 : ℝ)⌋₊ V W ⌊(N : ℝ)^(11/20 : ℝ)⌋₊
        R ⌊(N : ℝ)^(1/10 : ℝ)⌋₊ r t k| ≤ A * ((N : ℝ)/R) * (N : ℝ)^(-δ) / k

theorem regime1_frozen_of_progressions {δ : ℝ} (hδ : 0 < δ)
    (h : regime1ProgressionBudget δ) : frozenBound regime1CountAt := by
  obtain ⟨A,hA,N₀,h₀,hrow⟩ := h
  let θ := δ/58
  have hθ : 0 < θ := by dsimp [θ]; positivity
  obtain ⟨D,hD,hd⟩ := card_divisors_le_const_rpow θ hθ
  refine ⟨4*A*D^3*(1/θ)^55,by positivity,N₀,h₀,?_⟩
  intro N hN he a h V W R hr
  have hN4 := h₀.trans hN
  have hX : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hp : (0 : ℝ) < N := zero_lt_one.trans hX
  have hR : (0 : ℝ) < R := by exact_mod_cast hr.2.2.2.2.2.2.2.2.2.1
  let B := D*(N : ℝ)^θ
  let E := A*((N : ℝ)/R)*(N : ℝ)^(-δ)
  have htau (n : ℕ) (hn : n ≤ N) : (n.divisors.card : ℝ) ≤ B := by
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simp only [Nat.divisors_zero,card_empty,Nat.cast_zero]; dsimp [B]; positivity
    · exact (hd n hn').trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn) hθ.le) hD.le)
  unfold frozenMoment regime1CountAt countAt
  apply (regime1_total_bound_of_progressions (by omega) hr.1 (show 0 ≤ B by dsimp [B]; positivity)
    (show 0 ≤ E by dsimp [E]; positivity) htau (hrow N hN he a h V W R hr)).trans
  have hL := Real.log_pos hX
  rw [le_div_iff₀ (by positivity)]
  have hlog := pow_le_pow_left₀ hL.le (log_le_inv_mul_rpow θ hθ hX.le) 55
  have hθδ : θ*3+θ*55 = δ := by dsimp [θ]; ring
  have hcancel : ((N : ℝ)^θ)^3*((N : ℝ)^θ)^55*(N : ℝ)^(-δ) = 1 := by
    rw [← Real.rpow_natCast ((N : ℝ)^θ) 3, ← Real.rpow_mul hp.le,
      ← Real.rpow_natCast ((N : ℝ)^θ) 55, ← Real.rpow_mul hp.le, ← Real.rpow_add hp,
      ← Real.rpow_add hp]
    norm_num only [Nat.cast_ofNat]; rw [hθδ,add_neg_cancel,Real.rpow_zero]
  calc
    _ = (4*A*D^3*(N : ℝ)^2*((N : ℝ)^θ)^3*(N : ℝ)^(-δ)) * (Real.log N)^55 := by
      dsimp only [E,B]; field_simp
    _ ≤ _ * (((1/θ)*(N : ℝ)^θ)^55) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by
      rw [mul_pow]
      linear_combination (4*A*D^3*(N : ℝ)^2*(1/θ)^55)*hcancel

def regime1FullProgression (N a h U V W M R r k : ℕ) : ℝ :=
  ∑ q ∈ (regime1Q N a R).filter (fun q => regime1Line N a r q k),
    regime1Weight N h U V W M q r

private theorem regime1_residue_card (S : Finset ℕ) (X d : ℕ) (hX : ∀ q ∈ S, q ≤ X)
    (hc : ∀ q ∈ S, ∀ t ∈ S, q ≡ t [MOD d]) : S.card ≤ X/d+1 := by
  have h := card_le_card_of_injOn (s := S) (t := range (X/d+1)) (fun q => q/d) (by
    intro q hq; exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hX q hq)))) (by
    intro q hq t ht hqt
    have hm : q % d = t % d := hc q hq t ht
    calc
      q = q % d + d*(q/d) := (Nat.mod_add_div q d).symm
      _ = t % d + d*(t/d) := by rw [hm,show q/d=t/d from hqt]
      _ = t := Nat.mod_add_div t d)
  simpa only [card_range] using h

private theorem regime1_bad_card {N a r t k U H X : ℕ} (ht : 0 < t)
    (hk : k.Coprime N) (S : Finset ℕ) (hS : ∀ q ∈ S, q ≤ X ∧ regime1Line N a r q k) :
    (S.filter (fun q => ¬regime1Separated U H q t)).card ≤
      (2*H+1) + t.divisors.card*(X/(k*(U+1))+1) := by
  classical
  let gap := Icc (t-H) (t+H)
  let D := t.divisors.filter (fun d => U < d)
  let F (d : ℕ) := S.filter (fun q => d ∣ q)
  have hcov : S.filter (fun q => ¬regime1Separated U H q t) ⊆ gap ∪ D.biUnion F := by
    intro q hq
    obtain ⟨hq,hn⟩ := mem_filter.mp hq
    by_cases hg : q.gcd t ≤ U
    · apply mem_union_left
      have h : ¬ (q+H<t ∨ t+H<q) := fun hgap => hn ⟨hg,hgap⟩
      obtain ⟨h₁,h₂⟩ := not_or.mp h
      exact mem_Icc.mpr (by omega)
    · apply mem_union_right
      exact mem_biUnion.mpr ⟨q.gcd t,mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right q t,ht.ne'⟩,Nat.lt_of_not_ge hg⟩,
        mem_filter.mpr ⟨hq,Nat.gcd_dvd_left q t⟩⟩
  have hcard (d : ℕ) (hd : d ∈ D) : (F d).card ≤ X/(k*(U+1))+1 := by
    by_cases h : (F d).Nonempty
    · obtain ⟨u,hu⟩ := h
      have hkd := (regime1_coprime_on_line hk (hS u (mem_filter.mp hu).1).2).coprime_dvd_right
        (mem_filter.mp hu).2
      have hline (q : ℕ) (hq : q ∈ F d) := (hS q (mem_filter.mp hq).1).2
      have ham := Nat.coprime_mul_iff_left.mp (show (a*r*u).Coprime k from
        (show a*r*u ≡ N [MOD k] from (Nat.modEq_iff_dvd' (hline u hu).1.le).mpr
          (hline u hu).2).gcd_eq.trans hk.symm)
      have hn := regime1_residue_card (F d) X (k*d) (fun q hq => (hS q (mem_filter.mp hq).1).1)
        (by
          intro q hq p hp
          apply (Nat.modEq_and_modEq_iff_modEq_mul hkd).mp
          have eqn (m : ℕ) (hm : m ∈ F d) : a*r*m ≡ N [MOD k] :=
            (Nat.modEq_iff_dvd' (hline m hm).1.le).mpr (hline m hm).2
          exact ⟨Nat.ModEq.cancel_left_of_coprime ham.1.symm ((eqn q hq).trans (eqn p hp).symm),
            (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hq).2).trans
              (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hp).2).symm⟩)
      rcases Nat.eq_zero_or_pos k with rfl | hk'
      · simpa only [Nat.zero_mul] using hn
      · exact hn.trans (Nat.add_le_add_right (Nat.div_le_div_left
          (Nat.mul_le_mul_left k (mem_filter.mp hd).2) (Nat.mul_pos hk' (Nat.succ_pos U))) 1)
    · rw [not_nonempty_iff_eq_empty.mp h, card_empty]; exact Nat.zero_le _
  have hgap : gap.card ≤ 2*H+1 := by dsimp [gap]; rw [Nat.card_Icc]; omega
  refine (card_le_card hcov).trans ((card_union_le ..).trans (Nat.add_le_add hgap ?_))
  refine (card_biUnion_le ..).trans ((sum_le_sum hcard).trans ?_)
  rw [sum_const, nsmul_eq_mul, Nat.cast_id]
  exact Nat.mul_le_mul_right _ (card_filter_le _ _)

theorem regime1_separation_error {N a h U V W M R H r t k : ℕ} (ht : 0 < t)
    (hk : k.Coprime N) {B : ℝ} (hB : 0 ≤ B)
    (hτ : ∀ n ≤ N, (n.divisors.card : ℝ) ≤ B) :
    let X := (N-1)/(a*R)
    |regime1FullProgression N a h U V W M R r k -
      regime1SignedProgression N a h U V W M R H r t k| ≤
      (((2*H+1) + t.divisors.card*(X/(k*(U+1))+1) : ℕ) : ℝ)*B^2 := by
  intro X
  let S := (regime1Q N a R).filter (fun q => regime1Line N a r q k)
  let sep := fun q => regime1Separated U H q t
  have hh : S.filter sep = (regime1Q N a R).filter (fun q => sep q ∧ regime1Line N a r q k) := by
    unfold S; rw [filter_filter]; congr 1; funext q; rw [and_comm]
  have hsum := sum_filter_add_sum_filter_not S sep (regime1Weight N h U V W M · r)
  change |(∑ q ∈ S, _) - ∑ q ∈ (regime1Q N a R).filter _, _| ≤ _
  rw [← hh, ← hsum, add_sub_cancel_left]
  have hS (q : ℕ) (hq : q ∈ S) : q ≤ X ∧ regime1Line N a r q k :=
    ⟨(mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).2, (mem_filter.mp hq).2⟩
  have hX : X ≤ N := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (g := fun _ => B^2) (fun q hq => regime1_weight_bound
    ((hS q (mem_filter.mp hq).1).1.trans hX) hB hτ)).trans
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast regime1_bad_card ht hk S hS

theorem regime1_triangle {α : Type*} [AddCommMonoid α] (X : ℕ) (f : ℕ → ℕ → ℕ → α) :
    (∑ q ∈ Icc 1 X, ∑ v ∈ q.divisors, f q v (q/v)) =
      ∑ v ∈ Icc 1 X, ∑ m ∈ Icc 1 (X/v), f (v*m) v m := by
  rw [sum_sigma',sum_sigma']
  refine sum_nbij' (fun p => ⟨p.2,p.1/p.2⟩) (fun p => ⟨p.1*p.2,p.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hq,hv⟩ := mem_sigma.mp hp
    obtain ⟨hq,hqX⟩ := mem_Icc.mp hq
    have hv' := Nat.pos_of_mem_divisors hv
    have hvq := Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors hv)
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hv',hvq.trans hqX⟩,
      mem_Icc.mpr ⟨Nat.div_pos hvq hv',Nat.div_le_div_right hqX⟩⟩
  · intro p hp
    obtain ⟨hv,hm⟩ := mem_sigma.mp hp
    obtain ⟨hv,_⟩ := mem_Icc.mp hv
    obtain ⟨hm,hmX⟩ := mem_Icc.mp hm
    have hprod := Nat.mul_pos hv hm
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hprod,(Nat.mul_comm p.1 p.2 ▸ (Nat.le_div_iff_mul_le hv).mp hmX)⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,hprod.ne'⟩⟩
  · rintro ⟨q,v⟩ hp
    have hh := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp hp).2)
    change (⟨v*(q/v),v⟩ : (_ : ℕ) × ℕ) = ⟨q,v⟩
    rw [hh]
  · rintro ⟨v,m⟩ hp
    have hv := (mem_Icc.mp (mem_sigma.mp hp).1).1
    change (⟨v,v*m/v⟩ : (_ : ℕ) × ℕ) = ⟨v,m⟩
    rw [Nat.mul_div_cancel_left m hv]
  · intro p hp
    dsimp only
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp hp).2)]

def regime1Triple (N a h U V W M r k v d e : ℕ) : ℝ :=
  let q := v*(d*e)
  if (q.Coprime N ∧ (N : ℝ)^(49/100 : ℝ) < (q : ℝ)) ∧ regime1Line N a r q k ∧
      (V ≤ v ∧ v ≤ W ∧ v.Coprime N) ∧ M < (d*e)*r ∧
      (U < d ∧ U < e ∧ d.Coprime h ∧ e.Coprime h ∧ (N : ℝ)^(47/100 : ℝ) < ((v*d : ℕ) : ℝ))
    then (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ) else 0

theorem regime1FullProgression_eq_triples (N a h U V W M R r k : ℕ) :
    let X := (N-1)/(a*R)
    regime1FullProgression N a h U V W M R r k =
      ∑ v ∈ Icc 1 X, ∑ d ∈ Icc 1 (X/v), ∑ e ∈ Icc 1 ((X/v)/d),
        regime1Triple N a h U V W M r k v d e := by
  intro X
  let f := regime1Triple N a h U V W M r k
  calc
    _ = ∑ q ∈ Icc 1 X, ∑ v ∈ q.divisors, ∑ d ∈ (q/v).divisors, f v d ((q/v)/d) := by
      unfold regime1FullProgression regime1Weight regime1Q regime1V A_fn
      simp only [sum_mark, mul_sum]
      refine sum_congr rfl fun q _ => sum_congr rfl fun v hv => sum_congr rfl fun d hd => ?_
      have hvq := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hv)
      have hdm := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      have hmark (p : Prop) [Decidable p] (c : ℝ) : (if p then c else 0) = mark p * c := by
        by_cases hp : p <;> simp only [mark,hp,ite_false,ite_true,zero_mul,one_mul]
      dsimp only [f,regime1Triple]
      rw [hdm,hvq,hmark]
      simp only [mark_and]; ring
    _ = ∑ v ∈ Icc 1 X, ∑ m ∈ Icc 1 (X/v), ∑ d ∈ m.divisors, f v d (m/d) :=
      regime1_triangle X (fun _ v m => ∑ d ∈ m.divisors, f v d (m/d))
    _ = _ := sum_congr rfl fun v _ => regime1_triangle (X/v) (fun _ d e => f v d e)

theorem regime1_separation_power :
    ∃ C : ℝ, 0 < C ∧ ∀ N a h V W R r t k : ℕ, 4 ≤ N → 1 ≤ a → 1 ≤ R →
      t ∈ regime1Q N a R → 0 < k → k ≤ ⌊(N : ℝ)^(3/100 : ℝ)⌋₊ → k.Coprime N →
      let U := ⌊(N : ℝ)^(1/100 : ℝ)⌋₊
      let M := ⌊(N : ℝ)^(11/20 : ℝ)⌋₊
      let H := ⌊(N : ℝ)^(1/10 : ℝ)⌋₊
      |regime1FullProgression N a h U V W M R r k -
        regime1SignedProgression N a h U V W M R H r t k| ≤
        C * ((N : ℝ)/R) * (N : ℝ)^(-(7/1000 : ℝ)) / k := by
  obtain ⟨D,hD,hd⟩ := card_divisors_le_const_rpow (1/1000) (by norm_num)
  let A := max D 1
  have hA : 1 ≤ A := le_max_right ..
  refine ⟨5*A^3,by positivity,?_⟩
  intro N a h V W R r t k hN ha hR ht hk hks hcop U M H
  let x : ℝ := N
  let X := (N-1)/(a*R)
  let B := A*x^(1/1000 : ℝ)
  let E := x/(R : ℝ)*x^(-(1/100 : ℝ))
  have hx : (1 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hx
  have hr : (0 : ℝ) < R := by exact_mod_cast hR
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have he : 0 ≤ E := by dsimp [E]; positivity
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow hx (by norm_num))
  obtain ⟨htI,_,htq⟩ := mem_filter.mp ht
  obtain ⟨htpos,htX⟩ := mem_Icc.mp htI
  have hXN : X ≤ N := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have hτ (n : ℕ) (hn : n ≤ N) : (n.divisors.card : ℝ) ≤ B := by
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simpa only [Nat.divisors_zero,card_empty,Nat.cast_zero] using zero_le_one.trans hB
    · exact (hd n hn').trans (mul_le_mul (le_max_left ..)
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by dsimp [x]; exact_mod_cast hn) (by norm_num))
        (by positivity) (zero_le_one.trans hA))
  have hc : (X : ℝ) ≤ x/R := by
    apply (le_div_iff₀ hr).mpr
    dsimp only [x]
    exact_mod_cast ((Nat.mul_le_mul_left X (Nat.le_mul_of_pos_left R ha)).trans
      ((Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)) : X*R ≤ N)
  have hscale : x^(49/100 : ℝ) ≤ x/R :=
    htq.le.trans ((by exact_mod_cast htX : (t : ℝ) ≤ X).trans hc)
  have hE : x^(48/100 : ℝ) ≤ E := by
    calc
      _ = x^(49/100 : ℝ)*x^(-(1/100 : ℝ)) := by rw [← Real.rpow_add hp]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right hscale (by positivity)
  have hkZ : (k : ℝ) ≤ x^(3/100 : ℝ) :=
    (by exact_mod_cast hks : (k : ℝ) ≤ (⌊x^(3/100 : ℝ)⌋₊ : ℕ)).trans (Nat.floor_le (by positivity))
  have hkE : (k : ℝ) ≤ E := hkZ.trans ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num)).trans hE)
  have hH : (H : ℝ) ≤ x^(1/10 : ℝ) := Nat.floor_le (by positivity)
  have hH1 := Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1/10)
  have hgap : (((2*H+1 : ℕ) : ℝ)) * k ≤ 3*E := by
    push_cast
    calc
      _ ≤ (3*x^(1/10 : ℝ))*x^(3/100 : ℝ) := mul_le_mul (by linarith) hkZ (Nat.cast_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [mul_assoc, ← Real.rpow_add hp]
        exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num)).trans hE) (by norm_num)
  let m := X/(k*(U+1))
  have hum : x^(1/100 : ℝ) ≤ ((U+1 : ℕ) : ℝ) := by
    push_cast; exact (Nat.lt_floor_add_one _).le
  have hm : (m : ℝ)*k ≤ E := by
    dsimp only [E]
    rw [Real.rpow_neg hp.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hp _)]
    apply (mul_le_mul_of_nonneg_left hum (by positivity)).trans (le_trans ?_ hc)
    rw [mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul]
    exact_mod_cast Nat.div_mul_le_self X (k*(U+1))
  have hv := regime1_separation_error (h := h) (V := V) (W := W) (M := M) (r := r)
    (H := H) (U := U) htpos hcop (zero_le_one.trans hB) hτ (a := a) (R := R)
  apply (le_div_iff₀ hkr).mpr
  apply (mul_le_mul_of_nonneg_right hv hkr.le).trans
  change (((2*H+1 + t.divisors.card*(m+1) : ℕ) : ℝ)*B^2)*(k : ℝ) ≤ _
  have hc' : (((2*H+1 + t.divisors.card*(m+1) : ℕ) : ℝ)) * k ≤ 5*B*E := by
    have hτt := hτ t (htX.trans hXN)
    calc
      _ = ((2*H+1 : ℕ) : ℝ)*k + (t.divisors.card : ℝ)*((m : ℝ)*k+k) := by push_cast; ring
      _ ≤ 3*E + B*(E+E) := add_le_add hgap (mul_le_mul hτt (add_le_add hm hkE) (by positivity) (by linarith))
      _ ≤ 5*B*E := by nlinarith [mul_nonneg (sub_nonneg.mpr hB) he]
  calc
    _ = ((((2*H+1 + t.divisors.card*(m+1) : ℕ) : ℝ)) * k)*B^2 := by ring
    _ ≤ (5*B*E)*B^2 := mul_le_mul_of_nonneg_right hc' (sq_nonneg _)
    _ = 5*A^3*(x/R)*(x^(1/1000 : ℝ))^3*x^(-(1/100 : ℝ)) := by dsimp only [B,E]; ring
    _ = _ := by
      rw [mul_assoc (5*A^3*(x/R)), ← Real.rpow_natCast (x^(1/1000 : ℝ)) 3,
        ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
      norm_num [x]

def regime1FullBudget (δ : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    ∀ a h V W R : ℕ, rowAssumptions N a h V W R →
    ∀ r ∈ Ico R (2*R), r.Coprime (h*N) → ∀ k : ℕ,
      ⌊(N : ℝ)^(1/250 : ℝ)⌋₊ < k → k ≤ ⌊(N : ℝ)^(3/100 : ℝ)⌋₊ → k.Coprime (a*N) →
      |regime1FullProgression N a h ⌊(N : ℝ)^(1/100 : ℝ)⌋₊ V W ⌊(N : ℝ)^(11/20 : ℝ)⌋₊
        R r k| ≤ A * ((N : ℝ)/R) * (N : ℝ)^(-δ) / k

theorem regime1_frozen_of_full {δ : ℝ} (hδ : 0 < δ) (hf : regime1FullBudget δ) :
    frozenBound regime1CountAt := by
  obtain ⟨A,hA,N₀,h₀,hf⟩ := hf
  obtain ⟨C,hC,hc⟩ := regime1_separation_power
  apply regime1_frozen_of_progressions (lt_min hδ (by norm_num : (0 : ℝ) < 7/1000))
  refine ⟨A+C,add_pos hA hC,N₀,h₀,?_⟩
  intro N hN he a h V W R hr r hrI hrc t ht k hk hkZ hkcop
  have hN4 := h₀.trans hN
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have h₁ := hf N hN he a h V W R hr r hrI hrc k hk hkZ hkcop
  have h₂ := hc N a h V W R r t k hN4 hr.1 hr.2.2.2.2.2.2.2.2.2.1 ht (by omega) hkZ
    (Nat.coprime_mul_iff_right.mp hkcop).2
  have htri (u v : ℝ) : |v| ≤ |u|+|u-v| := by
    calc
      |v| = |(v-u)+u| := by rw [sub_add_cancel]
      _ ≤ |v-u|+|u| := abs_add_le ..
      _ = _ := by rw [abs_sub_comm v u, add_comm]
  refine ((htri _ _).trans (add_le_add h₁ h₂)).trans ?_
  let d := min δ (7/1000 : ℝ)
  have hpow (z : ℝ) (hz : d ≤ z) (B : ℝ) (hB : 0 < B) :
      B*((N : ℝ)/R)*(N : ℝ)^(-z)/k ≤ B*((N : ℝ)/R)*(N : ℝ)^(-d)/k := by
    gcongr
  exact (add_le_add (hpow _ (min_le_left ..) _ hA) (hpow _ (min_le_right ..) _ hC)).trans_eq (by ring)

theorem regime1_log_divisor_envelope :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ N : ℕ, 1 ≤ N →
      let B := A*(N : ℝ)^(1/100000 : ℝ)
      1 ≤ B ∧ 1+Real.log N ≤ B ∧ ∀ n ≤ N^20, (n.divisors.card : ℝ) ≤ B := by
  obtain ⟨D,hD,hd⟩ := card_divisors_le_const_rpow (1/2000000) (by norm_num)
  let A := max D 100001
  have hA : 1 ≤ A := (by norm_num : (1 : ℝ) ≤ 100001).trans (le_max_right ..)
  refine ⟨A,hA,?_⟩
  intro N hN B
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp := Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1/100000)
  have hb : 1 ≤ B := one_le_mul_of_one_le_of_one_le hA hp
  refine ⟨hb,?_,?_⟩
  · have hh := log_le_inv_mul_rpow (1/100000) (by norm_num) hx
    norm_num only [one_div_div,div_one] at hh
    exact (by linarith : 1+Real.log N ≤ 100001*(N : ℝ)^(1/100000 : ℝ)).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  · intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simpa only [Nat.divisors_zero,card_empty,Nat.cast_zero] using zero_le_one.trans hb
    · apply (hd n hn').trans
      calc
        _ ≤ A*((N : ℝ)^20)^(1/2000000 : ℝ) := mul_le_mul (le_max_left ..)
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn) (by norm_num)) (by positivity) (by linarith)
        _ = B := by rw [← Real.rpow_natCast (N : ℝ) 20,← Real.rpow_mul (by positivity)]; norm_num [B]

theorem regime1_exchange (X : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ d ∈ Icc 1 X, ∑ e ∈ Icc 1 (X/d), f d e) =
      ∑ e ∈ Icc 1 X, ∑ d ∈ Icc 1 (X/e), f d e := by
  rw [← regime1_triangle X (fun _ d e => f d e),← regime1_triangle X (fun _ e d => f d e)]
  exact sum_congr rfl fun _ _ => (Nat.sum_divisorsAntidiagonal f).symm.trans (Nat.sum_divisorsAntidiagonal' f)

theorem regime1_convex_interval (s : Finset ℕ) (E : ℕ) (h : s.Nonempty)
    (hS : ∀ i ∈ s, 0 < i ∧ i ≤ E)
    (hc : ∀ i ∈ s, ∀ j ∈ s, ∀ n : ℕ, i ≤ n → n ≤ j → n ∈ s) :
    ∃ L T : ℕ, T ≤ E ∧ s = Ioc L T := by
  let i := s.min' h
  let j := s.max' h
  have hi := min'_mem s h
  have hj := max'_mem s h
  have hpos := (hS i hi).1
  refine ⟨i-1,j,(hS j hj).2,Finset.ext fun n => ?_⟩
  rw [mem_Ioc]
  constructor
  · intro hn
    have hmin : i ≤ n := min'_le s n hn
    exact ⟨by omega,le_max' s n hn⟩
  · rintro ⟨hl,hu⟩
    exact hc i hi j hj n (by omega) hu

def regime1MaskedMuBudget : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N E L T D k m b : ℕ, 4 ≤ N → 1 ≤ E → E ≤ N → T ≤ E →
    0 < D → 0 < k →
    |∑ n ∈ (Ioc L T).filter (fun n => n.Coprime D ∧ (m*n) % k = b % k),
        (ArithmeticFunction.moebius n : ℝ)| ≤
      C*(D.divisors.card : ℝ)*(E : ℝ)^(3/4 : ℝ)*(1+Real.log N)

def regime1ExpsumEnvelope : Prop :=
  ∃ C x₀ : ℝ, 0 < C ∧ Real.exp 2 ≤ x₀ ∧ ∀ x α : ℝ, x₀ ≤ x →
    ‖∑ n ∈ Icc 1 ⌊x⌋₊, DotAquilaEnvelope.coeff n α‖ ≤ C*x^(3/4 : ℝ)*(Real.log x)^(3/4 : ℝ)

theorem regime1_mask_of_expsum (H : regime1ExpsumEnvelope) : regime1MaskedMuBudget := by
  obtain ⟨C,hC,hh⟩ := DotAquilaEnvelope.uniformMuEnvelope H
  refine ⟨2*C,by positivity,?_⟩
  intro N E L T D k m b hN hE hEN hT hD hk
  let B := 2*C*(E : ℝ)^(3/4 : ℝ)*(1+Real.log N)^(3/4 : ℝ)
  let S := Icc (L+1) T
  have ho := AquilaInner.coprime_mask_bound (s := S) (k := k) (m := m) (N := b) hD.ne'
    AquilaInner.muC B (fun l hl => AquilaMask.pairMaskBound S AquilaInner.muC k l hk
      (Nat.pos_of_mem_divisors hl) b m B (fun α => by
        simpa only [AquilaInner.muC,DotAquilaEnvelope.coeff,Complex.ofReal_intCast] using hh N E (L+1) T hN hE hEN hT α))
  simp only [AquilaInner.muC,← Complex.ofReal_intCast,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] at ho
  rw [show Ioc L T = S by ext i; simp only [S,mem_Ioc,mem_Icc]; omega]
  apply (le_of_eq ?_).trans (ho.trans ?_)
  · congr 2; ext i; simp only [mem_filter]; tauto
  · have hL : 1 ≤ 1+Real.log N := by linarith [Real.log_natCast_nonneg N]
    dsimp only [B]
    calc
      _ ≤ (D.divisors.card : ℝ)*(2*C*(E : ℝ)^(3/4 : ℝ)*(1+Real.log N)) := by
        gcongr; exact Real.rpow_le_self_of_one_le hL (by norm_num)
      _ = _ := by ring

theorem regime1_short_v_forces_long_d {N v d : ℕ} (hN : 1 ≤ N)
    (hv : (v : ℝ) ≤ (N : ℝ)^(1/5 : ℝ))
    (hvd : (N : ℝ)^(47/100 : ℝ) < ((v*d : ℕ) : ℝ)) :
    (N : ℝ)^(27/100 : ℝ) < (d : ℝ) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  by_contra! h
  rw [Nat.cast_mul] at hvd
  have hh := mul_le_mul hv h (Nat.cast_nonneg _) (Real.rpow_nonneg hp.le _)
  rw [← Real.rpow_add hp,show (1/5 : ℝ)+27/100=47/100 by norm_num] at hh
  exact hvd.not_ge hh

end

end GoldbachDenseDivisors
