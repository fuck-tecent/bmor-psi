import Conjectures.TwinPrimes.ChenMidRangeGrh.Core2A

namespace SwitchedFold19Proto
open Real Complex Finset
open ChenSections.UpperSupportProof ChenSections.UpperMassProof ChenSections.UpperMass
open ChenMidRange ChenMidRange.OrdinaryRows
open scoped BigOperators Classical
theorem sievePrimes_split_19 {z : ℕ} (hz : 19 ≤ z) :
    sievePrimes z = (sievePrimes z).filter (fun p => decide (19 < p)) ++ smallPs19 := by
  have hsp := list_eq_filter_gt_append_le 19 (sievePrimes z) (sievePrimes_sorted z)
  conv_lhs => rw [hsp]
  congr 1
  have hgt_all : (sievePrimes z).Pairwise (· > ·) := by
    have hs := sievePrimes_sorted z
    have hnd := sievePrimes_nodup z
    clear hsp hz
    generalize sievePrimes z = L at hs hnd
    induction L with
    | nil => exact List.Pairwise.nil
    | cons a t ih =>
      obtain ⟨hat, ht⟩ := List.pairwise_cons.mp hs
      obtain ⟨hnt, hnd_t⟩ := List.nodup_cons.mp hnd
      refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih ht hnd_t⟩
      have hle := hat x hx
      have hne : x ≠ a := fun he => hnt (he ▸ hx)
      omega
  have hfilt_gt : ((sievePrimes z).filter (fun p => decide (p ≤ 19))).Pairwise (· > ·) :=
    hgt_all.filter _
  refine list_eq_of_pairwise_gt_mem_iff _ smallPs19 hfilt_gt smallPs19_sorted fun p => ?_
  simp only [List.mem_filter, mem_sievePrimes, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨h2, _⟩, hp⟩, h19⟩
    have : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
      interval_cases p <;> first | exact absurd hp (by decide) | tauto
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro hp
    have hmem : p = 19 ∨ p = 17 ∨ p = 13 ∨ p = 11 ∨ p = 7 ∨ p = 5 ∨ p = 3 := by
      simpa [smallPs19] using hp
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨⟨⟨by omega, by omega⟩, by decide⟩, by omega⟩
def binGateRem (deg : ℕ → ℕ) (rem : ℕ) (sel : List ℕ) (p : ℕ) : Bool :=
  decide ((sel.map deg).sum + 3 * deg p < rem)
theorem retainedWords_binGate_eq_rem (deg : ℕ → ℕ) (K : ℕ) (ps : List ℕ) :
    ∀ (u : Bool) (s sel : List ℕ),
      retainedWords (binGate deg K) u ps (sel ++ s) =
        retainedWords (binGateRem deg (K - (s.map deg).sum)) u ps sel := by
  induction ps with
  | nil => intro _ _ _; rfl
  | cons p t ih =>
    intro u s sel
    have hgate : binGate deg K (sel ++ s) p = binGateRem deg (K - (s.map deg).sum) sel p := by
      unfold binGate binGateRem
      simp only [List.map_append, List.sum_append]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega
    simp only [retainedWords, hgate]
    congr 1
    · exact ih u s sel
    · split_ifs
      · congr 1
        have := ih (!u) s (p :: sel)
        simpa only [List.cons_append] using this
      · rfl
def parityNext (u : Bool) (n : ℕ) : Bool :=
  if Nat.mod n 2 = 0 then u else !u
private theorem nat_mod_two_succ (n : ℕ) :
    (Nat.mod n 2 = 0 → Nat.mod (n + 1) 2 = 1) ∧
    (Nat.mod n 2 = 1 → Nat.mod (n + 1) 2 = 0) := by
  have hadd : Nat.mod (n + 1) 2 = Nat.mod (Nat.mod n 2 + Nat.mod 1 2) 2 := Nat.add_mod n 1 2
  have h1 : Nat.mod 1 2 = 1 := by decide
  rw [h1] at hadd
  constructor <;> intro h <;> rw [h] at hadd <;> exact hadd
private theorem nat_mod_two_lt (n : ℕ) : Nat.mod n 2 = 0 ∨ Nat.mod n 2 = 1 := by
  induction n with
  | zero => left; decide
  | succ k ih =>
    rcases ih with h0 | h1
    · right; exact (nat_mod_two_succ k).1 h0
    · left; exact (nat_mod_two_succ k).2 h1
private theorem parityNext_succ (u : Bool) (n : ℕ) :
    parityNext (!u) n = parityNext u (n + 1) := by
  unfold parityNext
  rcases nat_mod_two_lt n with h0 | h1
  · have hs := (nat_mod_two_succ n).1 h0
    simp [h0, hs]
  · have hs := (nat_mod_two_succ n).2 h1
    cases u <;> simp [h1, hs]
theorem retainedWords_append_sum {α : Type*} [AddCommMonoid α]
    (deg : ℕ → ℕ) (K : ℕ) (ps1 ps2 : List ℕ) :
    ∀ (f : List ℕ → α) (u : Bool) (s : List ℕ),
      ((retainedWords (binGate deg K) u (ps1 ++ ps2) s).map f).sum =
        ((retainedWords (binGate deg K) u ps1 s).map fun w1 =>
          ((retainedWords (binGateRem deg (K - ((w1 ++ s).map deg).sum))
              (parityNext u w1.length) ps2 []).map fun w2 => f (w1 ++ w2)).sum).sum := by
  induction ps1 with
  | nil =>
    intro f u s
    simp only [List.nil_append, retainedWords, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.length_nil, parityNext, ite_true]
    have hrem := retainedWords_binGate_eq_rem deg K ps2 u s []
    simpa only [List.nil_append] using congrArg (fun L => (L.map f).sum) hrem
  | cons p t ih =>
    intro f u s
    simp only [List.cons_append, retainedWords]
    rw [List.map_append, List.sum_append, List.map_append, List.sum_append]
    congr 1
    · exact ih f u s
    · split_ifs with htake
      · simp only [List.map_map, Function.comp_def]
        rw [ih (fun w => f (p :: w)) (!u) (p :: s)]
        congr 1
        refine List.map_congr_left fun w1 _ => ?_
        have hsum : ((w1 ++ p :: s).map deg).sum = (((p :: w1) ++ s).map deg).sum := by
          simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
        rw [hsum, List.length_cons, parityNext_succ]
        rfl
      · simp
def wordWeight (g : ℕ → ℝ) (w : List ℕ) : ℝ := (w.map g).prod
def tailMassSum (deg : ℕ → ℕ) (K : ℕ) (g : ℕ → ℝ) (Φ : Bool → ℕ → ℝ)
    (u : Bool) (s : List ℕ) (ws : List (List ℕ)) : ℝ :=
  (ws.map fun w => wordWeight g w * Φ (parityNext u w.length) (K - ((w ++ s).map deg).sum)).sum
def tailLogSum (deg : ℕ → ℕ) (K : ℕ) (g : ℕ → ℝ) (Φ Ψ : Bool → ℕ → ℝ)
    (u : Bool) (s : List ℕ) (ws : List (List ℕ)) : ℝ :=
  (ws.map fun w =>
    wordWeight g w *
      (Ψ (parityNext u w.length) (K - ((w ++ s).map deg).sum) +
       ((w.map deg).sum : ℝ) * Φ (parityNext u w.length) (K - ((w ++ s).map deg).sum))).sum
def binNextU (upper : Bool) (r : ℕ) : Bool :=
  if Nat.mod r 2 = 0 then upper else !upper
def sublistWeightSum (g : ℕ → ℝ) : List ℕ → ℕ → ℝ
  | [], 0 => 1
  | [], _ + 1 => 0
  | _, 0 => 1
  | p :: ps, r + 1 => sublistWeightSum g ps (r + 1) + g p * sublistWeightSum g ps r
theorem sublistWeightSum_zero (g : ℕ → ℝ) (B : List ℕ) : sublistWeightSum g B 0 = 1 := by
  cases B <;> rfl
theorem sublistWeightSum_nonneg {g : ℕ → ℝ} (hg : ∀ p, 0 ≤ g p) (B : List ℕ) (r : ℕ) :
    0 ≤ sublistWeightSum g B r := by
  induction B generalizing r with
  | nil => cases r <;> simp [sublistWeightSum]
  | cons p ps ih =>
    cases r with
    | zero => simp [sublistWeightSum]
    | succ r => exact add_nonneg (ih (r + 1)) (mul_nonneg (hg p) (ih r))
theorem binReqU_step_iff (upper : Bool) {j r k : ℕ} (hj : 0 < j)
    (hopen : if upper then 3 * j < k else j ≤ k) :
    binReqU (!upper) j r ≤ k - j ↔ binReqU upper j (r + 1) ≤ k := by
  cases upper
  · simp only [Bool.not_false, Bool.false_eq_true, ite_false] at hopen ⊢
    unfold binReqU
    rcases r with _ | r
    · simp only [Nat.zero_add, ite_true, zero_le, true_iff]; exact hopen
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        show r + 1 + 1 ≠ 1 by omega]
      rcases nat_mod_two_lt (r + 1) with hp0 | hp1
      · have hp2 : Nat.mod (r + 1 + 1) 2 = 1 := (nat_mod_two_succ (r + 1)).1 hp0
        simp only [hp0, hp2, zero_ne_one, one_ne_zero, ite_false]
        have heq : (r + 1 + 1) * j + 1 + j = (r + 1 + 1 + 1) * j + 1 := by ring
        omega
      · have hp2 : Nat.mod (r + 1 + 1) 2 = 0 := (nat_mod_two_succ (r + 1)).2 hp1
        simp only [hp1, hp2, ite_true]
        have heq : (r + 1 + 2) * j + 1 + j = (r + 1 + 1 + 2) * j + 1 := by ring
        omega
  · simp only [Bool.not_true, ite_true] at hopen ⊢
    unfold binReqU
    rcases r with _ | r
    · simp only [Nat.zero_add, show (1 : ℕ) ≠ 0 by decide, ite_false, show Nat.mod 1 2 = 1 by decide,
        ite_true, zero_le, true_iff]
      have : (1 + 2) * j + 1 = 3 * j + 1 := by ring
      omega
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
      rcases r with _ | r
      · simp only [Nat.zero_add, ite_true, show Nat.mod 2 2 ≠ 1 by decide, ite_false]
        have : (2 + 1) * j + 1 = 3 * j + 1 := by ring
        omega
      · simp only [show r + 1 + 1 ≠ 1 by omega, ite_false]
        rcases nat_mod_two_lt (r + 1 + 1) with hp0 | hp1
        · have hp2 : Nat.mod (r + 1 + 1 + 1) 2 = 1 := (nat_mod_two_succ (r + 1 + 1)).1 hp0
          simp only [hp0, hp2, ite_true]
          have heq : (r + 1 + 1 + 2) * j + 1 + j = (r + 1 + 1 + 1 + 2) * j + 1 := by ring
          omega
        · have hp2 : Nat.mod (r + 1 + 1 + 1) 2 = 0 := (nat_mod_two_succ (r + 1 + 1)).2 hp1
          simp only [hp1, hp2, one_ne_zero, zero_ne_one, ite_false]
          have heq : (r + 1 + 1 + 1) * j + 1 + j = (r + 1 + 1 + 1 + 1) * j + 1 := by ring
          omega
theorem binNextU_step (upper : Bool) (r : ℕ) :
    binNextU (!upper) r = binNextU upper (r + 1) := by
  unfold binNextU
  rcases nat_mod_two_lt r with h0 | h1
  · have hs := (nat_mod_two_succ r).1 h0
    simp [h0, hs]
  · have hs := (nat_mod_two_succ r).2 h1
    cases upper <;> simp [h1, hs]
private theorem tailMassSum_append (deg : ℕ → ℕ) (K : ℕ) (g : ℕ → ℝ) (Φ : Bool → ℕ → ℝ)
    (u : Bool) (s : List ℕ) (ws1 ws2 : List (List ℕ)) :
    tailMassSum deg K g Φ u s (ws1 ++ ws2) =
      tailMassSum deg K g Φ u s ws1 + tailMassSum deg K g Φ u s ws2 := by
  simp [tailMassSum]
private theorem tailMassSum_map_cons (deg : ℕ → ℕ) (K : ℕ) (g : ℕ → ℝ) (Φ : Bool → ℕ → ℝ)
    (u : Bool) (s : List ℕ) (p : ℕ) (ws : List (List ℕ)) :
    tailMassSum deg K g Φ u s (ws.map (List.cons p)) =
      g p * tailMassSum deg K g Φ (!u) (p :: s) ws := by
  induction ws with
  | nil => simp [tailMassSum]
  | cons w t ih =>
    simp only [tailMassSum, List.map_cons, List.sum_cons, wordWeight, List.prod_cons,
      List.length_cons, ← parityNext_succ] at ih ⊢
    have hsum : (((p :: w) ++ s).map deg).sum = ((w ++ p :: s).map deg).sum := by
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
    rw [hsum, ih]; ring
private theorem tailLogSum_append (deg : ℕ → ℕ) (K : ℕ) (g : ℕ → ℝ) (Φ Ψ : Bool → ℕ → ℝ)
    (u : Bool) (s : List ℕ) (ws1 ws2 : List (List ℕ)) :
    tailLogSum deg K g Φ Ψ u s (ws1 ++ ws2) =
      tailLogSum deg K g Φ Ψ u s ws1 + tailLogSum deg K g Φ Ψ u s ws2 := by
  simp [tailLogSum]
private theorem tailLogSum_map_cons (deg : ℕ → ℕ) (K : ℕ) (g : ℕ → ℝ) (Φ Ψ : Bool → ℕ → ℝ)
    (u : Bool) (s : List ℕ) (p : ℕ) (ws : List (List ℕ)) :
    tailLogSum deg K g Φ Ψ u s (ws.map (List.cons p)) =
      g p * (tailLogSum deg K g Φ Ψ (!u) (p :: s) ws +
        (deg p : ℝ) * tailMassSum deg K g Φ (!u) (p :: s) ws) := by
  induction ws with
  | nil => simp [tailLogSum, tailMassSum]
  | cons w t ih =>
    simp only [tailLogSum, tailMassSum, List.map_cons, List.sum_cons, wordWeight, List.prod_cons,
      List.length_cons, ← parityNext_succ, Nat.cast_add] at ih ⊢
    have hsum : (((p :: w) ++ s).map deg).sum = ((w ++ p :: s).map deg).sum := by
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
    rw [hsum, ih]; ring
theorem single_bin_collapse_mass_log {K j : ℕ} (hj : 0 < j) {deg : ℕ → ℕ} {g : ℕ → ℝ} (hg : ∀ p, 0 ≤ g p)
    (rest : List ℕ) (Φ0 Ψ0 Φ Ψ : Bool → ℕ → ℝ)
    (hrest : ∀ u s', (u = false → j ≤ K - (s'.map deg).sum) →
      tailMassSum deg K g Φ0 u s' (retainedWords (binGate deg K) u rest s') ≤ Φ u (K - (s'.map deg).sum) ∧
      tailLogSum deg K g Φ0 Ψ0 u s' (retainedWords (binGate deg K) u rest s') ≤ Ψ u (K - (s'.map deg).sum)) :
    ∀ (B : List ℕ), (∀ p ∈ B, deg p = j) → ∀ (u : Bool) (s : List ℕ),
      (u = false → j ≤ K - (s.map deg).sum) →
      (tailMassSum deg K g Φ0 u s (retainedWords (binGate deg K) u (B ++ rest) s) ≤
        ∑ r ∈ Finset.range ((K - (s.map deg).sum) / j + 1),
          if binReqU u j r ≤ K - (s.map deg).sum then
            sublistWeightSum g B r * Φ (binNextU u r) (K - (s.map deg).sum - r * j)
          else 0) ∧
      (tailLogSum deg K g Φ0 Ψ0 u s (retainedWords (binGate deg K) u (B ++ rest) s) ≤
        ∑ r ∈ Finset.range ((K - (s.map deg).sum) / j + 1),
          if binReqU u j r ≤ K - (s.map deg).sum then
            sublistWeightSum g B r *
              (Ψ (binNextU u r) (K - (s.map deg).sum - r * j) +
               ((r * j : ℕ) : ℝ) * Φ (binNextU u r) (K - (s.map deg).sum - r * j))
          else 0) := by
  intro B
  induction B with
  | nil =>
    intro _ u s hinv
    simp only [List.nil_append]
    obtain ⟨hm, hl⟩ := hrest u s hinv
    constructor
    · rw [Finset.sum_range_succ']
      have hz : ∑ r ∈ Finset.range ((K - (s.map deg).sum) / j),
          (if binReqU u j (r + 1) ≤ K - (s.map deg).sum then
            sublistWeightSum g [] (r + 1) * Φ (binNextU u (r + 1)) (K - (s.map deg).sum - (r + 1) * j)
          else 0) = 0 := Finset.sum_eq_zero fun r _ => by simp [sublistWeightSum]
      rw [hz, zero_add]; simpa [binReqU, sublistWeightSum, binNextU] using hm
    · rw [Finset.sum_range_succ']
      have hz : ∑ r ∈ Finset.range ((K - (s.map deg).sum) / j),
          (if binReqU u j (r + 1) ≤ K - (s.map deg).sum then
            sublistWeightSum g [] (r + 1) *
              (Ψ (binNextU u (r + 1)) (K - (s.map deg).sum - (r + 1) * j) +
               (((r + 1) * j : ℕ) : ℝ) * Φ (binNextU u (r + 1)) (K - (s.map deg).sum - (r + 1) * j))
          else 0) = 0 := Finset.sum_eq_zero fun r _ => by simp [sublistWeightSum]
      rw [hz, zero_add]; simpa [binReqU, sublistWeightSum, binNextU] using hl
  | cons p ps ih =>
    intro hB u s hinv
    have hpj : deg p = j := hB p List.mem_cons_self
    have hps : ∀ q ∈ ps, deg q = j := fun q hq => hB q (List.mem_cons_of_mem _ hq)
    set k := K - (s.map deg).sum
    obtain ⟨hskip_m, hskip_l⟩ := ih hps u s hinv
    simp only [List.cons_append, retainedWords, tailMassSum_append, tailLogSum_append]
    by_cases htake : (!u || binGate deg K s p) = true
    · rw [ite_eq_left htake, tailMassSum_map_cons, tailLogSum_map_cons, hpj]
      have hopen : if u then 3 * j < k else j ≤ k := by
        cases u
        · simpa using hinv rfl
        · simp only [Bool.not_true, Bool.false_or, binGate, decide_eq_true_eq, hpj] at htake
          simp only [ite_true]; dsimp [k]; omega
      have hdeg_p : K - ((p :: s).map deg).sum = k - j := by
        simp only [List.map_cons, List.sum_cons, hpj]; dsimp [k]; omega
      have hinv_p : ((!u) = false) → j ≤ K - ((p :: s).map deg).sum := by
        intro hu; rw [hdeg_p]
        cases u
        · simp at hu
        · simp only [ite_true] at hopen; omega
      obtain ⟨hrec_m, hrec_l⟩ := ih hps (!u) (p :: s) hinv_p
      rw [hdeg_p] at hrec_m hrec_l
      have hjk : j ≤ k := by cases u <;> simp at hopen <;> omega
      have hdiv_sub : (k - j) / j + 1 = k / j := by
        have h1 : k = (k - j) + j := (Nat.sub_add_cancel hjk).symm
        conv_rhs => rw [h1]; rw [Nat.add_div_right _ hj]
      constructor
      · have htot := add_le_add hskip_m (mul_le_mul_of_nonneg_left hrec_m (hg p))
        refine htot.trans_eq ?_
        rw [Finset.sum_range_succ' (fun r =>
          if binReqU u j r ≤ k then sublistWeightSum g (p :: ps) r * Φ (binNextU u r) (k - r * j) else 0),
          Finset.sum_range_succ' (fun r =>
          if binReqU u j r ≤ k then sublistWeightSum g ps r * Φ (binNextU u r) (k - r * j) else 0),
          hdiv_sub, Finset.mul_sum]
        have hr0 : (if binReqU u j 0 ≤ k then sublistWeightSum g (p :: ps) 0 * Φ (binNextU u 0) (k - 0 * j) else 0) =
            (if binReqU u j 0 ≤ k then sublistWeightSum g ps 0 * Φ (binNextU u 0) (k - 0 * j) else 0) := by
          simp [sublistWeightSum_zero]
        rw [hr0]
        have hcomb :
            (∑ r ∈ Finset.range (k / j),
              if binReqU u j (r + 1) ≤ k then sublistWeightSum g ps (r + 1) * Φ (binNextU u (r + 1)) (k - (r + 1) * j) else 0) +
            (∑ r ∈ Finset.range (k / j),
              g p * (if binReqU (!u) j r ≤ k - j then sublistWeightSum g ps r * Φ (binNextU (!u) r) (k - j - r * j) else 0)) =
            ∑ r ∈ Finset.range (k / j),
              if binReqU u j (r + 1) ≤ k then sublistWeightSum g (p :: ps) (r + 1) * Φ (binNextU u (r + 1)) (k - (r + 1) * j) else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hiff := binReqU_step_iff u hj hopen (r := r)
          have hsub : k - j - r * j = k - (r + 1) * j := by
            rw [Nat.sub_sub, Nat.add_mul, Nat.one_mul, Nat.add_comm]
          by_cases hc : binReqU u j (r + 1) ≤ k
          · rw [ite_eq_left hc, ite_eq_left (hiff.mpr hc), ite_eq_left hc, binNextU_step, hsub]
            conv_rhs => unfold sublistWeightSum
            ring
          · simp [hc, mt hiff.mp hc]
        linarith
      · have htot := add_le_add hskip_l (mul_le_mul_of_nonneg_left
            (add_le_add hrec_l (mul_le_mul_of_nonneg_left hrec_m (Nat.cast_nonneg j))) (hg p))
        refine htot.trans_eq ?_
        have hmul_split :
            g p *
              ((∑ r ∈ Finset.range (k / j),
                  if binReqU (!u) j r ≤ k - j then sublistWeightSum g ps r *
                    (Ψ (binNextU (!u) r) (k - j - r * j) + ((r * j : ℕ) : ℝ) * Φ (binNextU (!u) r) (k - j - r * j)) else 0) +
               (j : ℝ) *
                ∑ r ∈ Finset.range (k / j),
                  if binReqU (!u) j r ≤ k - j then sublistWeightSum g ps r * Φ (binNextU (!u) r) (k - j - r * j) else 0) =
            (∑ r ∈ Finset.range (k / j),
              g p * (if binReqU (!u) j r ≤ k - j then sublistWeightSum g ps r *
                (Ψ (binNextU (!u) r) (k - j - r * j) + ((r * j : ℕ) : ℝ) * Φ (binNextU (!u) r) (k - j - r * j)) else 0)) +
            (∑ r ∈ Finset.range (k / j),
              g p * ((j : ℝ) * (if binReqU (!u) j r ≤ k - j then sublistWeightSum g ps r * Φ (binNextU (!u) r) (k - j - r * j) else 0))) := by
          rw [mul_add, Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun r _ => by ring
        rw [Finset.sum_range_succ' (fun r =>
          if binReqU u j r ≤ k then sublistWeightSum g (p :: ps) r *
            (Ψ (binNextU u r) (k - r * j) + ((r * j : ℕ) : ℝ) * Φ (binNextU u r) (k - r * j)) else 0),
          Finset.sum_range_succ' (fun r =>
          if binReqU u j r ≤ k then sublistWeightSum g ps r *
            (Ψ (binNextU u r) (k - r * j) + ((r * j : ℕ) : ℝ) * Φ (binNextU u r) (k - r * j)) else 0),
          hdiv_sub, hmul_split]
        have hr0 : (if binReqU u j 0 ≤ k then sublistWeightSum g (p :: ps) 0 *
              (Ψ (binNextU u 0) (k - 0 * j) + ((0 * j : ℕ) : ℝ) * Φ (binNextU u 0) (k - 0 * j)) else 0) =
            (if binReqU u j 0 ≤ k then sublistWeightSum g ps 0 *
              (Ψ (binNextU u 0) (k - 0 * j) + ((0 * j : ℕ) : ℝ) * Φ (binNextU u 0) (k - 0 * j)) else 0) := by
          simp [sublistWeightSum_zero]
        rw [hr0]
        have hcomb :
            (∑ r ∈ Finset.range (k / j),
              if binReqU u j (r + 1) ≤ k then sublistWeightSum g ps (r + 1) *
                (Ψ (binNextU u (r + 1)) (k - (r + 1) * j) + (((r + 1) * j : ℕ) : ℝ) * Φ (binNextU u (r + 1)) (k - (r + 1) * j)) else 0) +
            ((∑ r ∈ Finset.range (k / j),
              g p * (if binReqU (!u) j r ≤ k - j then sublistWeightSum g ps r *
                (Ψ (binNextU (!u) r) (k - j - r * j) + ((r * j : ℕ) : ℝ) * Φ (binNextU (!u) r) (k - j - r * j)) else 0)) +
             (∑ r ∈ Finset.range (k / j),
              g p * ((j : ℝ) * (if binReqU (!u) j r ≤ k - j then sublistWeightSum g ps r * Φ (binNextU (!u) r) (k - j - r * j) else 0)))) =
            ∑ r ∈ Finset.range (k / j),
              if binReqU u j (r + 1) ≤ k then sublistWeightSum g (p :: ps) (r + 1) *
                (Ψ (binNextU u (r + 1)) (k - (r + 1) * j) + (((r + 1) * j : ℕ) : ℝ) * Φ (binNextU u (r + 1)) (k - (r + 1) * j)) else 0 := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hiff := binReqU_step_iff u hj hopen (r := r)
          have hsub : k - j - r * j = k - (r + 1) * j := by
            rw [Nat.sub_sub, Nat.add_mul, Nat.one_mul, Nat.add_comm]
          by_cases hc : binReqU u j (r + 1) ≤ k
          · rw [ite_eq_left hc, ite_eq_left (hiff.mpr hc), ite_eq_left (hiff.mpr hc), ite_eq_left hc, binNextU_step, hsub]
            conv_rhs => unfold sublistWeightSum
            push_cast; ring
          · simp [hc, mt hiff.mp hc]
        linarith
    · have hu_true : u = true := by cases u <;> simp_all
      subst hu_true
      have htake' := htake
      simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true, binGate, decide_eq_false_iff_not, hpj] at htake'
      have hno : ∀ r, ¬ binReqU true j (r + 1) ≤ k := fun r => by
        unfold binReqU
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
        split_ifs with hmod
        · have : 3 * j + 1 ≤ (r + 1 + 2) * j + 1 := by nlinarith
          dsimp [k] at *; omega
        · have hr1 : 1 ≤ r := by
            cases r with
            | zero => exact absurd (by decide : Nat.mod (0 + 1) 2 = 1) hmod
            | succ m => omega
          have : 3 * j + 1 ≤ (r + 1 + 1) * j + 1 := by nlinarith
          dsimp [k] at *; omega
      rw [ite_eq_right htake]
      have hnil_m : tailMassSum deg K g Φ0 true s [] = 0 := by simp [tailMassSum]
      have hnil_l : tailLogSum deg K g Φ0 Ψ0 true s [] = 0 := by simp [tailLogSum]
      rw [hnil_m, hnil_l, add_zero, add_zero]
      constructor
      · refine hskip_m.trans_eq ?_
        rw [Finset.sum_range_succ' (fun r =>
          if binReqU true j r ≤ k then sublistWeightSum g ps r * Φ (binNextU true r) (k - r * j) else 0),
          Finset.sum_range_succ' (fun r =>
          if binReqU true j r ≤ k then sublistWeightSum g (p :: ps) r * Φ (binNextU true r) (k - r * j) else 0)]
        have hz1 : ∑ r ∈ Finset.range (k / j), (if binReqU true j (r + 1) ≤ k then
            sublistWeightSum g ps (r + 1) * Φ (binNextU true (r + 1)) (k - (r + 1) * j) else 0) = 0 :=
          Finset.sum_eq_zero fun r _ => by rw [ite_eq_right (hno r)]
        have hz2 : ∑ r ∈ Finset.range (k / j), (if binReqU true j (r + 1) ≤ k then
            sublistWeightSum g (p :: ps) (r + 1) * Φ (binNextU true (r + 1)) (k - (r + 1) * j) else 0) = 0 :=
          Finset.sum_eq_zero fun r _ => by rw [ite_eq_right (hno r)]
        rw [hz1, hz2]; simp [sublistWeightSum_zero]
      · refine hskip_l.trans_eq ?_
        rw [Finset.sum_range_succ' (fun r =>
          if binReqU true j r ≤ k then sublistWeightSum g ps r *
            (Ψ (binNextU true r) (k - r * j) + ((r * j : ℕ) : ℝ) * Φ (binNextU true r) (k - r * j)) else 0),
          Finset.sum_range_succ' (fun r =>
          if binReqU true j r ≤ k then sublistWeightSum g (p :: ps) r *
            (Ψ (binNextU true r) (k - r * j) + ((r * j : ℕ) : ℝ) * Φ (binNextU true r) (k - r * j)) else 0)]
        have hz1 : ∑ r ∈ Finset.range (k / j), (if binReqU true j (r + 1) ≤ k then
            sublistWeightSum g ps (r + 1) *
              (Ψ (binNextU true (r + 1)) (k - (r + 1) * j) + (((r + 1) * j : ℕ) : ℝ) * Φ (binNextU true (r + 1)) (k - (r + 1) * j)) else 0) = 0 :=
          Finset.sum_eq_zero fun r _ => by rw [ite_eq_right (hno r)]
        have hz2 : ∑ r ∈ Finset.range (k / j), (if binReqU true j (r + 1) ≤ k then
            sublistWeightSum g (p :: ps) (r + 1) *
              (Ψ (binNextU true (r + 1)) (k - (r + 1) * j) + (((r + 1) * j : ℕ) : ℝ) * Φ (binNextU true (r + 1)) (k - (r + 1) * j)) else 0) = 0 :=
          Finset.sum_eq_zero fun r _ => by rw [ite_eq_right (hno r)]
        rw [hz1, hz2]; simp [sublistWeightSum_zero]
def smallWords19 (deg : ℕ → ℕ) (u : Bool) (rem : ℕ) : List (List ℕ) :=
  retainedWords (binGateRem deg rem) u smallPs19 []
noncomputable def foldedCoeff19 (deg : ℕ → ℕ) (u : Bool) (rem r2 : ℕ) : ℝ :=
  ((smallWords19 deg u rem).map fun w2 =>
    if r2 ∣ w2.prod then (-1 : ℝ) ^ w2.length / (w2.prod.totient : ℝ) else 0).sum
theorem smallWords19_sublist (deg : ℕ → ℕ) (u : Bool) (rem : ℕ) {w2 : List ℕ}
    (hw2 : w2 ∈ smallWords19 deg u rem) : w2.Sublist smallPs19 :=
  retained_sublist (binGateRem deg rem) u smallPs19 [] w2 hw2
private theorem sublist_prod_dvd : ∀ {L1 L2 : List ℕ}, L1.Sublist L2 → L1.prod ∣ L2.prod
  | _, _, List.Sublist.slnil => dvd_refl 1
  | _, _, List.Sublist.cons a h => dvd_mul_of_dvd_right (sublist_prod_dvd h) a
  | _, _, List.Sublist.cons_cons a h => mul_dvd_mul_left a (sublist_prod_dvd h)
theorem smallWords19_dvd_M19 (deg : ℕ → ℕ) (u : Bool) (rem : ℕ) {w2 : List ℕ}
    (hw2 : w2 ∈ smallWords19 deg u rem) : w2.prod ∣ M19 := by
  rw [← smallPs19_prod]
  exact sublist_prod_dvd (smallWords19_sublist deg u rem hw2)
noncomputable def wSmall0 (r2 : ℕ) : ℝ :=
  (r2.totient : ℝ) * ChenSections.SharedWindows.density r2
noncomputable def wSmall1 (r2 : ℕ) : ℝ :=
  (r2.totient : ℝ) * Real.sqrt (ChenSections.SharedWindows.density r2 * ChenSections.SharedWindows.correction r2)
noncomputable def headMass19 (deg : ℕ → ℕ) (W : ℕ → ℝ) (u : Bool) (rem : ℕ) : ℝ :=
  ∑ r2 ∈ M19.divisors, |foldedCoeff19 deg u rem r2| * W r2
noncomputable def g_q1 (p : ℕ) : ℝ :=
  (1 + Real.sqrt (((p : ℝ) - 2) * (2 - 3 / (p : ℝ)))) / ((p : ℝ) - 1)
private theorem coprime_divisors_mul_sum {d1 d2 : ℕ} (hcop : d1.Coprime d2)
    (hd1 : 0 < d1) (hd2 : 0 < d2) {α : Type*} [AddCommMonoid α] (F : ℕ → α) :
    (∑ r ∈ (d1 * d2).divisors, F r) = ∑ r1 ∈ d1.divisors, ∑ r2 ∈ d2.divisors, F (r1 * r2) := by
  have hbij : (d1 * d2).divisors = (d1.divisors ×ˢ d2.divisors).image (fun p => p.1 * p.2) := by
    ext r
    simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨hrd, _⟩
      obtain ⟨r1, r2, hr1, hr2, rfl⟩ := Nat.dvd_mul.mp hrd
      exact ⟨r1, r2, ⟨⟨hr1, hd1.ne'⟩, ⟨hr2, hd2.ne'⟩⟩, rfl⟩
    · rintro ⟨r1, r2, ⟨⟨hr1, _⟩, ⟨hr2, _⟩⟩, rfl⟩
      exact ⟨Nat.mul_dvd_mul hr1 hr2, (Nat.mul_pos hd1 hd2).ne'⟩
  rw [hbij, Finset.sum_image, Finset.sum_product]
  intro p hp q hq hpq
  simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at hp hq
  have hc1 : p.1.Coprime q.2 := hcop.coprime_dvd_left hp.1.1 |>.coprime_dvd_right hq.2.1
  have hc2 : q.1.Coprime p.2 := hcop.coprime_dvd_left hq.1.1 |>.coprime_dvd_right hp.2.1
  have h1 : p.1 ∣ q.1 := hc1.dvd_of_dvd_mul_right ⟨p.2, by linarith⟩
  have h2 : q.1 ∣ p.1 := hc2.dvd_of_dvd_mul_right ⟨q.2, by linarith⟩
  have heq1 : p.1 = q.1 := Nat.dvd_antisymm h1 h2
  have hp1_pos : 0 < p.1 := Nat.pos_of_dvd_of_pos hp.1.1 hd1
  have heq2 : p.2 = q.2 := Nat.eq_of_mul_eq_mul_left hp1_pos (by dsimp at hpq; rw [← heq1] at hpq; exact hpq)
  exact Prod.ext heq1 heq2
private theorem density_mul_of_coprime {r1 r2 : ℕ} (hcop : r1.Coprime r2) (h1 : r1 ≠ 0) (h2 : r2 ≠ 0) :
    ChenSections.SharedWindows.density (r1 * r2) =
      ChenSections.SharedWindows.density r1 * ChenSections.SharedWindows.density r2 := by
  unfold ChenSections.SharedWindows.density
  rw [Nat.primeFactors_mul h1 h2, Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop)]
private theorem correction_mul_of_coprime {r1 r2 : ℕ} (hcop : r1.Coprime r2) (h1 : r1 ≠ 0) (h2 : r2 ≠ 0) :
    ChenSections.SharedWindows.correction (r1 * r2) =
      ChenSections.SharedWindows.correction r1 * ChenSections.SharedWindows.correction r2 := by
  unfold ChenSections.SharedWindows.correction
  rw [Nat.primeFactors_mul h1 h2, Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop),
    Nat.totient_mul hcop, Nat.cast_mul, mul_div_mul_comm]
private theorem density_nonneg_of_odd {r : ℕ} (hodd : Odd r) :
    0 ≤ ChenSections.SharedWindows.density r := by
  unfold ChenSections.SharedWindows.density
  refine Finset.prod_nonneg fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hp_odd := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
    obtain ⟨k, hk⟩ := hp_odd; have := hpr.two_le; exact_mod_cast (by omega : 3 ≤ p)
  exact div_nonneg (by linarith) (by linarith)
private theorem correction_nonneg_of_odd {r : ℕ} (hodd : Odd r) :
    0 ≤ ChenSections.SharedWindows.correction r := by
  unfold ChenSections.SharedWindows.correction
  refine div_nonneg (Finset.prod_nonneg fun p hp => ?_) (Nat.cast_nonneg _)
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hp_odd := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
    obtain ⟨k, hk⟩ := hp_odd; have := hpr.two_le; exact_mod_cast (by omega : 3 ≤ p)
  have : 3 / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hp3
  linarith
private theorem wSmall0_nonneg {r : ℕ} (hodd : Odd r) : 0 ≤ wSmall0 r :=
  mul_nonneg (Nat.cast_nonneg _) (density_nonneg_of_odd hodd)
private theorem wSmall1_nonneg (r : ℕ) : 0 ≤ wSmall1 r :=
  mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
def degSum (deg : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, deg p
noncomputable def headDeg19 (deg : ℕ → ℕ) (W : ℕ → ℝ) (u : Bool) (rem : ℕ) : ℝ :=
  ∑ r2 ∈ M19.divisors, |foldedCoeff19 deg u rem r2| * W r2 * (degSum deg r2 : ℝ)
private theorem retainedWords_count_nil (gate : List ℕ → ℕ → Bool) (ps : List ℕ) :
    ∀ (u : Bool) (s : List ℕ), (retainedWords gate u ps s).count [] = 1 := by
  induction ps with
  | nil => intro _ _; simp [retainedWords]
  | cons p t ih =>
    intro u s
    simp only [retainedWords, List.count_append]
    have h0 : (if (!u || gate s p) = true then
        (retainedWords gate (!u) t (p :: s)).map (List.cons p) else []).count [] = 0 := by
      split_ifs
      · rw [List.count_eq_zero]
        intro hmem; obtain ⟨w, _, hw⟩ := List.mem_map.mp hmem; cases hw
      · rfl
    rw [h0, add_zero, ih]
private theorem list_sum_if_nil_eq_one {L : List (List ℕ)} (hc : L.count [] = 1) (c : ℝ) :
    (L.map fun w => if w = [] then c else 0).sum = c := by
  induction L with
  | nil => simp at hc
  | cons a t ih =>
    simp only [List.count_cons, List.map_cons, List.sum_cons] at hc ⊢
    by_cases ha : a = []
    · subst ha
      simp only [beq_self_eq_true, ite_true] at hc ⊢
      have ht0 : t.count [] = 0 := by omega
      have hnil : ∀ w ∈ t, w ≠ [] := fun w hw he => by
        subst he; exact absurd (List.count_pos_iff.mpr hw) (by omega)
      have hz : (t.map fun w => if w = [] then c else 0).sum = 0 := by
        have hmap : t.map (fun w => if w = [] then c else 0) = t.map (fun _ => (0 : ℝ)) :=
          List.map_congr_left fun w hw => ite_eq_right (hnil w hw)
        rw [hmap]; clear hmap hnil ht0 hc
        induction t with
        | nil => simp
        | cons _ _ _ => simp
      rw [hz, add_zero]
    · have hbeq : (a == []) = false := beq_false_of_ne ha
      rw [hbeq] at hc
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hc
      rw [ite_eq_right ha, zero_add]
      exact ih hc
private theorem word_prod_arith {L : List ℕ} (hnd : L.Nodup) (hpr : ∀ p ∈ L, p.Prime)
    (hodd : ∀ p ∈ L, Odd p) :
    Odd L.prod ∧ Squarefree L.prod ∧ 0 < L.prod ∧ L.prod.primeFactors = L.toFinset := by
  induction L with
  | nil => simp
  | cons p t ih =>
    obtain ⟨hpt, ht_nd⟩ := List.nodup_cons.mp hnd
    have hp := hpr p List.mem_cons_self
    have ht_pr : ∀ q ∈ t, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
    have ht_odd : ∀ q ∈ t, Odd q := fun q hq => hodd q (List.mem_cons_of_mem _ hq)
    obtain ⟨ho, hsq, hpos, hpf⟩ := ih ht_nd ht_pr ht_odd
    have hcop : p.Coprime t.prod := hp.coprime_iff_not_dvd.mpr fun hd =>
      hpt (prime_dvd_list_product p hp t ht_pr hd)
    refine ⟨(hodd p List.mem_cons_self).mul ho, ?_, Nat.mul_pos hp.pos hpos, ?_⟩
    · rw [List.prod_cons, Nat.squarefree_mul hcop]; exact ⟨hp.squarefree, hsq⟩
    · rw [List.prod_cons, Nat.primeFactors_mul hp.ne_zero hpos.ne', hp.primeFactors, hpf, List.toFinset_cons]
      rfl
private theorem prod_primeFactors_eq_wordWeight {g : ℕ → ℝ} {w : List ℕ}
    (hnd : w.Nodup) (hpr : ∀ p ∈ w, p.Prime) (hodd : ∀ p ∈ w, Odd p) :
    (∏ p ∈ w.prod.primeFactors, g p) = wordWeight g w := by
  rw [(word_prod_arith hnd hpr hodd).2.2.2, List.prod_toFinset g hnd]
  rfl
private theorem log_dvd_le_degSum {deg : ℕ → ℕ} {h : ℝ} (_hh : 0 ≤ h)
    {n : ℕ} (hsq : Squarefree n) (hlog : ∀ p ∈ n.primeFactors, Real.log (p : ℝ) ≤ (deg p : ℝ) * h) :
    Real.log (n : ℝ) ≤ (degSum deg n : ℝ) * h := by
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  have hpos : ∀ p ∈ n.primeFactors, (p : ℝ) ≠ 0 := fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hlog_eq : Real.log (n : ℝ) = ∑ p ∈ n.primeFactors, Real.log (p : ℝ) := by
    conv_lhs => rw [← hprod, Nat.cast_prod]
    rw [Real.log_prod hpos]
  rw [hlog_eq, degSum, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum hlog
private theorem degSum_le_word_map {deg : ℕ → ℕ} {w : List ℕ} {r : ℕ}
    (hnd : w.Nodup) (hpr : ∀ p ∈ w, p.Prime) (hodd : ∀ p ∈ w, Odd p) (hr : r ∣ w.prod) :
    degSum deg r ≤ (w.map deg).sum := by
  have ha := word_prod_arith hnd hpr hodd
  have hsub : r.primeFactors ⊆ w.toFinset := by
    rw [← ha.2.2.2]; exact Nat.primeFactors_mono hr ha.2.2.1.ne'
  unfold degSum
  refine (Finset.sum_le_sum_of_subset hsub).trans_eq ?_
  rw [List.sum_toFinset deg hnd]
private theorem wSmall0_one : wSmall0 1 = 1 := by
  simp [wSmall0, ChenSections.SharedWindows.density]
private theorem wSmall1_one : wSmall1 1 = 1 := by
  simp [wSmall1, ChenSections.SharedWindows.density, ChenSections.SharedWindows.correction]
private theorem degSum_one (deg : ℕ → ℕ) : degSum deg 1 = 0 := by
  simp [degSum]
private theorem word_coprime_M19 : ∀ (w : List ℕ), (∀ p ∈ w, p.Prime) → (∀ p ∈ w, 19 < p) →
    w.prod.Coprime M19 := fun w hpr hgt => by
  rw [← smallPs19_prod]
  induction w with
  | nil => simp
  | cons p t ih =>
    have hp_pr := hpr p List.mem_cons_self
    have hp_gt := hgt p List.mem_cons_self
    have hp_cop : p.Coprime smallPs19.prod := hp_pr.coprime_iff_not_dvd.mpr fun hd => by
      have hmem := prime_dvd_list_product p hp_pr smallPs19 smallPs19_prime hd
      have : p ≤ 19 := by simp [smallPs19] at hmem; omega
      omega
    exact hp_cop.mul_left (ih (fun q hq => hpr q (List.mem_cons_of_mem _ hq))
      (fun q hq => hgt q (List.mem_cons_of_mem _ hq)))
private theorem double_sum_factor_helper (S1 S2 : Finset ℕ) (K_pf q0 q1 P0 P1 h dw : ℝ)
    (a0 a1 b0 b1 d2 : ℕ → ℝ) :
    (∑ r1 ∈ S1, ∑ r2 ∈ S2,
      K_pf * (a0 r1 * b0 r2 * q0 + a1 r1 * b1 r2 * q1) * (P0 + P1 * h * (dw + d2 r2))) =
    K_pf *
      (q0 * (P0 * ((∑ r1 ∈ S1, a0 r1) * (∑ r2 ∈ S2, b0 r2)) +
             P1 * h * ((∑ r1 ∈ S1, a0 r1) * ((∑ r2 ∈ S2, b0 r2 * d2 r2) + dw * (∑ r2 ∈ S2, b0 r2)))) +
       q1 * (P0 * ((∑ r1 ∈ S1, a1 r1) * (∑ r2 ∈ S2, b1 r2)) +
             P1 * h * ((∑ r1 ∈ S1, a1 r1) * ((∑ r2 ∈ S2, b1 r2 * d2 r2) + dw * (∑ r2 ∈ S2, b1 r2))))) := by
  have hmul : ∀ (f : ℕ → ℝ) (g : ℕ → ℝ),
      (∑ r1 ∈ S1, f r1) * (∑ r2 ∈ S2, g r2) = ∑ r1 ∈ S1, ∑ r2 ∈ S2, f r1 * g r2 := fun f g => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r1 _ => Finset.mul_sum _ _ _
  have h1 : (∑ r1 ∈ S1, a0 r1) * ((∑ r2 ∈ S2, b0 r2 * d2 r2) + dw * (∑ r2 ∈ S2, b0 r2)) =
      ∑ r1 ∈ S1, ∑ r2 ∈ S2, a0 r1 * (b0 r2 * d2 r2 + dw * b0 r2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, hmul]
  have h2 : (∑ r1 ∈ S1, a1 r1) * ((∑ r2 ∈ S2, b1 r2 * d2 r2) + dw * (∑ r2 ∈ S2, b1 r2)) =
      ∑ r1 ∈ S1, ∑ r2 ∈ S2, a1 r1 * (b1 r2 * d2 r2 + dw * b1 r2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, hmul]
  rw [hmul a0 b0, hmul a1 b1, h1, h2]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => by ring
private theorem density_one_eq : ChenSections.SharedWindows.density 1 = 1 := by
  simp [ChenSections.SharedWindows.density]
private theorem correction_one_eq : ChenSections.SharedWindows.correction 1 = 1 := by
  simp [ChenSections.SharedWindows.correction]
private theorem folded19_single_word_bound
    (deg : ℕ → ℕ) (K z : ℕ) {h K_pf q0 q1 P0 P1 : ℝ}
    (hh : 0 ≤ h) (hK_pf : 0 ≤ K_pf) (hq0 : 0 ≤ q0) (hq1 : 0 ≤ q1) (hP0 : 0 ≤ P0) (hP1 : 0 ≤ P1)
    (hlog_all : ∀ p ∈ sievePrimes z, Real.log (p : ℝ) ≤ (deg p : ℝ) * h)
    (hlog_M19 : ∀ p ∈ M19.primeFactors, Real.log (p : ℝ) ≤ (deg p : ℝ) * h)
    (T : (d r : ℕ) → DirichletCharacter ℂ r → ℂ)
    (hinvar : ∀ d1 r1 r2 d2 : ℕ, d1.Coprime M19 → r1 ∣ d1 → r2 ∣ d2 → d2 ∣ M19 →
      ∀ ξ : DirichletCharacter ℂ (r1 * r2), T (d1 * d2) (r1 * r2) ξ = T (d1 * r2) (r1 * r2) ξ)
    (hprim : ∀ d1 r1 r2 : ℕ, Odd d1 → Squarefree d1 → d1.Coprime M19 →
      r1 ∣ d1 → r2 ∣ M19 → r1 * r2 ≠ 1 →
      ‖∑ ξ ∈ ChenSections.PrimitiveCharacters.primitiveFamily (r1 * r2), T (d1 * r2) (r1 * r2) ξ‖ ≤
        K_pf * ((r1 * r2).totient : ℝ) *
          (ChenSections.SharedWindows.density (r1 * r2) * q0 +
           Real.sqrt (ChenSections.SharedWindows.density (r1 * r2) * ChenSections.SharedWindows.correction (r1 * r2)) * q1) *
          (P0 + P1 * Real.log ((r1 * r2 : ℕ) : ℝ)))
    (hsum0 : ∀ d1 : ℕ, Squarefree d1 → Odd d1 →
      (∑ r1 ∈ d1.divisors, ((r1.totient : ℝ) / (d1.totient : ℝ)) * ChenSections.SharedWindows.density r1) ≤ 1)
    (hsum1 : ∀ d1 : ℕ, Squarefree d1 → Odd d1 →
      (∑ r1 ∈ d1.divisors, ((r1.totient : ℝ) / (d1.totient : ℝ)) *
        Real.sqrt (ChenSections.SharedWindows.density r1 * ChenSections.SharedWindows.correction r1)) ≤
        ∏ p ∈ d1.primeFactors, g_q1 p)
    (w1 : List ℕ) (hnd1 : w1.Nodup) (hpr1 : ∀ p ∈ w1, p.Prime) (hodd1 : ∀ p ∈ w1, Odd p)
    (hgt19 : ∀ p ∈ w1, 19 < p) (hw1_mem : ∀ p ∈ w1, p ∈ sievePrimes z) :
    let F_val : ℕ → ℝ := fun d =>
      ∑ r ∈ d.divisors.erase 1,
        (∑ ξ ∈ ChenSections.PrimitiveCharacters.primitiveFamily r, T d r ξ).re / (d.totient : ℝ)
    let p0 := |foldedCoeff19 deg true K 1|
    |((smallWords19 deg (parityNext true w1.length) (K - (w1.map deg).sum)).map fun w2 =>
        (-1 : ℝ) ^ (w1.length + w2.length) * F_val (w1.prod * w2.prod)).sum| ≤
    K_pf *
      (q0 * (P0 * (wordWeight (fun _ => 1) w1 * headMass19 deg wSmall0 (parityNext true w1.length) (K - (w1.map deg).sum) -
                (if w1 = [] then p0 else 0)) +
             P1 * h * (wordWeight (fun _ => 1) w1 *
                (headDeg19 deg wSmall0 (parityNext true w1.length) (K - (w1.map deg).sum) +
                 ((w1.map deg).sum : ℝ) * headMass19 deg wSmall0 (parityNext true w1.length) (K - (w1.map deg).sum)))) +
       q1 * (P0 * (wordWeight g_q1 w1 * headMass19 deg wSmall1 (parityNext true w1.length) (K - (w1.map deg).sum) -
                (if w1 = [] then p0 else 0)) +
             P1 * h * (wordWeight g_q1 w1 *
                (headDeg19 deg wSmall1 (parityNext true w1.length) (K - (w1.map deg).sum) +
                 ((w1.map deg).sum : ℝ) * headMass19 deg wSmall1 (parityNext true w1.length) (K - (w1.map deg).sum))))) := by
  intro F_val p0
  set u1 := parityNext true w1.length
  set k1 := K - (w1.map deg).sum
  set d1 := w1.prod
  obtain ⟨hd1_odd, hd1_sq, hd1_pos, _⟩ := word_prod_arith hnd1 hpr1 hodd1
  have hd1_cop : d1.Coprime M19 := word_coprime_M19 w1 hpr1 hgt19
  have hphi1_pos : (0 : ℝ) < (d1.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1_pos
  have hfold_eq :
      ((smallWords19 deg u1 k1).map fun w2 =>
        (-1 : ℝ) ^ (w1.length + w2.length) * F_val (d1 * w2.prod)).sum =
      (-1 : ℝ) ^ w1.length *
        ∑ r1 ∈ d1.divisors, ∑ r2 ∈ M19.divisors,
          if r1 * r2 ≠ 1 then
            foldedCoeff19 deg u1 k1 r2 *
              ((∑ ξ ∈ ChenSections.PrimitiveCharacters.primitiveFamily (r1 * r2), T (d1 * r2) (r1 * r2) ξ).re /
                (d1.totient : ℝ))
          else 0 := by
    have hterm : ∀ w2 ∈ smallWords19 deg u1 k1,
        (-1 : ℝ) ^ (w1.length + w2.length) * F_val (d1 * w2.prod) =
        (-1 : ℝ) ^ w1.length *
          ∑ r1 ∈ d1.divisors, ∑ r2 ∈ M19.divisors,
            if r1 * r2 ≠ 1 then
              (if r2 ∣ w2.prod then (-1 : ℝ) ^ w2.length / (w2.prod.totient : ℝ) else 0) *
                ((∑ ξ ∈ ChenSections.PrimitiveCharacters.primitiveFamily (r1 * r2), T (d1 * r2) (r1 * r2) ξ).re /
                  (d1.totient : ℝ))
            else 0 := fun w2 hw2 => by
      have hd2_dvd : w2.prod ∣ M19 := smallWords19_dvd_M19 deg u1 k1 hw2
      have hd2_pos : 0 < w2.prod := Nat.pos_of_dvd_of_pos hd2_dvd (by decide)
      have hcop12 : d1.Coprime w2.prod := hd1_cop.coprime_dvd_right hd2_dvd
      rw [pow_add, mul_assoc]; congr 1
      dsimp only [F_val]
      have hfilt_er : ∀ (S : Finset ℕ) (g : ℕ → ℝ),
          (∑ r ∈ S.erase 1, g r) = ∑ r ∈ S, if r ≠ 1 then g r else 0 := fun S g => by
        rw [← Finset.sum_filter]; congr 1; ext r; simp [and_comm]
      rw [hfilt_er, coprime_divisors_mul_sum hcop12 hd1_pos hd2_pos]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r1 hr1 => ?_
      have hr1_dvd : r1 ∣ d1 := Nat.dvd_of_mem_divisors hr1
      rw [Finset.mul_sum]
      have hdiv_sub : w2.prod.divisors = M19.divisors.filter (fun r2 => r2 ∣ w2.prod) := by
        ext r2; simp only [Nat.mem_divisors, Finset.mem_filter]
        constructor
        · rintro ⟨h1, _⟩; exact ⟨⟨dvd_trans h1 hd2_dvd, by decide⟩, h1⟩
        · rintro ⟨_, h2⟩; exact ⟨h2, hd2_pos.ne'⟩
      rw [hdiv_sub, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r2 _ => ?_
      by_cases hd2' : r2 ∣ w2.prod
      · by_cases h12 : r1 * r2 ≠ 1
        · rw [ite_eq_left hd2', ite_eq_left h12, ite_eq_left h12, ite_eq_left hd2']
          have hin := hinvar d1 r1 r2 w2.prod hd1_cop hr1_dvd hd2' hd2_dvd
          have hsum_T : (∑ ξ ∈ ChenSections.PrimitiveCharacters.primitiveFamily (r1 * r2), T (d1 * w2.prod) (r1 * r2) ξ) =
              ∑ ξ ∈ ChenSections.PrimitiveCharacters.primitiveFamily (r1 * r2), T (d1 * r2) (r1 * r2) ξ :=
            Finset.sum_congr rfl fun ξ _ => hin ξ
          rw [hsum_T, Nat.totient_mul hcop12, Nat.cast_mul]; ring
        · rw [ite_eq_left hd2', ite_eq_right h12, ite_eq_right h12, mul_zero]
      · by_cases h12 : r1 * r2 ≠ 1
        · rw [ite_eq_right hd2', ite_eq_left h12, ite_eq_right hd2']; ring
        · rw [ite_eq_right hd2', ite_eq_right h12]
    rw [List.map_congr_left hterm]
    have hpull_list : ∀ (L : List (List ℕ)) (c : ℝ) (f : List ℕ → ℝ),
        (L.map fun x => c * f x).sum = c * (L.map f).sum := fun L c f => by
      induction L with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have hswap_list : ∀ (L : List (List ℕ)) (S : Finset ℕ) (f : List ℕ → ℕ → ℝ),
        (L.map fun a => ∑ b ∈ S, f a b).sum = ∑ b ∈ S, (L.map fun a => f a b).sum := fun L S f => by
      induction L with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
    rw [hpull_list]; congr 1
    rw [hswap_list]
    refine Finset.sum_congr rfl fun r1 _ => ?_
    rw [hswap_list]
    refine Finset.sum_congr rfl fun r2 _ => ?_
    by_cases h12 : r1 * r2 ≠ 1
    · rw [ite_eq_left h12]
      have hcon : (smallWords19 deg u1 k1).map (fun a => if r1 * r2 ≠ 1 then
            (if r2 ∣ a.prod then (-1 : ℝ) ^ a.length / (a.prod.totient : ℝ) else 0) *
              ((∑ ξ ∈ ChenSections.PrimitiveCharacters.primitiveFamily (r1 * r2), T (d1 * r2) (r1 * r2) ξ).re / (d1.totient : ℝ))
          else 0) =
          (smallWords19 deg u1 k1).map (fun a =>
            (if r2 ∣ a.prod then (-1 : ℝ) ^ a.length / (a.prod.totient : ℝ) else 0) *
              ((∑ ξ ∈ ChenSections.PrimitiveCharacters.primitiveFamily (r1 * r2), T (d1 * r2) (r1 * r2) ξ).re / (d1.totient : ℝ))) :=
        List.map_congr_left fun a _ => ite_eq_left h12
      rw [hcon]
      have hpull_r : ∀ (L : List (List ℕ)) (c : ℝ) (f : List ℕ → ℝ),
          (L.map fun x => f x * c).sum = (L.map f).sum * c := fun L c f => by
        induction L with
        | nil => simp
        | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      rw [hpull_r]; rfl
    · rw [ite_eq_right h12]
      have hcon : (smallWords19 deg u1 k1).map (fun a => if r1 * r2 ≠ 1 then
            (if r2 ∣ a.prod then (-1 : ℝ) ^ a.length / (a.prod.totient : ℝ) else 0) *
              ((∑ ξ ∈ ChenSections.PrimitiveCharacters.primitiveFamily (r1 * r2), T (d1 * r2) (r1 * r2) ξ).re / (d1.totient : ℝ))
          else 0) = (smallWords19 deg u1 k1).map (fun _ => (0 : ℝ)) :=
        List.map_congr_left fun a _ => ite_eq_right h12
      rw [hcon]
      clear hcon hterm
      generalize smallWords19 deg u1 k1 = L
      induction L with
      | nil => simp
      | cons _ _ _ => simp
  rw [hfold_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have htri : |∑ r1 ∈ d1.divisors, ∑ r2 ∈ M19.divisors,
        if r1 * r2 ≠ 1 then
          foldedCoeff19 deg u1 k1 r2 *
            ((∑ ξ ∈ ChenSections.PrimitiveCharacters.primitiveFamily (r1 * r2), T (d1 * r2) (r1 * r2) ξ).re /
              (d1.totient : ℝ))
        else 0| ≤
      ∑ r1 ∈ d1.divisors, ∑ r2 ∈ M19.divisors,
        if r1 * r2 ≠ 1 then
          |foldedCoeff19 deg u1 k1 r2| *
            (K_pf * (((r1.totient : ℝ) / (d1.totient : ℝ)) * (r2.totient : ℝ)) *
              (ChenSections.SharedWindows.density r1 * ChenSections.SharedWindows.density r2 * q0 +
               Real.sqrt (ChenSections.SharedWindows.density r1 * ChenSections.SharedWindows.correction r1) *
                 Real.sqrt (ChenSections.SharedWindows.density r2 * ChenSections.SharedWindows.correction r2) * q1) *
              (P0 + P1 * h * (((w1.map deg).sum : ℝ) + (degSum deg r2 : ℝ))))
        else 0 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r1 hr1 => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r2 hr2 => ?_)
    split_ifs with h12
    · rw [abs_mul, abs_div, abs_of_pos hphi1_pos]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hr1_dvd := Nat.dvd_of_mem_divisors hr1
      have hr2_dvd := Nat.dvd_of_mem_divisors hr2
      have hr1_pos : 0 < r1 := Nat.pos_of_dvd_of_pos hr1_dvd hd1_pos
      have hr2_pos : 0 < r2 := Nat.pos_of_dvd_of_pos hr2_dvd (by decide)
      have hcop_r : r1.Coprime r2 := (hd1_cop.coprime_dvd_left hr1_dvd).coprime_dvd_right hr2_dvd
      have hre := (Complex.abs_re_le_norm _).trans (hprim d1 r1 r2 hd1_odd hd1_sq hd1_cop hr1_dvd hr2_dvd h12)
      have hlog_le : Real.log ((r1 * r2 : ℕ) : ℝ) ≤ h * (((w1.map deg).sum : ℝ) + (degSum deg r2 : ℝ)) := by
        rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hr1_pos.ne') (by exact_mod_cast hr2_pos.ne')]
        have hr1_sq := hd1_sq.squarefree_of_dvd hr1_dvd
        have hr2_sq := M19_sqfree.squarefree_of_dvd hr2_dvd
        have hlog_r1 : Real.log (r1 : ℝ) ≤ (degSum deg r1 : ℝ) * h :=
          log_dvd_le_degSum hh hr1_sq fun p hp => by
            have hp_w1 : p ∈ w1 := List.mem_toFinset.mp ((word_prod_arith hnd1 hpr1 hodd1).2.2.2 ▸
              Nat.primeFactors_mono hr1_dvd hd1_pos.ne' hp)
            exact hlog_all p (hw1_mem p hp_w1)
        have hlog_r2 : Real.log (r2 : ℝ) ≤ (degSum deg r2 : ℝ) * h :=
          log_dvd_le_degSum hh hr2_sq fun p hp => hlog_M19 p (Nat.primeFactors_mono hr2_dvd (by decide) hp)
        have hdeg_r1 : (degSum deg r1 : ℝ) ≤ ((w1.map deg).sum : ℝ) := by
          exact_mod_cast degSum_le_word_map hnd1 hpr1 hodd1 hr1_dvd
        have h1 := mul_le_mul_of_nonneg_right hdeg_r1 hh
        linarith
      have hdens_mul := density_mul_of_coprime hcop_r hr1_pos.ne' hr2_pos.ne'
      have hcorr_mul := correction_mul_of_coprime hcop_r hr1_pos.ne' hr2_pos.ne'
      have hr1_odd : Odd r1 := hd1_odd.of_dvd_nat hr1_dvd
      have hr2_odd : Odd r2 := M19_odd.of_dvd_nat hr2_dvd
      have hsqrt_mul : Real.sqrt (ChenSections.SharedWindows.density (r1 * r2) * ChenSections.SharedWindows.correction (r1 * r2)) =
          Real.sqrt (ChenSections.SharedWindows.density r1 * ChenSections.SharedWindows.correction r1) *
          Real.sqrt (ChenSections.SharedWindows.density r2 * ChenSections.SharedWindows.correction r2) := by
        rw [hdens_mul, hcorr_mul,
          show ChenSections.SharedWindows.density r1 * ChenSections.SharedWindows.density r2 *
              (ChenSections.SharedWindows.correction r1 * ChenSections.SharedWindows.correction r2) =
            (ChenSections.SharedWindows.density r1 * ChenSections.SharedWindows.correction r1) *
            (ChenSections.SharedWindows.density r2 * ChenSections.SharedWindows.correction r2) by ring,
          Real.sqrt_mul (mul_nonneg (density_nonneg_of_odd hr1_odd) (correction_nonneg_of_odd hr1_odd))]
      have hstep := div_le_div_of_nonneg_right hre hphi1_pos.le
      refine hstep.trans ?_
      rw [Nat.totient_mul hcop_r, Nat.cast_mul, hsqrt_mul, hdens_mul]
      have hmid_nn : 0 ≤ K_pf * (((r1.totient : ℝ) / (d1.totient : ℝ)) * (r2.totient : ℝ)) *
          (ChenSections.SharedWindows.density r1 * ChenSections.SharedWindows.density r2 * q0 +
           Real.sqrt (ChenSections.SharedWindows.density r1 * ChenSections.SharedWindows.correction r1) *
             Real.sqrt (ChenSections.SharedWindows.density r2 * ChenSections.SharedWindows.correction r2) * q1) := by
        have hd1_nn := density_nonneg_of_odd hr1_odd
        have hd2_nn := density_nonneg_of_odd hr2_odd
        positivity
      have hP_le : P0 + P1 * Real.log ((r1 * r2 : ℕ) : ℝ) ≤
          P0 + P1 * h * (((w1.map deg).sum : ℝ) + (degSum deg r2 : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hlog_le hP1; linarith
      refine (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hP_le hmid_nn)
    · simp
  refine htri.trans ?_
  by_cases hw1_nil : w1 = []
  · subst hw1_nil
    have hd1_one : d1 = 1 := rfl
    have hu1_eq : u1 = true := rfl
    have hk1_eq : k1 = K := by simp [k1]
    rw [hd1_one, hu1_eq, hk1_eq]
    simp only [Nat.divisors_one, Finset.sum_singleton, one_mul, Nat.totient_one, Nat.cast_one,
      div_one, density_one_eq, correction_one_eq, Real.sqrt_one, List.map_nil, List.sum_nil,
      Nat.cast_zero, zero_add, wordWeight, List.prod_nil, ite_true, zero_mul, add_zero]
    have h1_mem : 1 ∈ M19.divisors := Nat.one_mem_divisors.mpr (by decide)
    have hsum_er : ∀ (W : ℕ → ℝ) (hW1 : W 1 = 1),
        (∑ r2 ∈ M19.divisors, if r2 ≠ 1 then |foldedCoeff19 deg true K r2| * W r2 else 0) =
          headMass19 deg W true K - p0 := fun W hW1 => by
      unfold headMass19
      have h1 : (∑ r2 ∈ M19.divisors, if r2 ≠ 1 then |foldedCoeff19 deg true K r2| * W r2 else 0) =
          ∑ r2 ∈ M19.divisors.erase 1, |foldedCoeff19 deg true K r2| * W r2 := by
        rw [← Finset.add_sum_erase _ _ h1_mem]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun r2 hr2 => ite_eq_left (Finset.ne_of_mem_erase hr2)
      have h2 : (∑ r2 ∈ M19.divisors, |foldedCoeff19 deg true K r2| * W r2) =
          |foldedCoeff19 deg true K 1| * W 1 + ∑ r2 ∈ M19.divisors.erase 1, |foldedCoeff19 deg true K r2| * W r2 :=
        (Finset.add_sum_erase _ _ h1_mem).symm
      rw [h1, h2, hW1, mul_one]; dsimp [p0]; ring
    have hsum_deg : ∀ (W : ℕ → ℝ),
        (∑ r2 ∈ M19.divisors, if r2 ≠ 1 then |foldedCoeff19 deg true K r2| * W r2 * (degSum deg r2 : ℝ) else 0) =
          headDeg19 deg W true K := fun W => by
      unfold headDeg19
      rw [← Finset.add_sum_erase _ _ h1_mem, ← Finset.add_sum_erase _ _ h1_mem]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add, degSum_one, Nat.cast_zero, mul_zero]
      refine Finset.sum_congr rfl fun r2 hr2 => ite_eq_left (Finset.ne_of_mem_erase hr2)
    have hrew_sum :
        (∑ r2 ∈ M19.divisors, if r2 ≠ 1 then
          |foldedCoeff19 deg true K r2| *
            (K_pf * (r2.totient : ℝ) *
              (ChenSections.SharedWindows.density r2 * q0 +
               Real.sqrt (ChenSections.SharedWindows.density r2 * ChenSections.SharedWindows.correction r2) * q1) *
              (P0 + P1 * h * (degSum deg r2 : ℝ))) else 0) =
        K_pf *
          (q0 * (P0 * (∑ r2 ∈ M19.divisors, if r2 ≠ 1 then |foldedCoeff19 deg true K r2| * wSmall0 r2 else 0) +
                 P1 * h * (∑ r2 ∈ M19.divisors, if r2 ≠ 1 then |foldedCoeff19 deg true K r2| * wSmall0 r2 * (degSum deg r2 : ℝ) else 0)) +
           q1 * (P0 * (∑ r2 ∈ M19.divisors, if r2 ≠ 1 then |foldedCoeff19 deg true K r2| * wSmall1 r2 else 0) +
                 P1 * h * (∑ r2 ∈ M19.divisors, if r2 ≠ 1 then |foldedCoeff19 deg true K r2| * wSmall1 r2 * (degSum deg r2 : ℝ) else 0))) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r2 _ => ?_
      split_ifs
      · unfold wSmall0 wSmall1; ring
      · ring
    rw [hrew_sum, hsum_er wSmall0 wSmall0_one, hsum_er wSmall1 wSmall1_one,
      hsum_deg wSmall0, hsum_deg wSmall1]
  · rw [ite_eq_right hw1_nil, sub_zero, sub_zero]
    have hdrop :
        (∑ r1 ∈ d1.divisors, ∑ r2 ∈ M19.divisors,
          if r1 * r2 ≠ 1 then
            |foldedCoeff19 deg u1 k1 r2| *
              (K_pf * (((r1.totient : ℝ) / (d1.totient : ℝ)) * (r2.totient : ℝ)) *
                (ChenSections.SharedWindows.density r1 * ChenSections.SharedWindows.density r2 * q0 +
                 Real.sqrt (ChenSections.SharedWindows.density r1 * ChenSections.SharedWindows.correction r1) *
                   Real.sqrt (ChenSections.SharedWindows.density r2 * ChenSections.SharedWindows.correction r2) * q1) *
                (P0 + P1 * h * (((w1.map deg).sum : ℝ) + (degSum deg r2 : ℝ))))
          else 0) ≤
        ∑ r1 ∈ d1.divisors, ∑ r2 ∈ M19.divisors,
          |foldedCoeff19 deg u1 k1 r2| *
            (K_pf * (((r1.totient : ℝ) / (d1.totient : ℝ)) * (r2.totient : ℝ)) *
              (ChenSections.SharedWindows.density r1 * ChenSections.SharedWindows.density r2 * q0 +
               Real.sqrt (ChenSections.SharedWindows.density r1 * ChenSections.SharedWindows.correction r1) *
                 Real.sqrt (ChenSections.SharedWindows.density r2 * ChenSections.SharedWindows.correction r2) * q1) *
              (P0 + P1 * h * (((w1.map deg).sum : ℝ) + (degSum deg r2 : ℝ)))) := by
      refine Finset.sum_le_sum fun r1 hr1 => Finset.sum_le_sum fun r2 hr2 => ?_
      split_ifs
      · exact le_rfl
      · have hd1_nn := density_nonneg_of_odd (hd1_odd.of_dvd_nat (Nat.dvd_of_mem_divisors hr1))
        have hd2_nn := density_nonneg_of_odd (M19_odd.of_dvd_nat (Nat.dvd_of_mem_divisors hr2))
        positivity
    refine hdrop.trans ?_
    set S1_0 := ∑ r1 ∈ d1.divisors, ((r1.totient : ℝ) / (d1.totient : ℝ)) * ChenSections.SharedWindows.density r1
    set S1_1 := ∑ r1 ∈ d1.divisors, ((r1.totient : ℝ) / (d1.totient : ℝ)) *
      Real.sqrt (ChenSections.SharedWindows.density r1 * ChenSections.SharedWindows.correction r1)
    have hfactor :
        (∑ r1 ∈ d1.divisors, ∑ r2 ∈ M19.divisors,
          |foldedCoeff19 deg u1 k1 r2| *
            (K_pf * (((r1.totient : ℝ) / (d1.totient : ℝ)) * (r2.totient : ℝ)) *
              (ChenSections.SharedWindows.density r1 * ChenSections.SharedWindows.density r2 * q0 +
               Real.sqrt (ChenSections.SharedWindows.density r1 * ChenSections.SharedWindows.correction r1) *
                 Real.sqrt (ChenSections.SharedWindows.density r2 * ChenSections.SharedWindows.correction r2) * q1) *
              (P0 + P1 * h * (((w1.map deg).sum : ℝ) + (degSum deg r2 : ℝ))))) =
        K_pf *
          (q0 * (P0 * (S1_0 * headMass19 deg wSmall0 u1 k1) +
                 P1 * h * (S1_0 * (headDeg19 deg wSmall0 u1 k1 + ((w1.map deg).sum : ℝ) * headMass19 deg wSmall0 u1 k1))) +
           q1 * (P0 * (S1_1 * headMass19 deg wSmall1 u1 k1) +
                 P1 * h * (S1_1 * (headDeg19 deg wSmall1 u1 k1 + ((w1.map deg).sum : ℝ) * headMass19 deg wSmall1 u1 k1)))) := by
      unfold headMass19 headDeg19
      dsimp only [S1_0, S1_1]
      rw [← double_sum_factor_helper d1.divisors M19.divisors K_pf q0 q1 P0 P1 h ((w1.map deg).sum : ℝ)
        (fun r1 => ((r1.totient : ℝ) / (d1.totient : ℝ)) * ChenSections.SharedWindows.density r1)
        (fun r1 => ((r1.totient : ℝ) / (d1.totient : ℝ)) *
          Real.sqrt (ChenSections.SharedWindows.density r1 * ChenSections.SharedWindows.correction r1))
        (fun r2 => |foldedCoeff19 deg u1 k1 r2| * wSmall0 r2)
        (fun r2 => |foldedCoeff19 deg u1 k1 r2| * wSmall1 r2)
        (fun r2 => (degSum deg r2 : ℝ))]
      refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => ?_
      unfold wSmall0 wSmall1; ring
    rw [hfactor]
    have hS0_le : S1_0 ≤ wordWeight (fun _ => 1) w1 := by
      have hw1_one : wordWeight (fun _ => 1) w1 = 1 := by
        unfold wordWeight; clear hfactor hdrop htri hfold_eq
        induction w1 with
        | nil => simp
        | cons _ _ _ => simp
      rw [hw1_one]; exact hsum0 d1 hd1_sq hd1_odd
    have hS1_le : S1_1 ≤ wordWeight g_q1 w1 := by
      rw [← prod_primeFactors_eq_wordWeight hnd1 hpr1 hodd1]
      exact hsum1 d1 hd1_sq hd1_odd
    have hM0_nn : 0 ≤ headMass19 deg wSmall0 u1 k1 :=
      Finset.sum_nonneg fun r2 hr2 => mul_nonneg (abs_nonneg _) (wSmall0_nonneg (M19_odd.of_dvd_nat (Nat.dvd_of_mem_divisors hr2)))
    have hD0_nn : 0 ≤ headDeg19 deg wSmall0 u1 k1 :=
      Finset.sum_nonneg fun r2 hr2 => mul_nonneg (mul_nonneg (abs_nonneg _) (wSmall0_nonneg (M19_odd.of_dvd_nat (Nat.dvd_of_mem_divisors hr2)))) (Nat.cast_nonneg _)
    have hM1_nn : 0 ≤ headMass19 deg wSmall1 u1 k1 :=
      Finset.sum_nonneg fun r2 _ => mul_nonneg (abs_nonneg _) (wSmall1_nonneg r2)
    have hD1_nn : 0 ≤ headDeg19 deg wSmall1 u1 k1 :=
      Finset.sum_nonneg fun r2 _ => mul_nonneg (mul_nonneg (abs_nonneg _) (wSmall1_nonneg r2)) (Nat.cast_nonneg _)
    gcongr
theorem folded19_stoppedRow_nonprincipal_bound
    (deg : ℕ → ℕ) (K z : ℕ) (hz : 19 ≤ z) {h K_pf q0 q1 P0 P1 : ℝ}
    (hh : 0 ≤ h) (hK_pf : 0 ≤ K_pf) (hq0 : 0 ≤ q0) (hq1 : 0 ≤ q1) (hP0 : 0 ≤ P0) (hP1 : 0 ≤ P1)
    (hlog_all : ∀ p ∈ sievePrimes z, Real.log (p : ℝ) ≤ (deg p : ℝ) * h)
    (T : (d r : ℕ) → DirichletCharacter ℂ r → ℂ)
    (hinvar : ∀ d1 r1 r2 d2 : ℕ, d1.Coprime M19 → r1 ∣ d1 → r2 ∣ d2 → d2 ∣ M19 →
      ∀ ξ : DirichletCharacter ℂ (r1 * r2), T (d1 * d2) (r1 * r2) ξ = T (d1 * r2) (r1 * r2) ξ)
    (hprim : ∀ d1 r1 r2 : ℕ, Odd d1 → Squarefree d1 → d1.Coprime M19 →
      r1 ∣ d1 → r2 ∣ M19 → r1 * r2 ≠ 1 →
      ‖∑ ξ ∈ ChenSections.PrimitiveCharacters.primitiveFamily (r1 * r2), T (d1 * r2) (r1 * r2) ξ‖ ≤
        K_pf * ((r1 * r2).totient : ℝ) *
          (ChenSections.SharedWindows.density (r1 * r2) * q0 +
           Real.sqrt (ChenSections.SharedWindows.density (r1 * r2) * ChenSections.SharedWindows.correction (r1 * r2)) * q1) *
          (P0 + P1 * Real.log ((r1 * r2 : ℕ) : ℝ)))
    (hsum0 : ∀ d1 : ℕ, Squarefree d1 → Odd d1 →
      (∑ r1 ∈ d1.divisors, ((r1.totient : ℝ) / (d1.totient : ℝ)) * ChenSections.SharedWindows.density r1) ≤ 1)
    (hsum1 : ∀ d1 : ℕ, Squarefree d1 → Odd d1 →
      (∑ r1 ∈ d1.divisors, ((r1.totient : ℝ) / (d1.totient : ℝ)) *
        Real.sqrt (ChenSections.SharedWindows.density r1 * ChenSections.SharedWindows.correction r1)) ≤
        ∏ p ∈ d1.primeFactors, g_q1 p) :
    let R := stoppedRow (binGate deg K) true z
    let bigPs := (sievePrimes z).filter (fun p => decide (19 < p))
    let wsBig := retainedWords (binGate deg K) true bigPs []
    let p0 := |foldedCoeff19 deg true K 1|
    |∑ d ∈ R.divisors, R.coefficient d *
      (∑ r ∈ d.divisors.erase 1,
        (∑ ξ ∈ ChenSections.PrimitiveCharacters.primitiveFamily r, T d r ξ).re / (d.totient : ℝ))| ≤
      K_pf *
        (q0 * (P0 * (tailMassSum deg K (fun _ => 1) (headMass19 deg wSmall0) true [] wsBig - p0) +
               P1 * h * tailLogSum deg K (fun _ => 1) (headMass19 deg wSmall0) (headDeg19 deg wSmall0) true [] wsBig) +
         q1 * (P0 * (tailMassSum deg K g_q1 (headMass19 deg wSmall1) true [] wsBig - p0) +
               P1 * h * tailLogSum deg K g_q1 (headMass19 deg wSmall1) (headDeg19 deg wSmall1) true [] wsBig)) := by
  intro R bigPs wsBig p0
  have hnd_all := sievePrimes_nodup z
  have hpr_all : ∀ p ∈ sievePrimes z, p.Prime := fun _ hp => (mem_sievePrimes.mp hp).2
  have hodd_all : ∀ p ∈ sievePrimes z, Odd p := fun p hp =>
    (mem_sievePrimes.mp hp).2.odd_of_ne_two (by have := (mem_sievePrimes.mp hp).1.1; omega)
  have hsplit := sievePrimes_split_19 hz
  have hbig_sub : ∀ p ∈ bigPs, p ∈ sievePrimes z ∧ 19 < p := fun p hp => by
    simp only [bigPs, List.mem_filter, decide_eq_true_eq] at hp; exact hp
  have hsmall_sub : ∀ p ∈ smallPs19, p ∈ sievePrimes z := fun p hp => by
    rw [hsplit]; exact List.mem_append_right _ hp
  have hlog_M19 : ∀ p ∈ M19.primeFactors, Real.log (p : ℝ) ≤ (deg p : ℝ) * h := fun p hp => by
    have hmem : p ∈ smallPs19 := by
      have ha := word_prod_arith smallPs19_nodup smallPs19_prime
        (fun q hq => hodd_all q (hsmall_sub q hq))
      rw [smallPs19_prod] at ha
      exact List.mem_toFinset.mp (ha.2.2.2 ▸ hp)
    exact hlog_all p (hsmall_sub p hmem)
  let F_val : ℕ → ℝ := fun d =>
    ∑ r ∈ d.divisors.erase 1,
      (∑ ξ ∈ ChenSections.PrimitiveCharacters.primitiveFamily r, T d r ξ).re / (d.totient : ℝ)
  have hsum_words : (∑ d ∈ R.divisors, R.coefficient d * F_val d) =
      (wsBig.map fun w1 =>
        let u1 := parityNext true w1.length
        let k1 := K - (w1.map deg).sum
        ((smallWords19 deg u1 k1).map fun w2 =>
          (-1 : ℝ) ^ (w1.length + w2.length) * F_val (w1.prod * w2.prod)).sum).sum := by
    dsimp only [R, stoppedRow]
    rw [List.sum_toFinset _ (retained_moduli_nodup _ _ _ _ hnd_all hpr_all), List.map_map]
    have hcongr : ((retainedWords (binGate deg K) true (sievePrimes z) []).map
          ((fun d => retainedCoefficient (binGate deg K) true (sievePrimes z) d * F_val d) ∘ List.prod)).sum =
        ((retainedWords (binGate deg K) true (sievePrimes z) []).map
          (fun w => (-1 : ℝ) ^ w.length * F_val w.prod)).sum := by
      congr 1; refine List.map_congr_left fun w hw => ?_
      dsimp only [Function.comp_def]
      rw [retainedCoefficient_of_word _ _ _ w hnd_all hpr_all hw]
    rw [hcongr]
    conv_lhs => rw [hsplit]
    rw [retainedWords_append_sum deg K bigPs smallPs19 (fun w => (-1 : ℝ) ^ w.length * F_val w.prod) true []]
    congr 1; refine List.map_congr_left fun w1 _ => ?_
    simp only [List.append_nil, smallWords19]
    congr 1; refine List.map_congr_left fun w2 _ => ?_
    rw [List.length_append, List.prod_append]
  rw [hsum_words]
  let M0_w : List ℕ → ℝ := fun w =>
    wordWeight (fun _ => 1) w * headMass19 deg wSmall0 (parityNext true w.length) (K - (w.map deg).sum)
  let L0_w : List ℕ → ℝ := fun w =>
    wordWeight (fun _ => 1) w * (headDeg19 deg wSmall0 (parityNext true w.length) (K - (w.map deg).sum) +
      ((w.map deg).sum : ℝ) * headMass19 deg wSmall0 (parityNext true w.length) (K - (w.map deg).sum))
  let M1_w : List ℕ → ℝ := fun w =>
    wordWeight g_q1 w * headMass19 deg wSmall1 (parityNext true w.length) (K - (w.map deg).sum)
  let L1_w : List ℕ → ℝ := fun w =>
    wordWeight g_q1 w * (headDeg19 deg wSmall1 (parityNext true w.length) (K - (w.map deg).sum) +
      ((w.map deg).sum : ℝ) * headMass19 deg wSmall1 (parityNext true w.length) (K - (w.map deg).sum))
  let Z0_w : List ℕ → ℝ := fun w => if w = [] then p0 else 0
  have hword_bd : ∀ w1 ∈ wsBig,
      |((smallWords19 deg (parityNext true w1.length) (K - (w1.map deg).sum)).map fun w2 =>
          (-1 : ℝ) ^ (w1.length + w2.length) * F_val (w1.prod * w2.prod)).sum| ≤
      K_pf * (q0 * (P0 * (M0_w w1 - Z0_w w1) + P1 * h * L0_w w1) +
              q1 * (P0 * (M1_w w1 - Z0_w w1) + P1 * h * L1_w w1)) := by
    intro w1 hw1
    have hsub1 : w1.Sublist bigPs := retained_sublist _ _ _ [] w1 hw1
    exact folded19_single_word_bound deg K z hh hK_pf hq0 hq1 hP0 hP1 hlog_all hlog_M19 T hinvar hprim hsum0 hsum1 w1
      ((hnd_all.filter _).sublist hsub1)
      (fun p hp => hpr_all p (hbig_sub p (hsub1.subset hp)).1)
      (fun p hp => hodd_all p (hbig_sub p (hsub1.subset hp)).1)
      (fun p hp => (hbig_sub p (hsub1.subset hp)).2)
      (fun p hp => (hbig_sub p (hsub1.subset hp)).1)
  have habs_list : ∀ (L : List (List ℕ)) (f : List ℕ → ℝ), |(L.map f).sum| ≤ (L.map fun a => |f a|).sum := by
    intro L f
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (abs_add_le _ _).trans (add_le_add le_rfl ih)
  have hle_list : ∀ (L : List (List ℕ)) (f g : List ℕ → ℝ),
      (∀ a ∈ L, f a ≤ g a) → (L.map f).sum ≤ (L.map g).sum := by
    intro L f g hfg
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (hfg a List.mem_cons_self) (ih fun b hb => hfg b (List.mem_cons_of_mem _ hb))
  refine (habs_list wsBig _).trans ((hle_list wsBig _ _ hword_bd).trans_eq ?_)
  have hcnt_nil : wsBig.count [] = 1 := retainedWords_count_nil (binGate deg K) bigPs true []
  have hsum_nil : (wsBig.map Z0_w).sum = p0 := list_sum_if_nil_eq_one hcnt_nil p0
  have hlin_comb : ∀ (L : List (List ℕ)) (a b c d e : ℝ) (m0 l0 m1 l1 z0 : List ℕ → ℝ),
      (L.map fun w => a * (b * (c * (m0 w - z0 w) + d * l0 w) + e * (c * (m1 w - z0 w) + d * l1 w))).sum =
      a * (b * (c * ((L.map m0).sum - (L.map z0).sum) + d * (L.map l0).sum) +
           e * (c * ((L.map m1).sum - (L.map z0).sum) + d * (L.map l1).sum)) := fun L a b c d e m0 l0 m1 l1 z0 => by
    induction L with
    | nil => simp
    | cons x t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [hlin_comb wsBig K_pf q0 P0 (P1 * h) q1 M0_w L0_w M1_w L1_w Z0_w, hsum_nil]
  have hM0_eq : (wsBig.map M0_w).sum = tailMassSum deg K (fun _ => 1) (headMass19 deg wSmall0) true [] wsBig :=
    congrArg List.sum (List.map_congr_left fun w _ => by dsimp only [M0_w]; rw [List.append_nil])
  have hL0_eq : (wsBig.map L0_w).sum = tailLogSum deg K (fun _ => 1) (headMass19 deg wSmall0) (headDeg19 deg wSmall0) true [] wsBig :=
    congrArg List.sum (List.map_congr_left fun w _ => by dsimp only [L0_w]; rw [List.append_nil])
  have hM1_eq : (wsBig.map M1_w).sum = tailMassSum deg K g_q1 (headMass19 deg wSmall1) true [] wsBig :=
    congrArg List.sum (List.map_congr_left fun w _ => by dsimp only [M1_w]; rw [List.append_nil])
  have hL1_eq : (wsBig.map L1_w).sum = tailLogSum deg K g_q1 (headMass19 deg wSmall1) (headDeg19 deg wSmall1) true [] wsBig :=
    congrArg List.sum (List.map_congr_left fun w _ => by dsimp only [L1_w]; rw [List.append_nil])
  rw [hM0_eq, hL0_eq, hM1_eq, hL1_eq]
end SwitchedFold19Proto
namespace SwitchedPrincipalAssemblyProto
open Real Finset
open ChenSections.UpperSupportProof ChenSections.UpperMassProof ChenSections.UpperMass
open ChenMidRange ChenMidRange.OrdinaryRows
open scoped BigOperators Classical
theorem cubic_min_at_endpoints {A B t1 t t2 : ℝ} (hB : 0 ≤ B)
    (ht1 : 0 ≤ t1) (h1 : t1 ≤ t) (h2 : t ≤ t2) :
    min (t1 ^ 2 * (A - B * t1)) (t2 ^ 2 * (A - B * t2)) ≤ t ^ 2 * (A - B * t) := by
  by_cases hsign : 3 * B * t ≤ 2 * A
  · refine (min_le_left _ _).trans ?_
    have hdiff : t ^ 2 * (A - B * t) - t1 ^ 2 * (A - B * t1) =
        (t - t1) * (A * (t + t1) - B * (t ^ 2 + t * t1 + t1 ^ 2)) := by ring
    have hquad : 2 * (t ^ 2 + t * t1 + t1 ^ 2) ≤ 3 * t * (t + t1) := by
      have : 3 * t * (t + t1) - 2 * (t ^ 2 + t * t1 + t1 ^ 2) = (t - t1) * (t + 2 * t1) := by ring
      nlinarith
    have hpos : 0 ≤ A * (t + t1) - B * (t ^ 2 + t * t1 + t1 ^ 2) := by
      have h1' : 2 * B * (t ^ 2 + t * t1 + t1 ^ 2) ≤ 3 * B * t * (t + t1) := by nlinarith
      have h2' : 3 * B * t * (t + t1) ≤ 2 * A * (t + t1) := mul_le_mul_of_nonneg_right hsign (by linarith)
      linarith
    have := mul_nonneg (sub_nonneg.mpr h1) hpos
    linarith
  · refine (min_le_right _ _).trans ?_
    have hdiff : t ^ 2 * (A - B * t) - t2 ^ 2 * (A - B * t2) =
        (t2 - t) * (B * (t2 ^ 2 + t2 * t + t ^ 2) - A * (t2 + t)) := by ring
    have hquad : 3 * t * (t2 + t) ≤ 2 * (t2 ^ 2 + t2 * t + t ^ 2) := by
      have : 2 * (t2 ^ 2 + t2 * t + t ^ 2) - 3 * t * (t2 + t) = (t2 - t) * (2 * t2 + t) := by ring
      nlinarith
    have hpos : 0 ≤ B * (t2 ^ 2 + t2 * t + t ^ 2) - A * (t2 + t) := by
      have h1' : 3 * B * t * (t2 + t) ≤ 2 * B * (t2 ^ 2 + t2 * t + t ^ 2) := by nlinarith
      have h2' : 2 * A * (t2 + t) ≤ 3 * B * t * (t2 + t) :=
        mul_le_mul_of_nonneg_right (le_of_not_ge hsign) (by linarith)
      linarith
    have := mul_nonneg (sub_nonneg.mpr h2) hpos
    linarith
private theorem sum_range_diff_mul (m : ℕ) (e w : ℕ → ℝ) (he0 : e 0 = 0) :
    (∑ k ∈ Finset.range (m + 1), (e (k + 1) - e k) * w k) =
      e (m + 1) * w m - ∑ k ∈ Finset.range m, e (k + 1) * (w (k + 1) - w k) := by
  induction m with
  | zero => simp [he0]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring
theorem abel_tv_upper {m : ℕ} (hm : 1 ≤ m) {H L w : ℕ → ℝ} {E : ℝ}
    (_hE : 0 ≤ E) (h0 : H 0 = L 0)
    (herr : ∀ k, k ≤ m → |H k - L k| ≤ E) :
    (∑ k ∈ Finset.range m, (H (k + 1) - H k) * w k) ≤
      (∑ k ∈ Finset.range m, (L (k + 1) - L k) * w k) +
      E * (|w (m - 1)| + ∑ k ∈ Finset.range (m - 1), |w (k + 1) - w k|) := by
  rcases m with _ | n
  · omega
  · simp only [Nat.add_sub_cancel]
    set e : ℕ → ℝ := fun k => H k - L k
    have he0 : e 0 = 0 := sub_eq_zero.mpr h0
    have hdiff : (∑ k ∈ Finset.range (n + 1), (H (k + 1) - H k) * w k) -
        (∑ k ∈ Finset.range (n + 1), (L (k + 1) - L k) * w k) =
        ∑ k ∈ Finset.range (n + 1), (e (k + 1) - e k) * w k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by dsimp [e]; ring
    rw [sum_range_diff_mul n e w he0] at hdiff
    have h1 : |e (n + 1) * w n| ≤ E * |w n| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (herr (n + 1) le_rfl) (abs_nonneg _)
    have h2 : |∑ k ∈ Finset.range n, e (k + 1) * (w (k + 1) - w k)| ≤
        E * ∑ k ∈ Finset.range n, |w (k + 1) - w k| := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (herr (k + 1) (by have := Finset.mem_range.mp hk; omega)) (abs_nonneg _)
    have htot := (abs_sub _ _).trans (add_le_add h1 h2)
    have hle := (le_abs_self _).trans htot
    linarith
theorem profile_le_quarter_log {x n : ℕ} {b : ℝ} (hx : 1 < x) (hn0 : 0 < n) (hnx : n ≤ x)
    (hb : Real.log (x : ℝ) ≤ b) :
    ChenMidRange.profile x b n ≤ (1 / 4 : ℝ) * Real.log (x : ℝ) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast hx)
  have hb_pos : 0 < b := hlogx_pos.trans_le hb
  have hlognx_le : Real.log ((n : ℝ) / (x : ℝ)) ≤ 0 :=
    Real.log_nonpos (by positivity) ((div_le_one hxR).mpr (by exact_mod_cast hnx))
  have h1add : 1 + Real.log ((n : ℝ) / (x : ℝ)) / b ≤ 1 := by
    have : Real.log ((n : ℝ) / (x : ℝ)) / b ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlognx_le hb_pos.le
    linarith
  have hquad : (n : ℝ) / (x : ℝ) * (1 - (n : ℝ) / (x : ℝ)) ≤ 1 / 4 := by
    nlinarith [sq_nonneg ((n : ℝ) / (x : ℝ) - 1 / 2)]
  have hq_nn : 0 ≤ (n : ℝ) / (x : ℝ) * (1 - (n : ℝ) / (x : ℝ)) := by
    have hle1 : (n : ℝ) / (x : ℝ) ≤ 1 := (div_le_one hxR).mpr (by exact_mod_cast hnx)
    have hnn : 0 ≤ (n : ℝ) / (x : ℝ) := by positivity
    nlinarith
  unfold ChenMidRange.profile
  rw [ite_eq_left (by omega : n ≤ x)]
  have hfac : Real.log (x : ℝ) * (1 + Real.log ((n : ℝ) / (x : ℝ)) / b) ≤ Real.log (x : ℝ) := by
    have := mul_le_mul_of_nonneg_left h1add hlogx_pos.le
    linarith
  have h1 : (n : ℝ) / (x : ℝ) * (1 - (n : ℝ) / (x : ℝ)) *
      (Real.log (x : ℝ) * (1 + Real.log ((n : ℝ) / (x : ℝ)) / b)) ≤
      (n : ℝ) / (x : ℝ) * (1 - (n : ℝ) / (x : ℝ)) * Real.log (x : ℝ) :=
    mul_le_mul_of_nonneg_left hfac hq_nn
  have h2 : (n : ℝ) / (x : ℝ) * (1 - (n : ℝ) / (x : ℝ)) * Real.log (x : ℝ) ≤
      (1 / 4 : ℝ) * Real.log (x : ℝ) :=
    mul_le_mul_of_nonneg_right hquad hlogx_pos.le
  exact h1.trans h2
theorem sum_inv_sq_Ioc_le {M N : ℕ} (hM : 1 ≤ M) :
    (∑ m ∈ Finset.Ioc M N, (1 : ℝ) / (m : ℝ) ^ 2) ≤ 1 / (M : ℝ) := by
  by_cases hMN : M ≤ N
  · have hle : ∀ m ∈ Finset.Ioc M N,
        (1 : ℝ) / (m : ℝ) ^ 2 ≤ (1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ) := fun m hm => by
      have hm1 : M < m := (Finset.mem_Ioc.mp hm).1
      have hmp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hm1p : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
      have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hsub] at hm1p ⊢
      have hdiff : (1 : ℝ) / ((m : ℝ) - 1) - (1 : ℝ) / (m : ℝ) = (1 : ℝ) / (((m : ℝ) - 1) * (m : ℝ)) := by
        field_simp [hm1p.ne', hmp.ne']; ring
      rw [hdiff]
      exact one_div_le_one_div_of_le (mul_pos hm1p hmp) (by nlinarith)
    refine (Finset.sum_le_sum hle).trans ?_
    have htele : ∀ K : ℕ, M ≤ K →
        (∑ m ∈ Finset.Ioc M K, ((1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ))) =
          1 / (M : ℝ) - 1 / (K : ℝ) := by
      intro K hMK
      induction K, hMK using Nat.le_induction with
      | base => simp
      | succ k hMk ih =>
        have hIoc : Finset.Ioc M (k + 1) = insert (k + 1) (Finset.Ioc M k) := by
          ext a; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hnot : k + 1 ∉ Finset.Ioc M k := by simp
        rw [hIoc, Finset.sum_insert hnot, ih, Nat.add_sub_cancel]
        ring
    rw [htele N hMN]
    have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith
  · have hemp : Finset.Ioc M N = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]; positivity
theorem repeat_prime_triple_sum_le {x y : ℕ} {b : ℝ} (hx : 1 < x) (hy : 2 ≤ y)
    (hb : Real.log (x : ℝ) ≤ b) :
    (∑ r ∈ (Finset.Ioc y x).filter Nat.Prime,
      ∑ s ∈ (Finset.Icc 2 (x / r ^ 2)).filter Nat.Prime,
        ChenMidRange.profile x b (r * r * s)) ≤
      (1 / 4 : ℝ) * (x : ℝ) * Real.log (x : ℝ) / (y : ℝ) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast hx)
  have hinner : ∀ r ∈ (Finset.Ioc y x).filter Nat.Prime,
      (∑ s ∈ (Finset.Icc 2 (x / r ^ 2)).filter Nat.Prime, ChenMidRange.profile x b (r * r * s)) ≤
        (1 / 4 : ℝ) * (x : ℝ) * Real.log (x : ℝ) * ((1 : ℝ) / (r : ℝ) ^ 2) := fun r hr => by
    have hr_pr : r.Prime := (Finset.mem_filter.mp hr).2
    have hpt : ∀ s ∈ (Finset.Icc 2 (x / r ^ 2)).filter Nat.Prime,
        ChenMidRange.profile x b (r * r * s) ≤ (1 / 4 : ℝ) * Real.log (x : ℝ) := fun s hs => by
      have hs_mem := Finset.mem_filter.mp hs
      have hs_le : s ≤ x / r ^ 2 := (Finset.mem_Icc.mp hs_mem.1).2
      have hprod_le : r * r * s ≤ x := by
        rw [← sq]; exact (Nat.mul_le_mul_left (r ^ 2) hs_le).trans (Nat.mul_div_le x (r ^ 2))
      exact profile_le_quarter_log hx (Nat.mul_pos (Nat.mul_pos hr_pr.pos hr_pr.pos) hs_mem.2.pos) hprod_le hb
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (((Finset.Icc 2 (x / r ^ 2)).filter Nat.Prime).card : ℝ) ≤ (x : ℝ) / (r : ℝ) ^ 2 := by
      have h1 : ((Finset.Icc 2 (x / r ^ 2)).filter Nat.Prime).card ≤ x / r ^ 2 := by
        have hs1 := Finset.card_filter_le (Finset.Icc 2 (x / r ^ 2)) Nat.Prime
        rw [Nat.card_Icc] at hs1
        generalize x / r ^ 2 = m at hs1 ⊢
        omega
      have h2 : ((x / r ^ 2 : ℕ) : ℝ) ≤ (x : ℝ) / (r : ℝ) ^ 2 := by
        rw [le_div_iff₀ (pow_pos (by exact_mod_cast hr_pr.pos : (0 : ℝ) < r) 2)]
        exact_mod_cast Nat.div_mul_le_self x (r ^ 2)
      exact (by exact_mod_cast h1 : _ ≤ ((x / r ^ 2 : ℕ) : ℝ)).trans h2
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
  refine (Finset.sum_le_sum hinner).trans ?_
  rw [← Finset.mul_sum]
  have hsub : (∑ r ∈ (Finset.Ioc y x).filter Nat.Prime, (1 : ℝ) / (r : ℝ) ^ 2) ≤
      ∑ r ∈ Finset.Ioc y x, (1 : ℝ) / (r : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  have htail := sum_inv_sq_Ioc_le (M := y) (N := x) (by omega)
  refine (mul_le_mul_of_nonneg_left (hsub.trans htail) (by positivity)).trans_eq (by ring)
noncomputable def dropFac (z_cut q : ℕ) : ℝ :=
  if q ≤ z_cut then ((q : ℝ) - 1) / ((q : ℝ) - 2) else 1
theorem dropFac_nonneg {z_cut q : ℕ} (hq3 : 3 ≤ q) : 0 ≤ dropFac z_cut q := by
  unfold dropFac; split_ifs
  · have : (3 : ℝ) ≤ q := by exact_mod_cast hq3
    exact div_nonneg (by linarith) (by linarith)
  · norm_num
theorem dropFac_le_removal {z_cut z q : ℕ} (hz : 3 ≤ z) (hq : z < q) :
    dropFac z_cut q ≤ ((z : ℝ) - 1) / ((z : ℝ) - 2) := by
  have hzR : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hqR : (z : ℝ) < (q : ℝ) := by exact_mod_cast hq
  unfold dropFac; split_ifs
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · rw [one_le_div (by linarith)]; linarith
noncomputable def trapW (lo a b hi v : ℝ) : ℝ :=
  if v ≤ lo then 0
  else if v ≤ a then (v - lo) / (a - lo)
  else if v ≤ b then 1
  else if v ≤ hi then (hi - v) / (hi - b)
  else 0
theorem trapW_nonneg' {lo a b hi : ℝ} (h1 : lo < a) (_h2 : a ≤ b) (h3 : b < hi) (v : ℝ) :
    0 ≤ trapW lo a b hi v := by
  unfold trapW; split_ifs
  · exact le_rfl
  · exact div_nonneg (by linarith) (by linarith)
  · norm_num
  · exact div_nonneg (by linarith) (by linarith)
  · exact le_rfl
theorem trapW_le_one' {lo a b hi : ℝ} (h1 : lo < a) (_h2 : a ≤ b) (h3 : b < hi) (v : ℝ) :
    trapW lo a b hi v ≤ 1 := by
  unfold trapW; split_ifs
  · norm_num
  · exact (div_le_one (by linarith)).mpr (by linarith)
  · exact le_rfl
  · exact (div_le_one (by linarith)).mpr (by linarith)
  · norm_num
theorem trapW_eq_zero_of_le' {lo a b hi v : ℝ} (hv : v ≤ lo) : trapW lo a b hi v = 0 := by
  unfold trapW; rw [ite_eq_left hv]
private theorem trapW_eq_one_of_mem' {lo a b hi v : ℝ} (h1 : lo < a) (_h2 : a ≤ b) (_h3 : b < hi)
    (hv1 : a ≤ v) (hv2 : v ≤ b) : trapW lo a b hi v = 1 := by
  unfold trapW
  have hc1 : ¬ v ≤ lo := by linarith
  rw [ite_eq_right hc1]
  by_cases hc2 : v ≤ a
  · have heq : v = a := le_antisymm hc2 hv1
    subst heq; rw [ite_eq_left le_rfl]; exact div_self (by linarith)
  · rw [ite_eq_right hc2, ite_eq_left hv2]
private theorem pair_comp_le {yl Delta M W large U v2 v3 : ℝ}
    (hD : 0 < Delta) (hW : 0 < W) (_hU : 0 < U)
    (h1 : yl ≤ M) (_h2 : M + W ≤ large)
    (hv23 : v2 < v3) (hy2 : yl ≤ v2) (hsum : v2 + v3 ≤ 2 * M) (hhi3 : v3 ≤ large) :
    let phi := trapW (yl - Delta) yl M (M + W)
    let psi := trapW M (M + W) large (large + U)
    (1 / 4 : ℝ) * (phi v2 * phi v3 + phi v3 * phi v2) +
    (1 / 2 : ℝ) * (phi v2 * psi v3 + phi v3 * psi v2) = 1 / 2 := by
  intro phi psi
  have hv2M : v2 ≤ M := by linarith
  have hphi2 : phi v2 = 1 := trapW_eq_one_of_mem' (by linarith) h1 (by linarith) hy2 hv2M
  have hpsi2 : psi v2 = 0 := trapW_eq_zero_of_le' hv2M
  have hcomp3 : phi v3 + psi v3 = 1 := by
    by_cases hvm : v3 ≤ M
    · dsimp only [phi, psi]
      rw [trapW_eq_one_of_mem' (by linarith) h1 (by linarith) (by linarith) hvm,
        trapW_eq_zero_of_le' hvm, add_zero]
    · have hvm' : M < v3 := lt_of_not_ge hvm
      by_cases hvW : v3 ≤ M + W
      · unfold phi psi trapW
        have c1 : ¬ v3 ≤ yl - Delta := by linarith
        have c2 : ¬ v3 ≤ yl := by linarith
        rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right hvm, ite_eq_left hvW,
          ite_eq_right hvm, ite_eq_left hvW]
        field_simp [hW.ne']; ring
      · unfold phi psi trapW
        have c1 : ¬ v3 ≤ yl - Delta := by linarith
        have c2 : ¬ v3 ≤ yl := by linarith
        rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right hvm, ite_eq_right hvW,
          ite_eq_right hvm, ite_eq_right hvW, ite_eq_left hhi3, zero_add]
  rw [hphi2, hpsi2]; linarith
theorem profile_zero_of_gt {x n : ℕ} {b : ℝ} (hgt : x < n) :
    ChenMidRange.profile x b n = 0 := by
  unfold ChenMidRange.profile; rw [ite_eq_right (not_le.mpr hgt)]
private theorem triple_sum_unordered_pair {S : Finset ℕ} (F : ℕ → ℕ → ℝ) :
    (∑ a ∈ S, ∑ b ∈ S, if a ≠ b then F a b else 0) =
      ∑ a ∈ S, ∑ b ∈ S, if a < b then (F a b + F b a) else 0 := by
  have hsplit : ∀ a ∈ S, ∀ b ∈ S,
      (if a ≠ b then F a b else 0) = (if a < b then F a b else 0) + (if b < a then F a b else 0) :=
    fun a _ b _ => by
      by_cases h1 : a < b
      · rw [ite_eq_left h1.ne, ite_eq_left h1, ite_eq_right (not_lt.mpr h1.le), add_zero]
      · by_cases h2 : b < a
        · rw [ite_eq_left h2.ne', ite_eq_right h1, ite_eq_left h2, zero_add]
        · have heq : a = b := by omega
          subst heq; simp
  calc
    (∑ a ∈ S, ∑ b ∈ S, if a ≠ b then F a b else 0)
        = (∑ a ∈ S, ∑ b ∈ S, if a < b then F a b else 0) +
          (∑ a ∈ S, ∑ b ∈ S, if b < a then F a b else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun b hb => hsplit a ha b hb
    _ = (∑ a ∈ S, ∑ b ∈ S, if a < b then F a b else 0) +
        (∑ a ∈ S, ∑ b ∈ S, if a < b then F b a else 0) := by
          congr 1; rw [Finset.sum_comm]
    _ = ∑ a ∈ S, ∑ b ∈ S, if a < b then (F a b + F b a) else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
theorem medPair_principal_collapse {x y : ℕ} {b yl Delta W_cap U ql : ℝ}
    (hx : 1 < x) (hb : Real.log (x : ℝ) ≤ b) (hy2 : 2 ≤ y)
    (hyl_lo : Real.log (y : ℝ) ≤ yl) (hyl_hi : yl ≤ Real.log ((y + 1 : ℕ) : ℝ))
    (hD : 0 < Delta) (hW : 0 < W_cap) (hU : 0 < U)
    (hM : yl < (b - ql) / 2)
    (Qset : Finset ℕ) (hQ : ∀ q ∈ Qset, q.Prime ∧ ql < Real.log (q : ℝ))
    (wt : ℕ → ℝ) (hwt : ∀ q ∈ Qset, 0 ≤ wt q) :
    let M := (b - ql) / 2
    let large := b - ql - yl
    let W := min W_cap ((M - yl) / 2)
    let phi := trapW (yl - Delta) yl M (M + W)
    let psi := trapW M (M + W) large (large + U)
    let P2 := (Finset.Icc 2 ⌊Real.exp (M + W)⌋₊).filter Nat.Prime
    let P3 := (Finset.Icc 2 ⌊Real.exp (large + U)⌋₊).filter Nat.Prime
    let Strip := (Finset.Icc (2 : ℕ) ⌊Real.exp yl⌋₊).filter fun p : ℕ =>
      p.Prime ∧ yl - Delta < Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ yl
    (1 / 4 : ℝ) * (∑ q ∈ Qset, ∑ p2 ∈ P2, ∑ p3 ∈ P2,
        wt q * phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) +
    (1 / 2 : ℝ) * (∑ q ∈ Qset, ∑ p2 ∈ P2, ∑ p3 ∈ P3,
        wt q * phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) ≤
      (1 / 2 : ℝ) * (∑ q ∈ Qset, wt q *
        ∑ p2 ∈ (Finset.Ioc y x).filter Nat.Prime,
          ∑ p3 ∈ (Finset.Ioc p2 (x / (q * p2))).filter Nat.Prime, ChenMidRange.profile x b (q * p2 * p3)) +
      (1 : ℝ) * (∑ q ∈ Qset, wt q *
        ∑ p2 ∈ Strip, ∑ p3 ∈ (Finset.Icc 2 (x / (q * p2))).filter Nat.Prime, ChenMidRange.profile x b (q * p2 * p3)) +
      (3 / 4 : ℝ) * (∑ q ∈ Qset, wt q *
        ∑ r ∈ (Finset.Ioc y x).filter Nat.Prime, ChenMidRange.profile x b (q * r * r)) := by
  intro M large W phi psi P2 P3 Strip
  have hWpos : 0 < W := lt_min hW (by dsimp [M] at hM ⊢; linarith)
  have hWle : W ≤ (M - yl) / 2 := min_le_right _ _
  have hMW_le : M + W ≤ large := by dsimp [M, large] at hWle hM ⊢; linarith
  have hP2_sub_P3 : P2 ⊆ P3 := by
    intro p hp; simp only [P2, P3, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono (Real.exp_le_exp.mpr (by linarith)))⟩, hp.2⟩
  have hpull : ∀ (c : ℝ) (f : ℕ → ℝ), c * (∑ q ∈ Qset, f q) = ∑ q ∈ Qset, c * f q :=
    fun c f => Finset.mul_sum _ _ _
  simp only [hpull, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q hq => ?_
  have hq_pr := (hQ q hq).1
  have hq_ql := (hQ q hq).2
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pr.pos
  have hwt_q : 0 ≤ wt q := hwt q hq
  have hL_pull :
      (1 / 4 : ℝ) * (∑ p2 ∈ P2, ∑ p3 ∈ P2, wt q * phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) +
      (1 / 2 : ℝ) * (∑ p2 ∈ P2, ∑ p3 ∈ P3, wt q * phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) =
      wt q * ((1 / 4 : ℝ) * (∑ p2 ∈ P2, ∑ p3 ∈ P2, phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) +
              (1 / 2 : ℝ) * (∑ p2 ∈ P2, ∑ p3 ∈ P3, phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3))) := by
    have h1 : ∀ S1 S2 : Finset ℕ, ∀ f : ℕ → ℕ → ℝ,
        (∑ a ∈ S1, ∑ b ∈ S2, wt q * f a b) = wt q * ∑ a ∈ S1, ∑ b ∈ S2, f a b := fun S1 S2 f => by
      simp_rw [Finset.mul_sum]
    have ha : (∑ p2 ∈ P2, ∑ p3 ∈ P2, wt q * phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) =
        wt q * ∑ p2 ∈ P2, ∑ p3 ∈ P2, phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3) := by
      rw [← h1]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hb' : (∑ p2 ∈ P2, ∑ p3 ∈ P3, wt q * phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) =
        wt q * ∑ p2 ∈ P2, ∑ p3 ∈ P3, phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3) := by
      rw [← h1]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [ha, hb']; ring
  have hR_pull :
      (1 / 2 : ℝ) * (wt q * ∑ p2 ∈ (Finset.Ioc y x).filter Nat.Prime,
          ∑ p3 ∈ (Finset.Ioc p2 (x / (q * p2))).filter Nat.Prime, ChenMidRange.profile x b (q * p2 * p3)) +
      (1 : ℝ) * (wt q * ∑ p2 ∈ Strip, ∑ p3 ∈ (Finset.Icc 2 (x / (q * p2))).filter Nat.Prime, ChenMidRange.profile x b (q * p2 * p3)) +
      (3 / 4 : ℝ) * (wt q * ∑ r ∈ (Finset.Ioc y x).filter Nat.Prime, ChenMidRange.profile x b (q * r * r)) =
      wt q * ((1 / 2 : ℝ) * (∑ p2 ∈ (Finset.Ioc y x).filter Nat.Prime,
          ∑ p3 ∈ (Finset.Ioc p2 (x / (q * p2))).filter Nat.Prime, ChenMidRange.profile x b (q * p2 * p3)) +
        (1 : ℝ) * (∑ p2 ∈ Strip, ∑ p3 ∈ (Finset.Icc 2 (x / (q * p2))).filter Nat.Prime, ChenMidRange.profile x b (q * p2 * p3)) +
        (3 / 4 : ℝ) * (∑ r ∈ (Finset.Ioc y x).filter Nat.Prime, ChenMidRange.profile x b (q * r * r))) := by ring
  rw [hL_pull, hR_pull]
  refine mul_le_mul_of_nonneg_left ?_ hwt_q
  have hphi_zero_outside : ∀ p ∈ P3, p ∉ P2 → phi (Real.log (p : ℝ)) = 0 := fun p hp hnot => by
    have hmem := Finset.mem_filter.mp hp
    have hgt : ⌊Real.exp (M + W)⌋₊ < p := by
      by_contra hle
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmem.1).1, by omega⟩, hmem.2⟩)
    have hgtR : Real.exp (M + W) < (p : ℝ) := (Nat.floor_lt (Real.exp_pos _).le).mp hgt
    have hlog_gt : M + W < Real.log (p : ℝ) := (Real.lt_log_iff_exp_lt (by exact_mod_cast hmem.2.pos)).mpr hgtR
    unfold phi trapW
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
  have hterm_nn : ∀ p2 ∈ P3, ∀ p3 ∈ P3, 0 ≤ ChenMidRange.profile x b (q * p2 * p3) := fun p2 hp2 p3 hp3 =>
    ChenMidRange.SwitchedRows.profile_nonneg hx (Nat.mul_pos (Nat.mul_pos hq_pr.pos (Finset.mem_filter.mp hp2).2.pos)
      (Finset.mem_filter.mp hp3).2.pos) hb
  have hphi_nn : ∀ v, 0 ≤ phi v := trapW_nonneg' (by linarith) hM.le (by linarith)
  have hphi_le1 : ∀ v, phi v ≤ 1 := trapW_le_one' (by linarith) hM.le (by linarith)
  have hpsi_nn : ∀ v, 0 ≤ psi v := trapW_nonneg' (by linarith) hMW_le (by linarith)
  have hpsi_le1 : ∀ v, psi v ≤ 1 := trapW_le_one' (by linarith) hMW_le (by linarith)
  have hext1 : (∑ p2 ∈ P2, ∑ p3 ∈ P2, phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) =
      ∑ p2 ∈ P3, ∑ p3 ∈ P3, phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3) := by
    rw [Finset.sum_subset hP2_sub_P3 fun p2 hp2 hnot => by
      refine Finset.sum_eq_zero fun p3 _ => by rw [hphi_zero_outside p2 hp2 hnot, zero_mul, zero_mul]]
    refine Finset.sum_congr rfl fun p2 _ =>
      Finset.sum_subset hP2_sub_P3 fun p3 hp3 hnot => by rw [hphi_zero_outside p3 hp3 hnot, mul_zero, zero_mul]
  have hext2 : (∑ p2 ∈ P2, ∑ p3 ∈ P3, phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) =
      ∑ p2 ∈ P3, ∑ p3 ∈ P3, phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3) :=
    Finset.sum_subset hP2_sub_P3 fun p2 hp2 hnot =>
      Finset.sum_eq_zero fun p3 _ => by rw [hphi_zero_outside p2 hp2 hnot, zero_mul, zero_mul]
  rw [hext1, hext2]
  let P3_lo := P3.filter (fun p => p ≤ y)
  let P3_hi := P3.filter (fun p => y < p)
  have hpart : ∀ f : ℕ → ℝ, (∑ p ∈ P3, f p) = (∑ p ∈ P3_lo, f p) + (∑ p ∈ P3_hi, f p) := fun f => by
    have h := (Finset.sum_filter_add_sum_filter_not P3 (fun p => p ≤ y) f).symm
    rw [h]; congr 1; congr 1; ext p; simp only [P3_hi, Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  have hlo_strip : ∀ p ∈ P3_lo, phi (Real.log (p : ℝ)) ≠ 0 → p ∈ Strip := fun p hp hne => by
    have hm := Finset.mem_filter.mp hp
    have hpr := (Finset.mem_filter.mp hm.1).2
    have hp_le_y : p ≤ y := hm.2
    have hlog_le : Real.log (p : ℝ) ≤ yl :=
      (Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hp_le_y)).trans hyl_lo
    have hlog_gt : yl - Delta < Real.log (p : ℝ) := by
      by_contra hle; exact hne (trapW_eq_zero_of_le' (not_lt.mp hle))
    have hp_fl : p ≤ ⌊Real.exp yl⌋₊ := Nat.le_floor ((Real.log_le_iff_le_exp (by exact_mod_cast hpr.pos)).mp hlog_le)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, hp_fl⟩, hpr, hlog_gt, hlog_le⟩
  have hlo_psi0 : ∀ p ∈ P3_lo, psi (Real.log (p : ℝ)) = 0 := fun p hp => by
    have hm := Finset.mem_filter.mp hp
    have hpr := (Finset.mem_filter.mp hm.1).2
    have hlog_le : Real.log (p : ℝ) ≤ yl :=
      (Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hm.2)).trans hyl_lo
    exact trapW_eq_zero_of_le' (by linarith)
  have hstrip_inner : ∀ p2 ∈ P3_lo,
      (∑ p3 ∈ P3, phi (Real.log (p2 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) ≤
        if p2 ∈ Strip then ∑ p3 ∈ (Finset.Icc 2 (x / (q * p2))).filter Nat.Prime, ChenMidRange.profile x b (q * p2 * p3) else 0 :=
    fun p2 hp2 => by
      by_cases hne : phi (Real.log (p2 : ℝ)) = 0
      · rw [hne]; simp only [zero_mul, Finset.sum_const_zero]
        split_ifs
        · exact Finset.sum_nonneg fun p3 hp3 =>
            ChenMidRange.SwitchedRows.profile_nonneg hx
              (Nat.mul_pos (Nat.mul_pos hq_pr.pos (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2.pos)
                (Finset.mem_filter.mp hp3).2.pos) hb
        · exact le_rfl
      · rw [ite_eq_left (hlo_strip p2 hp2 hne)]
        have hdrop_phi : (∑ p3 ∈ P3, phi (Real.log (p2 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) ≤
            ∑ p3 ∈ P3, ChenMidRange.profile x b (q * p2 * p3) :=
          Finset.sum_le_sum fun p3 hp3 =>
            (mul_le_mul_of_nonneg_right (hphi_le1 _) (hterm_nn p2 (Finset.mem_filter.mp hp2).1 p3 hp3)).trans_eq (one_mul _)
        refine hdrop_phi.trans ?_
        have hfilt : (∑ p3 ∈ P3, ChenMidRange.profile x b (q * p2 * p3)) =
            ∑ p3 ∈ P3.filter (fun p3 => q * p2 * p3 ≤ x), ChenMidRange.profile x b (q * p2 * p3) := by
          conv_rhs => rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p3 _ => ?_
          split_ifs with hle
          · rfl
          · exact profile_zero_of_gt (not_le.mp hle)
        rw [hfilt]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p3 hp3 _ =>
          ChenMidRange.SwitchedRows.profile_nonneg hx
            (Nat.mul_pos (Nat.mul_pos hq_pr.pos (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2.pos)
              (Finset.mem_filter.mp hp3).2.pos) hb
        intro p3 hp3
        have hm := Finset.mem_filter.mp hp3
        have hpr3 := (Finset.mem_filter.mp hm.1).2
        have hp2_pos := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2.pos
        have hle_div : p3 ≤ x / (q * p2) :=
          (Nat.le_div_iff_mul_le (Nat.mul_pos hq_pr.pos hp2_pos)).mpr (by linarith [hm.2])
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr3.two_le, hle_div⟩, hpr3⟩
  have h1_split :
      (∑ p2 ∈ P3, ∑ p3 ∈ P3, phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) ≤
      2 * (∑ p2 ∈ Strip, ∑ p3 ∈ (Finset.Icc 2 (x / (q * p2))).filter Nat.Prime, ChenMidRange.profile x b (q * p2 * p3)) +
      (∑ p2 ∈ P3_hi, ∑ p3 ∈ P3_hi, phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) := by
    rw [hpart]
    have hhi_split : (∑ p2 ∈ P3_hi, ∑ p3 ∈ P3, phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) =
        (∑ p2 ∈ P3_hi, ∑ p3 ∈ P3_lo, phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) +
        (∑ p2 ∈ P3_hi, ∑ p3 ∈ P3_hi, phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p2 _ => hpart _
    rw [hhi_split]
    have hA : (∑ p2 ∈ P3_lo, ∑ p3 ∈ P3, phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) ≤
        ∑ p2 ∈ Strip, ∑ p3 ∈ (Finset.Icc 2 (x / (q * p2))).filter Nat.Prime, ChenMidRange.profile x b (q * p2 * p3) := by
      have h1 : (∑ p2 ∈ P3_lo, ∑ p3 ∈ P3, phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) ≤
          ∑ p2 ∈ P3_lo, if p2 ∈ Strip then ∑ p3 ∈ (Finset.Icc 2 (x / (q * p2))).filter Nat.Prime, ChenMidRange.profile x b (q * p2 * p3) else 0 :=
        Finset.sum_le_sum fun p2 hp2 => (Finset.sum_le_sum fun p3 hp3 => by
          have hnn := mul_nonneg (hphi_nn (Real.log (p2 : ℝ))) (hterm_nn p2 (Finset.mem_filter.mp hp2).1 p3 hp3)
          calc phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)
              = phi (Real.log (p3 : ℝ)) * (phi (Real.log (p2 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) := by ring
            _ ≤ 1 * (phi (Real.log (p2 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) :=
                mul_le_mul_of_nonneg_right (hphi_le1 _) hnn
            _ = _ := one_mul _).trans (hstrip_inner p2 hp2)
      refine h1.trans ?_
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.mp hp).2) fun p2 hp2 _ =>
        Finset.sum_nonneg fun p3 hp3 => ChenMidRange.SwitchedRows.profile_nonneg hx
          (Nat.mul_pos (Nat.mul_pos hq_pr.pos (Finset.mem_filter.mp hp2).2.1.pos) (Finset.mem_filter.mp hp3).2.pos) hb
    have hB : (∑ p2 ∈ P3_hi, ∑ p3 ∈ P3_lo, phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) ≤
        ∑ p2 ∈ Strip, ∑ p3 ∈ (Finset.Icc 2 (x / (q * p2))).filter Nat.Prime, ChenMidRange.profile x b (q * p2 * p3) := by
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum fun p3 hp3 => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ P3)
        fun p2 hp2 _ => mul_nonneg (mul_nonneg (hphi_nn _) (hphi_nn _)) (hterm_nn p2 hp2 p3 (Finset.mem_filter.mp hp3).1)).trans ?_
      have hsym : (∑ p3 ∈ P3_lo, ∑ p2 ∈ P3, phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) =
          ∑ p3 ∈ P3_lo, ∑ p2 ∈ P3, phi (Real.log (p3 : ℝ)) * phi (Real.log (p2 : ℝ)) * ChenMidRange.profile x b (q * p3 * p2) :=
        Finset.sum_congr rfl fun p3 _ => Finset.sum_congr rfl fun p2 _ => by
          rw [show q * p2 * p3 = q * p3 * p2 by ring]; ring
      rw [hsym]; exact hA
    linarith
  have h2_split :
      (∑ p2 ∈ P3, ∑ p3 ∈ P3, phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) ≤
      (∑ p2 ∈ Strip, ∑ p3 ∈ (Finset.Icc 2 (x / (q * p2))).filter Nat.Prime, ChenMidRange.profile x b (q * p2 * p3)) +
      (∑ p2 ∈ P3_hi, ∑ p3 ∈ P3_hi, phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) := by
    rw [hpart]
    have hhi_split : (∑ p2 ∈ P3_hi, ∑ p3 ∈ P3, phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) =
        (∑ p2 ∈ P3_hi, ∑ p3 ∈ P3_hi, phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) := by
      refine Finset.sum_congr rfl fun p2 _ => ?_
      rw [hpart]
      have hz : (∑ p3 ∈ P3_lo, phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) = 0 :=
        Finset.sum_eq_zero fun p3 hp3 => by rw [hlo_psi0 p3 hp3, mul_zero, zero_mul]
      rw [hz, zero_add]
    rw [hhi_split]
    have hA2 : (∑ p2 ∈ P3_lo, ∑ p3 ∈ P3, phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) ≤
        ∑ p2 ∈ Strip, ∑ p3 ∈ (Finset.Icc 2 (x / (q * p2))).filter Nat.Prime, ChenMidRange.profile x b (q * p2 * p3) := by
      have h1 : (∑ p2 ∈ P3_lo, ∑ p3 ∈ P3, phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) ≤
          ∑ p2 ∈ P3_lo, if p2 ∈ Strip then ∑ p3 ∈ (Finset.Icc 2 (x / (q * p2))).filter Nat.Prime, ChenMidRange.profile x b (q * p2 * p3) else 0 :=
        Finset.sum_le_sum fun p2 hp2 => (Finset.sum_le_sum fun p3 hp3 => by
          have hnn := mul_nonneg (hphi_nn (Real.log (p2 : ℝ))) (hterm_nn p2 (Finset.mem_filter.mp hp2).1 p3 hp3)
          calc phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)
              = psi (Real.log (p3 : ℝ)) * (phi (Real.log (p2 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) := by ring
            _ ≤ 1 * (phi (Real.log (p2 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) :=
                mul_le_mul_of_nonneg_right (hpsi_le1 _) hnn
            _ = _ := one_mul _).trans (hstrip_inner p2 hp2)
      refine h1.trans ?_
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.mp hp).2) fun p2 hp2 _ =>
        Finset.sum_nonneg fun p3 hp3 => ChenMidRange.SwitchedRows.profile_nonneg hx
          (Nat.mul_pos (Nat.mul_pos hq_pr.pos (Finset.mem_filter.mp hp2).2.1.pos) (Finset.mem_filter.mp hp3).2.pos) hb
    linarith
  have hcore_hi :
      (1 / 4 : ℝ) * (∑ p2 ∈ P3_hi, ∑ p3 ∈ P3_hi, phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) +
      (1 / 2 : ℝ) * (∑ p2 ∈ P3_hi, ∑ p3 ∈ P3_hi, phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) ≤
      (1 / 2 : ℝ) * (∑ p2 ∈ (Finset.Ioc y x).filter Nat.Prime,
        ∑ p3 ∈ (Finset.Ioc p2 (x / (q * p2))).filter Nat.Prime, ChenMidRange.profile x b (q * p2 * p3)) +
      (3 / 4 : ℝ) * (∑ r ∈ (Finset.Ioc y x).filter Nat.Prime, ChenMidRange.profile x b (q * r * r)) := by
    let F_comb : ℕ → ℕ → ℝ := fun p2 p3 =>
      ((1 / 4 : ℝ) * (phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ))) +
       (1 / 2 : ℝ) * (phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)))) * ChenMidRange.profile x b (q * p2 * p3)
    have hcomb_eq :
        (1 / 4 : ℝ) * (∑ p2 ∈ P3_hi, ∑ p3 ∈ P3_hi, phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) +
        (1 / 2 : ℝ) * (∑ p2 ∈ P3_hi, ∑ p3 ∈ P3_hi, phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)) =
        (∑ p2 ∈ P3_hi, ∑ p3 ∈ P3_hi, if p2 ≠ p3 then F_comb p2 p3 else 0) +
        (∑ r ∈ P3_hi, F_comb r r) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      have hdiag : ∀ p2 ∈ P3_hi,
          (∑ p3 ∈ P3_hi, (if p2 ≠ p3 then F_comb p2 p3 else 0)) + F_comb p2 p2 =
          ∑ p3 ∈ P3_hi, F_comb p2 p3 := fun p2 hp2 => by
        rw [← Finset.sum_erase_add P3_hi (F_comb p2) hp2]; congr 1
        rw [← Finset.sum_filter]; congr 1; ext p3
        simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      refine Finset.sum_congr rfl fun p2 hp2 => ?_
      rw [hdiag p2 hp2]; refine Finset.sum_congr rfl fun p3 _ => by dsimp [F_comb]; ring
    rw [hcomb_eq, triple_sum_unordered_pair]
    refine add_le_add ?_ ?_
    ·
      have hoff : ∀ p2 ∈ P3_hi, ∀ p3 ∈ P3_hi,
          (if p2 < p3 then F_comb p2 p3 + F_comb p3 p2 else 0) ≤
          if p2 < p3 ∧ q * p2 * p3 ≤ x then (1 / 2 : ℝ) * ChenMidRange.profile x b (q * p2 * p3) else 0 :=
        fun p2 hp2 p3 hp3 => by
          by_cases h23 : p2 < p3
          · rw [ite_eq_left h23]
            by_cases hle : q * p2 * p3 ≤ x
            · rw [ite_eq_left ⟨h23, hle⟩]
              have hpr2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2
              have hpr3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp3).1).2
              have hy_lt2 : y < p2 := (Finset.mem_filter.mp hp2).2
              have hp2_posR : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast hpr2.pos
              have hp3_posR : (0 : ℝ) < (p3 : ℝ) := by exact_mod_cast hpr3.pos
              have hlp2 : yl ≤ Real.log (p2 : ℝ) :=
                hyl_hi.trans (Real.log_le_log (by positivity) (by exact_mod_cast hy_lt2 : ((y + 1 : ℕ) : ℝ) ≤ (p2 : ℝ)))
              have hlp23 : Real.log (p2 : ℝ) < Real.log (p3 : ℝ) :=
                Real.log_lt_log hp2_posR (by exact_mod_cast h23)
              have hlog_sum : Real.log (q : ℝ) + Real.log (p2 : ℝ) + Real.log (p3 : ℝ) ≤ b := by
                have heq : Real.log (q : ℝ) + Real.log (p2 : ℝ) + Real.log (p3 : ℝ) = Real.log ((q * p2 * p3 : ℕ) : ℝ) := by
                  rw [Nat.cast_mul, Nat.cast_mul,
                    Real.log_mul (mul_pos hq_pos hp2_posR).ne' hp3_posR.ne',
                    Real.log_mul hq_pos.ne' hp2_posR.ne']
                have hq23_pos : (0 : ℝ) < ((q * p2 * p3 : ℕ) : ℝ) := by
                  exact_mod_cast Nat.mul_pos (Nat.mul_pos hq_pr.pos hpr2.pos) hpr3.pos
                rw [heq]; exact (Real.log_le_log hq23_pos (by exact_mod_cast hle)).trans hb
              have hcomp := pair_comp_le hD hWpos hU hM.le hMW_le hlp23 hlp2
                (by linarith) (by linarith)
              dsimp only [F_comb]
              rw [show q * p3 * p2 = q * p2 * p3 by ring]
              have hfac : ((1 / 4 : ℝ) * (phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ))) +
                    (1 / 2 : ℝ) * (phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)))) * ChenMidRange.profile x b (q * p2 * p3) +
                  ((1 / 4 : ℝ) * (phi (Real.log (p3 : ℝ)) * phi (Real.log (p2 : ℝ))) +
                    (1 / 2 : ℝ) * (phi (Real.log (p3 : ℝ)) * psi (Real.log (p2 : ℝ)))) * ChenMidRange.profile x b (q * p2 * p3) =
                  ((1 / 4 : ℝ) * (phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) + phi (Real.log (p3 : ℝ)) * phi (Real.log (p2 : ℝ))) +
                   (1 / 2 : ℝ) * (phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) + phi (Real.log (p3 : ℝ)) * psi (Real.log (p2 : ℝ)))) *
                    ChenMidRange.profile x b (q * p2 * p3) := by ring
              rw [hfac, hcomp]
            · rw [ite_eq_right (fun h => hle h.2)]
              dsimp only [F_comb]
              rw [show q * p3 * p2 = q * p2 * p3 by ring, profile_zero_of_gt (not_le.mp hle)]
              norm_num
          · rw [ite_eq_right h23, ite_eq_right (fun h => h23 h.1)]
      refine (Finset.sum_le_sum fun p2 hp2 => Finset.sum_le_sum fun p3 hp3 => hoff p2 hp2 p3 hp3).trans ?_
      rw [Finset.mul_sum]
      have hsub_outer : P3_hi.filter (fun p2 => p2 ≤ x) ⊆ (Finset.Ioc y x).filter Nat.Prime := fun p2 hp2 => by
        have hm := Finset.mem_filter.mp hp2
        have hpr2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hm.1).1).2
        have hy2' := (Finset.mem_filter.mp hm.1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hy2', hm.2⟩, hpr2⟩
      have hkill_gt : (∑ p2 ∈ P3_hi, ∑ p3 ∈ P3_hi,
            if p2 < p3 ∧ q * p2 * p3 ≤ x then (1 / 2 : ℝ) * ChenMidRange.profile x b (q * p2 * p3) else 0) =
          ∑ p2 ∈ P3_hi.filter (fun p2 => p2 ≤ x), ∑ p3 ∈ P3_hi,
            if p2 < p3 ∧ q * p2 * p3 ≤ x then (1 / 2 : ℝ) * ChenMidRange.profile x b (q * p2 * p3) else 0 := by
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p2 _ => ?_
        split_ifs with hle
        · rfl
        · refine Finset.sum_eq_zero fun p3 _ => ?_
          rw [ite_eq_right]; rintro ⟨h23, hprod⟩
          have hq1 : 1 ≤ q := hq_pr.one_le
          have hp3_1 : 1 ≤ p3 := by omega
          have h1 : p2 ≤ q * p2 := Nat.le_mul_of_pos_left p2 hq_pr.pos
          have h2 : q * p2 ≤ q * p2 * p3 := Nat.le_mul_of_pos_right (q * p2) hp3_1
          omega
      rw [hkill_gt]
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_outer fun p2 hp2 _ =>
        Finset.sum_nonneg fun p3 hp3 => by
          split_ifs
          · exact mul_nonneg (by norm_num) (ChenMidRange.SwitchedRows.profile_nonneg hx
              (Nat.mul_pos (Nat.mul_pos hq_pr.pos (Finset.mem_filter.mp hp2).2.pos)
                (Finset.mem_filter.mp (Finset.mem_filter.mp hp3).1).2.pos) hb)
          · exact le_rfl).trans ?_
      refine Finset.sum_le_sum fun p2 hp2 => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p3 hp3 _ =>
        mul_nonneg (by norm_num) (ChenMidRange.SwitchedRows.profile_nonneg hx
          (Nat.mul_pos (Nat.mul_pos hq_pr.pos (Finset.mem_filter.mp hp2).2.pos) (Finset.mem_filter.mp hp3).2.pos) hb)
      intro p3 hp3
      have hm := Finset.mem_filter.mp hp3
      have hpr3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hm.1).1).2
      have hpr2 := (Finset.mem_filter.mp hp2).2
      have hdiv : p3 ≤ x / (q * p2) :=
        (Nat.le_div_iff_mul_le (Nat.mul_pos hq_pr.pos hpr2.pos)).mpr (by linarith [hm.2.2])
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hm.2.1, hdiv⟩, hpr3⟩
    ·
      rw [Finset.mul_sum]
      have hdiag_le : ∀ r ∈ P3_hi, F_comb r r ≤ if r ≤ x then (3 / 4 : ℝ) * ChenMidRange.profile x b (q * r * r) else 0 :=
        fun r hr => by
          dsimp only [F_comb]
          have hr_pr := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
          by_cases hrx : r ≤ x
          · rw [ite_eq_left hrx]
            have hpr_nn := hterm_nn r (Finset.mem_filter.mp hr).1 r (Finset.mem_filter.mp hr).1
            have hc1 : phi (Real.log (r : ℝ)) * phi (Real.log (r : ℝ)) ≤ 1 := by
              calc phi (Real.log (r : ℝ)) * phi (Real.log (r : ℝ))
                  ≤ 1 * 1 := mul_le_mul (hphi_le1 _) (hphi_le1 _) (hphi_nn _) (by norm_num)
                _ = 1 := one_mul 1
            have hc2 : phi (Real.log (r : ℝ)) * psi (Real.log (r : ℝ)) ≤ 1 := by
              calc phi (Real.log (r : ℝ)) * psi (Real.log (r : ℝ))
                  ≤ 1 * 1 := mul_le_mul (hphi_le1 _) (hpsi_le1 _) (hpsi_nn _) (by norm_num)
                _ = 1 := one_mul 1
            have hcoeff : (1 / 4 : ℝ) * (phi (Real.log (r : ℝ)) * phi (Real.log (r : ℝ))) +
                (1 / 2 : ℝ) * (phi (Real.log (r : ℝ)) * psi (Real.log (r : ℝ))) ≤ 3 / 4 := by linarith
            exact mul_le_mul_of_nonneg_right hcoeff hpr_nn
          · rw [ite_eq_right hrx]
            have hgt : x < q * r * r := by
              have h1 : r ≤ q * r := Nat.le_mul_of_pos_left r hq_pr.pos
              have h2 : q * r ≤ q * r * r := Nat.le_mul_of_pos_right (q * r) hr_pr.pos
              omega
            rw [profile_zero_of_gt hgt, mul_zero]
      refine (Finset.sum_le_sum hdiag_le).trans ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun r hr _ =>
        mul_nonneg (by norm_num) (ChenMidRange.SwitchedRows.profile_nonneg hx
          (Nat.mul_pos (Nat.mul_pos hq_pr.pos (Finset.mem_filter.mp hr).2.pos) (Finset.mem_filter.mp hr).2.pos) hb)
      intro r hr
      have hm := Finset.mem_filter.mp hr
      have hpr := (Finset.mem_filter.mp (Finset.mem_filter.mp hm.1).1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hm.1).2, hm.2⟩, hpr⟩
  linarith
theorem triple_comp_eq_one_gen {yl Delta M0 W0 large0 U v1 v2 v3 : ℝ}
    (hD : 0 < Delta) (hW0 : 0 < W0) (hM0 : yl ≤ M0)
    (h12 : v1 < v2) (h23 : v2 < v3) (hy1 : yl ≤ v1) (hsum : v1 + v2 + v3 ≤ yl + 2 * M0) (hhi3 : v3 ≤ large0) :
    let phi := trapW (yl - Delta) yl M0 (M0 + W0)
    let psi := trapW M0 (M0 + W0) large0 (large0 + U)
    let G := fun a b c => (1 / 6 : ℝ) * (phi a * phi b * phi c) + (1 / 2 : ℝ) * (phi a * phi b * psi c)
    G v1 v2 v3 + G v1 v3 v2 + G v2 v1 v3 + G v2 v3 v1 + G v3 v1 v2 + G v3 v2 v1 = 1 := by
  intro phi psi G
  have hv2M : v2 ≤ M0 := by linarith
  have hv1M : v1 ≤ M0 := by linarith
  have hphi1 : phi v1 = 1 := trapW_eq_one_of_mem' (by linarith) hM0 (by linarith) hy1 hv1M
  have hphi2 : phi v2 = 1 := trapW_eq_one_of_mem' (by linarith) hM0 (by linarith) (by linarith) hv2M
  have hpsi1 : psi v1 = 0 := trapW_eq_zero_of_le' hv1M
  have hpsi2 : psi v2 = 0 := trapW_eq_zero_of_le' hv2M
  have hcomp3 : phi v3 + psi v3 = 1 := by
    by_cases hvm : v3 ≤ M0
    · dsimp only [phi, psi]
      rw [trapW_eq_one_of_mem' (by linarith) hM0 (by linarith) (by linarith) hvm,
        trapW_eq_zero_of_le' hvm, add_zero]
    · by_cases hvW : v3 ≤ M0 + W0
      · unfold phi psi trapW
        rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right hvm, ite_eq_left hvW,
          ite_eq_right hvm, ite_eq_left hvW]
        field_simp [hW0.ne']; ring
      · unfold phi psi trapW
        rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right hvm, ite_eq_right hvW,
          ite_eq_right hvm, ite_eq_right hvW, ite_eq_left hhi3, zero_add]
  dsimp only [G]
  rw [hphi1, hphi2, hpsi1, hpsi2]
  linarith
theorem triple_sum_distinct_to_ordered {S : Finset ℕ} (F : ℕ → ℕ → ℕ → ℝ) :
    (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, if a ≠ b ∧ a ≠ c ∧ b ≠ c then F a b c else 0) =
      ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S,
        if a < b ∧ b < c then
          F a b c + F a c b + F b a c + F b c a + F c a b + F c b a
        else 0 := by
  have hpt : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      (if a ≠ b ∧ a ≠ c ∧ b ≠ c then F a b c else 0) =
      (if a < b ∧ b < c then F a b c else 0) + (if a < c ∧ c < b then F a b c else 0) +
      (if b < a ∧ a < c then F a b c else 0) + (if b < c ∧ c < a then F a b c else 0) +
      (if c < a ∧ a < b then F a b c else 0) + (if c < b ∧ b < a then F a b c else 0) :=
    fun a _ b _ c _ => by
      by_cases h1 : a < b ∧ b < c
      · rw [ite_eq_left ⟨by omega, by omega, by omega⟩, ite_eq_left h1,
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega)]; ring
      · by_cases h2 : a < c ∧ c < b
        · rw [ite_eq_left ⟨by omega, by omega, by omega⟩, ite_eq_right h1, ite_eq_left h2,
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega)]; ring
        · by_cases h3 : b < a ∧ a < c
          · rw [ite_eq_left ⟨by omega, by omega, by omega⟩, ite_eq_right h1, ite_eq_right h2,
              ite_eq_left h3, ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega)]; ring
          · by_cases h4 : b < c ∧ c < a
            · rw [ite_eq_left ⟨by omega, by omega, by omega⟩, ite_eq_right h1, ite_eq_right h2,
                ite_eq_right h3, ite_eq_left h4, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
            · by_cases h5 : c < a ∧ a < b
              · rw [ite_eq_left ⟨by omega, by omega, by omega⟩, ite_eq_right h1, ite_eq_right h2,
                  ite_eq_right h3, ite_eq_right h4, ite_eq_left h5, ite_eq_right (by omega)]; ring
              · by_cases h6 : c < b ∧ b < a
                · rw [ite_eq_left ⟨by omega, by omega, by omega⟩, ite_eq_right h1, ite_eq_right h2,
                    ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left h6]; ring
                · rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
                    ite_eq_right h4, ite_eq_right h5, ite_eq_right h6]; ring
  have h123 : (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, if a ≠ b ∧ a ≠ c ∧ b ≠ c then F a b c else 0) =
      (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, if a < b ∧ b < c then F a b c else 0) +
      (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, if a < c ∧ c < b then F a b c else 0) +
      (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, if b < a ∧ a < c then F a b c else 0) +
      (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, if b < c ∧ c < a then F a b c else 0) +
      (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, if c < a ∧ a < b then F a b c else 0) +
      (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, if c < b ∧ b < a then F a b c else 0) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c hc => hpt a ha b hb c hc
  rw [h123]
  have hp2 : (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, if a < c ∧ c < b then F a b c else 0) =
      ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, if a < b ∧ b < c then F a c b else 0 :=
    Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have hp3 : (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, if b < a ∧ a < c then F a b c else 0) =
      ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, if a < b ∧ b < c then F b a c else 0 := by
    rw [Finset.sum_comm]
  have hp4 : (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, if b < c ∧ c < a then F a b c else 0) =
      ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, if a < b ∧ b < c then F c a b else 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have hp5 : (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, if c < a ∧ a < b then F a b c else 0) =
      ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, if a < b ∧ b < c then F b c a else 0 := by
    have hsw : (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, if c < a ∧ a < b then F a b c else 0) =
        ∑ a ∈ S, ∑ c ∈ S, ∑ b ∈ S, if c < a ∧ a < b then F a b c else 0 :=
      Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [hsw, Finset.sum_comm]
  have hp6 : (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, if c < b ∧ b < a then F a b c else 0) =
      ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, if a < b ∧ b < c then F c b a else 0 := by
    have hsw : (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, if c < b ∧ b < a then F a b c else 0) =
        ∑ a ∈ S, ∑ c ∈ S, ∑ b ∈ S, if c < b ∧ b < a then F a b c else 0 :=
      Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [hsw, Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [hp2, hp3, hp4, hp5, hp6]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> ring
end SwitchedPrincipalAssemblyProto
