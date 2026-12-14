import Mathlib

namespace Artin188

open Finset

def A (s : ℕ) : ℚ := ((s : ℚ)^2 - 1) * ((s : ℚ)^2 - s)
def c (s : ℕ) : ℚ := (s : ℚ)^3 - 2*s - 1
def loss (s d : ℕ) : ℚ :=
  (Finset.Icc 1 d).sum fun j =>
    (-1 : ℚ)^(j+1) * (Nat.choose d j : ℚ) / (s : ℚ)^(min j 6)
def q (s d : ℕ) : ℚ := 1 - 1 / A s - c s / A s * loss s d
def zerosAt (s : ℕ) [Fact (Nat.Prime s)] (t : ZMod s) : Finset (Fin 6 → ZMod s) :=
  univ.filter fun a => (∑ k : Fin 6, a k * t^k.val) = 0
def good (s : ℕ) [Fact (Nat.Prime s)] (E : Finset (ZMod s)) : Finset (Fin 6 → ZMod s) :=
  univ.filter fun a => ∀ t ∈ E, (∑ k : Fin 6, a k * t^k.val) ≠ 0

lemma zeros_card (s : ℕ) [Fact (Nat.Prime s)] (E : Finset (ZMod s)) :
    (E.inf (zerosAt s)).card = s ^ (6 - min E.card 6) := by
  classical
  let M : Matrix E (Fin 6) (ZMod s) := Matrix.of fun t k => t.val ^ k.val
  have hrank : M.rank = min E.card 6 := by
    apply le_antisymm
    · exact le_min (M.rank_le_card_height.trans_eq (Fintype.card_coe E))
        (M.rank_le_card_width.trans_eq (Fintype.card_fin 6))
    let m := min E.card 6
    let r : Fin m → E := fun i => E.equivFin.symm (Fin.castLE (min_le_left E.card 6) i)
    let col : Fin m → Fin 6 := Fin.castLE (min_le_right E.card 6)
    let z : Fin m → ZMod s := fun i => (r i).val
    have hz : Function.Injective z := by
      intro i j hij
      have he : r i = r j := Subtype.ext hij
      have hi := E.equivFin.symm.injective he
      exact Fin.ext (congrArg (fun a : Fin E.card => a.val) hi)
    have hd : (Matrix.vandermonde z).det ≠ 0 :=
      Matrix.det_vandermonde_ne_zero_iff.mpr hz
    have hl : (Matrix.vandermonde z).rank ≤ M.rank := M.rank_submatrix_le r col
    rw [Matrix.rank_of_det_ne_zero hd, Fintype.card_fin] at hl
    exact hl
  have hk : Module.finrank (ZMod s) (LinearMap.ker M.mulVecLin) = 6 - min E.card 6 := by
    have he := M.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_pi, Fintype.card_fin] at he
    change M.rank + Module.finrank (ZMod s) (LinearMap.ker M.mulVecLin) = 6 at he
    rw [hrank] at he
    omega
  have hm (a : Fin 6 → ZMod s) : a ∈ E.inf (zerosAt s) ↔ a ∈ LinearMap.ker M.mulVecLin := by
    have hev (t : E) : M.mulVecLin a t = ∑ k : Fin 6, a k * t.val ^ k.val := by
      change (∑ k : Fin 6, t.val ^ k.val * a k) = _
      exact sum_congr rfl fun _ _ => mul_comm _ _
    rw [← Finset.singleton_subset_iff]
    change {a} ≤ E.inf (zerosAt s) ↔ _
    rw [Finset.le_inf_iff]
    simp only [Finset.singleton_subset_iff, zerosAt, mem_filter,
      mem_univ, true_and, LinearMap.mem_ker, funext_iff, Pi.zero_apply]
    constructor
    · exact fun ha t => (hev t).trans (ha t.val t.property)
    · exact fun ha t ht => (hev ⟨t, ht⟩).symm.trans (ha ⟨t, ht⟩)
  have e : ↥(E.inf (zerosAt s)) ≃ ↥(LinearMap.ker M.mulVecLin) :=
    Equiv.subtypeEquivRight hm
  calc
    _ = Nat.card ↥(E.inf (zerosAt s)) := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = Nat.card ↥(LinearMap.ker M.mulVecLin) := Nat.card_congr e
    _ = _ := by rw [Module.natCard_eq_pow_finrank (K := ZMod s), Nat.card_zmod, hk]


theorem density (s : ℕ) [Fact (Nat.Prime s)] (E : Finset (ZMod s)) :
    ((good s E).card : ℚ) / (s : ℚ)^6 = 1 - loss s E.card := by
  have hs : (s : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime s).ne_zero
  have hg : good s E = E.inf (fun t => (zerosAt s t)ᶜ) := by
    ext a
    rw [Finset.mem_inf]
    simp [good, zerosAt]
  have hc := congrArg (fun z : ℤ => (z : ℚ))
    (Finset.inclusion_exclusion_card_inf_compl E (zerosAt s))
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, zeros_card, Nat.cast_pow] at hc
  rw [hg, hc, Finset.sum_div]
  calc
    _ = ∑ T ∈ E.powerset, (-1 : ℚ)^T.card / (s : ℚ)^(min T.card 6) := by
      refine Finset.sum_congr rfl ?_
      intro T _
      rw [div_eq_iff (pow_ne_zero 6 hs), pow_sub₀ _ hs (min_le_right T.card 6), div_eq_mul_inv]
      ring
    _ = ∑ j ∈ range (E.card + 1), E.card.choose j •
          ((-1 : ℚ)^j / (s : ℚ)^(min j 6)) :=
      Finset.sum_powerset_apply_card (fun j => (-1 : ℚ)^j / (s : ℚ)^(min j 6))
    _ = _ := by
      have hr : range (E.card + 1) = insert 0 (Icc 1 E.card) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      have hz : 0 ∉ Icc 1 E.card := by simp
      rw [hr, Finset.sum_insert hz, loss, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl ?_)
      intro j _
      rw [nsmul_eq_mul, pow_succ]
      ring



private theorem monoLoss (s d e : ℕ) (hs : Nat.Prime s) (hde : d ≤ e) (he : e ≤ s) :
    0 ≤ loss s d ∧ loss s d ≤ loss s e ∧ loss s e ≤ 1 := by
  let _ : Fact (Nat.Prime s) := ⟨hs⟩
  have hp : 0 < (s : ℚ) := by exact_mod_cast hs.pos
  have hu : e ≤ (univ : Finset (ZMod s)).card := by
    rw [card_univ, ZMod.card]
    exact he
  obtain ⟨E, _, hE⟩ := exists_subset_card_eq hu
  obtain ⟨D, hsub, hD⟩ := exists_subset_card_eq (show d ≤ E.card from hde.trans_eq hE.symm)
  have hg : good s E ⊆ good s D := by
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _, fun t ht => (mem_filter.mp ha).2 t (hsub ht)⟩
  have hc : (good s D).card ≤ s^6 := by
    simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card] using card_le_univ (good s D)
  have hd := density s D
  have heq := density s E
  rw [hD] at hd
  rw [hE] at heq
  have h6 : 0 < (s : ℚ)^6 := pow_pos hp _
  have h1 : ((good s D).card : ℚ) / (s : ℚ)^6 ≤ 1 :=
    (div_le_one h6).mpr (by exact_mod_cast hc)
  have h2 : ((good s E).card : ℚ) / (s : ℚ)^6 ≤ ((good s D).card : ℚ) / (s : ℚ)^6 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hg)) h6.le
  have h3 : 0 ≤ ((good s E).card : ℚ) / (s : ℚ)^6 :=
    div_nonneg (Nat.cast_nonneg _) h6.le
  rw [hd] at h1
  rw [hd, heq] at h2
  rw [heq] at h3
  exact ⟨by linarith only [h1], by linarith only [h2], by linarith only [h3]⟩

theorem monotoneQ (s d e : ℕ) (hs : Nat.Prime s) (hde : d ≤ e) (he : e ≤ s) :
    0 ≤ q s e ∧ q s e ≤ q s d ∧ q s d ≤ 1 := by
  obtain ⟨hd, hle, he'⟩ := monoLoss s d e hs hde he
  have hp : 2 ≤ (s : ℚ) := by exact_mod_cast hs.two_le
  have h2 : 0 ≤ (s : ℚ) - 2 := sub_nonneg.mpr hp
  have hc : 0 ≤ c s := by
    rw [show c s = ((s : ℚ) - 2) * ((s : ℚ)^2 + 2*s + 2) + 3 by unfold c; ring]
    positivity
  have hA : 1 + c s ≤ A s := by
    have hsq : 0 ≤ (s : ℚ)^2 - 1 := by nlinarith only [hp]
    rw [← sub_nonneg, show A s - (1 + c s) =
      (s : ℚ) * (((s : ℚ) - 2) * ((s : ℚ)^2 - 1) + 1) by unfold A c; ring]
    positivity
  have hpos : 0 < A s := lt_of_lt_of_le (by positivity) hA
  have hca := div_nonneg hc hpos.le
  have hb : 1 / A s + c s / A s ≤ 1 := by
    rw [← add_div]
    exact (div_le_one hpos).mpr hA
  unfold q
  refine ⟨?_, sub_le_sub_left (mul_le_mul_of_nonneg_left hle hca) _, ?_⟩
  · have hb' := mul_le_mul_of_nonneg_left he' hca
    linarith only [hb', hb]
  · exact (sub_le_self _ (mul_nonneg hca hd)).trans (sub_le_self _ (by positivity))


lemma head_eval : (∏ s ∈ (Ico 2 13).filter Nat.Prime, q s (if s ≤ 3 then 1 else min 13 s)) =
    (831490247500168228582139 : ℚ)/2424724255276646400000000 := by
  have h : (Ico 2 13).filter Nat.Prime = {2, 3, 5, 7, 11} := by decide
  have h1 : Icc 1 (1 : ℕ) = {1} := by decide
  have h5 : Icc 1 (5 : ℕ) = {1, 2, 3, 4, 5} := by decide
  have h7 : Icc 1 (7 : ℕ) = {1, 2, 3, 4, 5, 6, 7} := by decide
  have h11 : Icc 1 (11 : ℕ) = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by decide
  rw [h]
  norm_num [prod_insert, q, A, c, loss, h1, h5, h7, h11, sum_insert, Nat.choose, min_def]

def num (x : ℕ) := x^10 + 129*x^9 + 7474*x^8 + 256179*x^7 + 5753942*x^6 +
  88505287*x^5 + 944306649*x^4 + 6901704289*x^3 + 33072736346*x^2 + 93837949025*x + 119720364973
def den (x : ℕ) := x^10 + 129*x^9 + 7487*x^8 + 257453*x^7 + 5808621*x^6 +
  89847667*x^5 + 964924597*x^4 + 7104577311*x^3 + 34321582334*x^2 + 98235216768*x + 126501010272

def takeIt (s : ℕ) : Bool :=
  if s ≤ 3001 then
    if s ≤ 53 then decide (Nat.Prime s) else decide (s.gcd (Nat.factorial 53) = 1)
  else false

def valAt (f : ℕ → ℕ) (s : ℕ) := if takeIt s then f (s - 13) else 1

def prodTree (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, a => f a
  | k+1, a => prodTree f k a * prodTree f k (a + 2^k)

lemma tree_eq (f : ℕ → ℕ) (k a : ℕ) :
    prodTree f k a = ∏ s ∈ Ico a (a + 2^k), f s := by
  induction k generalizing a with
  | zero => simp [prodTree]
  | succ k ih =>
    rw [prodTree, ih, ih, prod_Ico_consecutive _ (Nat.le_add_right _ _) (Nat.le_add_right _ _)]
    rw [pow_succ, Nat.mul_two, add_assoc]

set_option maxHeartbeats 750000 in
lemma concrete :
    (2661848 * 3001 + 13 * 10^7) * 2424724255276646400000000 * prodTree (valAt den) 12 13 <
    831490247500168228582139 * (10^7 * 3001) * prodTree (valAt num) 12 13 := by
  decide +kernel

lemma den_pos (x : ℕ) : 0 < den x := by unfold den; positivity

lemma val_le (x : ℕ) : num x ≤ den x := by
  unfold num den
  omega

set_option maxHeartbeats 750000 in
lemma q_tail (s : ℕ) (hs : 13 ≤ s) : q s 13 = (num (s - 13) : ℚ) / den (s - 13) := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hs
  have h : Icc 1 (13 : ℕ) = {1,2,3,4,5,6,7,8,9,10,11,12,13} := by decide
  have ha : 0 < A (13 + x) := by
    unfold A
    push_cast
    have hx : 0 ≤ (x : ℚ) := by positivity
    apply mul_pos <;> nlinarith
  have hd : 0 < (den x : ℚ) := by exact_mod_cast den_pos x
  have hp : 0 < (13 : ℚ) + x := by positivity
  rw [Nat.add_sub_cancel_left]
  unfold q
  norm_num [loss, h, sum_insert, Nat.choose, min_def]
  field_simp
  unfold A c num den
  push_cast
  ring

lemma prime_test {s : ℕ} (hs : s.Prime) (hle : s ≤ 3001) : takeIt s = true := by
  unfold takeIt
  rw [ite_eq_left hle]
  split
  · exact decide_eq_true hs
  · apply decide_eq_true
    exact hs.coprime_iff_not_dvd.mpr (fun h => by
      have := (hs.dvd_factorial.mp h)
      omega)

lemma estimate (s : ℕ) (hs : s ∈ Ico 13 (13 + 2^12)) :
    (valAt num s : ℚ) / valAt den s ≤
      if s < 3002 then (if s.Prime then q s (if s ≤ 3 then 1 else min 13 s) else 1)
      else 1 := by
  have hlo := (mem_Ico.mp hs).1
  by_cases hh : s < 3002
  · rw [ite_eq_left hh]
    by_cases hp : s.Prime
    · rw [ite_eq_left hp, ite_eq_right (by omega : ¬ s ≤ 3), min_eq_left hlo, q_tail s hlo]
      simp [valAt, prime_test hp (by omega)]
    · rw [ite_eq_right hp]
      unfold valAt
      by_cases hg : takeIt s = true
      · rw [ite_eq_left hg, ite_eq_left hg]
        exact div_le_one_of_le₀ (by exact_mod_cast val_le (s - 13)) (by positivity)
      · simp [hg]
  · simp [hh, valAt, takeIt, show ¬ s ≤ 3001 by omega]

lemma clear_bound (n d : ℕ) (hd : 0 < d)
    (h : (2661848 * 3001 + 13 * 10^7) * 2424724255276646400000000 * d <
      831490247500168228582139 * (10^7 * 3001) * n) :
    (831490247500168228582139 : ℚ)/2424724255276646400000000 * (n / (d : ℚ)) -
      13/3001 > 2661848/10^7 := by
  have ht : ((2661848 : ℚ) * 3001 + 13 * 10^7) * 2424724255276646400000000 * d <
      831490247500168228582139 * (10^7 * 3001) * (n : ℚ) := by exact_mod_cast h
  have hd' : 0 < (d : ℚ) := by exact_mod_cast hd
  field_simp
  linarith only [ht]

lemma numerical : (((Icc 2 3001).filter Nat.Prime).prod fun s =>
    q s (if s ≤ 3 then 1 else min 13 s)) - 13/3001 > 2661848/10^7 := by
  have hd : 0 < prodTree (valAt den) 12 13 := by
    rw [tree_eq]
    apply prod_pos
    intro s _
    unfold valAt
    split
    · exact den_pos _
    · exact Nat.one_pos
  have hl := clear_bound _ _ hd concrete
  have htail :
      (prodTree (valAt num) 12 13 : ℚ) / (prodTree (valAt den) 12 13 : ℚ) ≤
      ∏ s ∈ (Ico 13 3002).filter Nat.Prime, q s (if s ≤ 3 then 1 else min 13 s) := by
    rw [tree_eq, tree_eq, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
    have hi : Ico 13 3002 = (Ico 13 (13+2^12)).filter (fun s : ℕ => s < 3002) := by
      ext s
      simp only [mem_Ico, mem_filter]
      omega
    rw [hi, prod_filter, prod_filter]
    exact Finset.prod_le_prod₀ (fun i _ => by positivity) estimate
  rw [show Icc 2 (3001 : ℕ) = Ico 2 3002 by rw [← Ico_add_one_right_eq_Icc]; rfl, prod_filter,
    ← prod_Ico_consecutive _ (show (2 : ℕ) ≤ 13 by decide) (show 13 ≤ 3002 by decide),
    ← prod_filter, ← prod_filter, head_eval]
  exact lt_of_lt_of_le hl (sub_le_sub (mul_le_mul_of_nonneg_left htail (by positivity)) le_rfl)

end Artin188

open Artin188 in
theorem Conjectures.Erdos.EllipticArtinExplicit13PointDensity : (
let A := fun s : ℕ => ((s : ℚ)^2 - 1) * ((s : ℚ)^2 - s)
let c := fun s : ℕ => (s : ℚ)^3 - 2*s - 1
let loss := fun s d : ℕ =>
  (Finset.Icc 1 d).sum fun j =>
    (-1 : ℚ)^(j+1) * (Nat.choose d j : ℚ) / (s : ℚ)^(min j 6)
let q := fun s d => 1 - 1 / A s - c s / A s * loss s d
(∀ (s : ℕ) [Fact (Nat.Prime s)] (E : Finset (ZMod s)),
  let good := (Finset.univ : Finset (Fin 6 → ZMod s)).filter fun a =>
    ∀ t ∈ E, (Finset.univ.sum fun k : Fin 6 => a k * t^k.val) ≠ 0
  (good.card : ℚ) / (s : ℚ)^6 = 1 - loss s E.card) ∧
(∀ s d e : ℕ, Nat.Prime s → d ≤ e → e ≤ s →
  0 ≤ q s e ∧ q s e ≤ q s d ∧ q s d ≤ 1) ∧
(((Finset.Icc 2 3001).filter Nat.Prime).prod fun s =>
  q s (if s ≤ 3 then 1 else min 13 s)) - 13/3001 > 2661848/10^7 ∧
(2661848 : ℚ)/10^7 > 263/1000) := by
  intro A c loss q
  exact ⟨density, monotoneQ, numerical, by norm_num⟩
