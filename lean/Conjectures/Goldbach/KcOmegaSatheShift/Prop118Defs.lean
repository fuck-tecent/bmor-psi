import Mathlib
import Conjectures.Goldbach.KcOmegaSatheShift.Spec
import Conjectures.Goldbach.MoebiusShiftedPrimesSubexpShift

/-!
# Shared definitions and chain bridge for shifted Proposition 11.8

Defines the Vaughan decomposition terms (`T1`, `T2`, `T3`), the admissibility predicate
`AdmA`, the three sub-block contracts (`Blk118Prime`, `Blk118TypeI`, `Blk118TypeII`),
and the exact equality between `AJ (lam0Of x) b J` and `GoldbachTypeI.jx`.
-/

namespace KcSatheShift

noncomputable section

open Finset Filter
open scoped BigOperators Classical

/-! ## Vaughan decomposition terms and sub-block contracts -/

/-- Rough Möbius function `ν = μ R_z` at cutoff `zcut x`. -/
def nuz (x m : ℕ) : ℝ :=
  if m = 1 ∨ zcut x < (m.minFac : ℝ) then (ArithmeticFunction.moebius m : ℝ) else 0

/-- `R_z` indicator as a complex-valued function (for `Vaughan.vaughan_core`). -/
def Rzf (z : ℝ) (n : ℕ) : ℂ :=
  if ∀ p ∈ n.primeFactors, z < (p : ℝ) then (1 : ℂ) else 0

/-- Vaughan cutoff `U0 = V0 = ⌊x^(lam/10)⌋`. -/
def Ucut (lam : ℝ) (x : ℕ) : ℕ := Nat.floor ((x : ℝ) ^ (lam / 10))

/-- Weighted divisor sum `F(v) = 1_{[η x, x]}(v) Σ_{a ∈ A, a ∣ |v - b|} c(|v - b|/a)`. -/
def Fv (lam η : ℝ) (b : ℤ) (x : ℕ) (Aset : Finset ℕ) (cs : ℕ → ℝ) (v : ℕ) : ℂ :=
  if η * (x : ℝ) ≤ (v : ℝ) ∧ (v : ℝ) ≤ (x : ℝ) then
    ((∑ a ∈ Aset.filter (fun a => a ∣ shiftNat b v), cLam lam x cs (shiftNat b v / a) : ℝ) : ℂ)
  else 0

def T1 (lam η : ℝ) (b : ℤ) (x : ℕ) (Aset : Finset ℕ) (cs : ℕ → ℝ) : ℂ :=
  ∑ d ∈ Icc 1 (Ucut lam x), ∑ g ∈ Icc 1 x,
    ((ArithmeticFunction.moebius d : ℤ) : ℂ) * Rzf (zcut x) d * Rzf (zcut x) g *
      ((Real.log (g : ℝ)) : ℂ) * Fv lam η b x Aset cs (d * g)

def T2 (lam η : ℝ) (b : ℤ) (x : ℕ) (Aset : Finset ℕ) (cs : ℕ → ℝ) : ℂ :=
  ∑ d ∈ Icc 1 (Ucut lam x), ∑ l ∈ Icc 1 (Ucut lam x), ∑ g ∈ Icc 1 x,
    ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) *
      Rzf (zcut x) (d * l) * Rzf (zcut x) g * Fv lam η b x Aset cs (d * l * g)

def T3 (lam η : ℝ) (b : ℤ) (x : ℕ) (Aset : Finset ℕ) (cs : ℕ → ℝ) : ℂ :=
  ∑ d ∈ Icc (Ucut lam x + 1) x, ∑ r ∈ Icc (Ucut lam x + 1) x,
    ((ArithmeticFunction.moebius d : ℤ) : ℂ) * Rzf (zcut x) d *
      (∑ l ∈ r.divisors.filter (fun l : ℕ => (x : ℝ) ^ (lam / 10) < (l : ℝ)),
        ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ)) *
      Rzf (zcut x) r * Fv lam η b x Aset cs (d * r)

/-- Admissible multiplier sets: squarefree, coprime to `|b|`, prime factors in `(log x, zcut x]`,
with reciprocal sum bounded by `M_A`. -/
def AdmA (M_A : ℝ) (b : ℤ) (x : ℕ) (Aset : Finset ℕ) : Prop :=
  (∀ a ∈ Aset, 1 ≤ a ∧ Squarefree a ∧ Nat.Coprime a (Int.natAbs b) ∧
    ∀ p ∈ a.primeFactors, Real.log (x : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ zcut x) ∧
  (∑ a ∈ Aset, (1 : ℝ) / (a : ℝ)) ≤ M_A

/-- Sub-block (a): prime powers and small primes in `Σ Λ R_z F`. -/
def Blk118Prime : Prop :=
  ∀ M_A : ℝ, 1 ≤ M_A →
  ∀ b : ℤ, b ≠ 0 →
  ∀ η : ℝ, 0 < η → η ≤ 1 / 2 →
  ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 8 →
  ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
  ∀ Aset : Finset ℕ, AdmA M_A b x Aset →
  ∀ cs : ℕ → ℝ, (∀ d, |cs d| ≤ 1) → (∀ d, cs d ≠ 0 → Nat.Coprime d (Int.natAbs b)) →
    ‖(∑ v ∈ Icc 1 x, ((ArithmeticFunction.vonMangoldt v : ℝ) : ℂ) * Rzf (zcut x) v *
        Fv lam η b x Aset cs v) - ((lhs118 lam η b x Aset cs : ℝ) : ℂ)‖
      ≤ C * (x : ℝ) ^ ((3 : ℝ) / 4)

/-- Sub-block (c): shifted Type I asymptotic. -/
def Blk118TypeI : Prop :=
  ∀ M_A : ℝ, 1 ≤ M_A →
  ∀ b : ℤ, b ≠ 0 →
  ∀ η : ℝ, 0 < η → η ≤ 1 / 2 →
  ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 8 →
  ∀ A : ℝ, 0 < A →
  ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
  ∀ Aset : Finset ℕ, AdmA M_A b x Aset →
  ∀ cs : ℕ → ℝ, (∀ d, |cs d| ≤ 1) → (∀ d, cs d ≠ 0 → Nat.Coprime d (Int.natAbs b)) →
    ‖T1 lam η b x Aset cs - T2 lam η b x Aset cs - ((rhs118 lam η b x Aset cs : ℝ) : ℂ)‖
      ≤ C * (x : ℝ) * Real.log (x : ℝ) ^ (-A)

/-- Sub-block (b): shifted Type II bilinear cancellation on chain multiplier sets. -/
def Blk118TypeII : Prop :=
  ∀ A : ℝ, 0 < A →
    ∃ k : ℕ, 1 ≤ k ∧
    ∀ b : ℤ, b ≠ 0 →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 2 →
    ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 8 →
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ J ∈ chains k (BOf x),
    ∀ cs : ℕ → ℝ, (∀ d, |cs d| ≤ 1) → (∀ d, cs d ≠ 0 → Nat.Coprime d (Int.natAbs b)) →
      ‖T3 lam η b x (AJ (lam0Of x) b J) cs‖
        ≤ C * (x : ℝ) * Real.log (x : ℝ) ^ (-A)

/-! ## Chain bridge between `AJ` and `GoldbachTypeI.jx` -/

/-- Expand a 3-separated chain `J ⊆ [1, BOf x]` into a `3k`-subset of `range (q6j x)`. -/
def chainToJtilde (J : Finset ℕ) : Finset ℕ :=
  (J.image (fun i => i - 1)).biUnion (fun t => ({t, t + 1, t + 2} : Finset ℕ))

lemma BOf_eq_q6j_sub_two (x : ℕ) : BOf x = GoldbachTypeI.q6j x - 2 := rfl

lemma markP_eq_q02 (x : ℕ) (b : ℤ) (i : ℕ) (hi : 1 ≤ i) :
    markP (lam0Of x) b i = GoldbachTypeI.q02 x (Int.natAbs b) (i - 1) := by
  have h1 : ((2 : ℕ) ^ (i - 1) : ℝ) * lam0Of x = GoldbachTypeI.q12 x (i - 1) := by
    unfold lam0Of GoldbachTypeI.q12
    push_cast
    rfl
  have h2 : ((2 : ℕ) ^ i : ℝ) * lam0Of x = 2 * GoldbachTypeI.q12 x (i - 1) := by
    have hi' : i = (i - 1) + 1 := by omega
    conv_lhs => rw [hi', pow_succ']
    unfold lam0Of GoldbachTypeI.q12
    push_cast
    ring
  ext p
  simp only [markP, GoldbachTypeI.q02, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  rw [h1, h2]
  have hdvd : (p : ℤ) ∣ b ↔ p ∣ Int.natAbs b := Int.natCast_dvd
  have hlt : ⌊Real.exp (GoldbachTypeI.q12 x (i - 1))⌋₊ < p ↔
      Real.exp (GoldbachTypeI.q12 x (i - 1)) < (p : ℝ) :=
    Nat.floor_lt (Real.exp_pos _).le
  have hle : p ≤ ⌊Real.exp (2 * GoldbachTypeI.q12 x (i - 1))⌋₊ ↔
      (p : ℝ) ≤ Real.exp (2 * GoldbachTypeI.q12 x (i - 1)) :=
    Nat.le_floor_iff (Real.exp_pos _).le
  constructor
  · rintro ⟨_, hpP, hlo, hhi, hnd⟩
    exact ⟨⟨hlt.mpr hlo, hle.mpr hhi⟩, hpP, fun h => hnd (hdvd.mpr h)⟩
  · rintro ⟨⟨hlo, hhi⟩, hpP, hnd⟩
    exact ⟨Nat.lt_succ_of_le hhi, hpP, hlt.mp hlo, hle.mp hhi, fun h => hnd (hdvd.mp h)⟩

private lemma sorted_sep_of_chains {k B : ℕ} {J : Finset ℕ} (hJ : J ∈ chains k B) :
    let S := J.image (fun i => i - 1)
    let L := S.sort (· ≤ ·)
    S.card = k ∧ L.length = k ∧
      (∀ t ∈ S, t + 2 < B + 2) ∧
      (∀ a ∈ S, ∀ c ∈ S, a < c → a + 3 ≤ c) := by
  simp only [chains, Finset.mem_filter, Finset.mem_powersetCard] at hJ
  obtain ⟨⟨hsub, hcard⟩, hsep⟩ := hJ
  have hge1 : ∀ i ∈ J, 1 ≤ i ∧ i ≤ B := fun i hi => Finset.mem_Icc.mp (hsub hi)
  set S := J.image (fun i => i - 1)
  have hinj : Set.InjOn (fun i : ℕ => i - 1) (J : Set ℕ) := by
    intro a ha b hb hab
    have ha1 := (hge1 a ha).1
    have hb1 := (hge1 b hb).1
    dsimp only at hab
    omega
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injOn hinj, hcard]
  have hLlen : (S.sort (· ≤ ·)).length = k := by
    rw [Finset.length_sort, hScard]
  refine ⟨hScard, hLlen, ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
    have := hge1 i hi
    omega
  · intro a ha c hc hlt
    rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨j, hj, rfl⟩
    have hi1 := (hge1 i hi).1
    have hj1 := (hge1 j hj).1
    have hne : i ≠ j := by omega
    rcases hsep i hi j hj hne with h | h <;> omega

lemma chainToJtilde_mem {k x : ℕ} {J : Finset ℕ} (hk : 1 ≤ k) (hJ : J ∈ chains k (BOf x)) :
    chainToJtilde J ∈ (Finset.range (GoldbachTypeI.q6j x)).powersetCard (3 * k) := by
  obtain ⟨hScard, -, hSbound, hSsep⟩ := sorted_sep_of_chains hJ
  set S := J.image (fun i => i - 1)
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hBpos : 1 ≤ BOf x := by
    simp only [chains, Finset.mem_filter, Finset.mem_powersetCard] at hJ
    obtain ⟨t, ht⟩ := hSne
    rcases Finset.mem_image.mp ht with ⟨i, hi, _⟩
    have := Finset.mem_Icc.mp (hJ.1.1 hi)
    omega
  have hq6j : BOf x + 2 = GoldbachTypeI.q6j x := by
    rw [BOf_eq_q6j_sub_two] at hBpos ⊢; omega
  rw [Finset.mem_powersetCard]
  refine ⟨?_, ?_⟩
  · intro u hu
    simp only [chainToJtilde, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with ⟨t, ht, hu | hu | hu⟩
    all_goals
      rw [Finset.mem_range]
      have htb := hSbound t ht
      omega
  · unfold chainToJtilde
    rw [Finset.card_biUnion]
    · have h3 : ∀ t ∈ S, ({t, t + 1, t + 2} : Finset ℕ).card = 3 := fun t _ => by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp only [Finset.mem_singleton]; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, hScard, mul_comm]
    · intro a ha c hc hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hua huc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hua huc
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hSsep a ha c hc hlt; omega
      · have := hSsep c hc a ha hgt; omega

private lemma list_sort_chainToJtilde {k B : ℕ} {J : Finset ℕ} (hJ : J ∈ chains k B) :
    (chainToJtilde J).sort (· ≤ ·) =
      ((J.image (fun i => i - 1)).sort (· ≤ ·)).flatMap (fun t => [t, t + 1, t + 2]) := by
  obtain ⟨-, -, -, hSsep⟩ := sorted_sep_of_chains hJ
  set S := J.image (fun i => i - 1)
  set L := S.sort (· ≤ ·)
  set M := L.flatMap (fun t => [t, t + 1, t + 2])
  have hLsorted : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hle := List.pairwise_iff_getElem.mp (S.pairwise_sort (· ≤ ·)) i j hi hj hij
    have hne := List.pairwise_iff_getElem.mp (S.sort_nodup (· ≤ ·)) i j hi hj hij
    exact lt_of_le_of_ne hle hne
  have hMsorted : M.Pairwise (· ≤ ·) := by
    have hstep : ∀ (xs : List ℕ), xs.Pairwise (· < ·) →
        (∀ x ∈ xs, x ∈ S) →
        (xs.flatMap (fun t => [t, t + 1, t + 2])).Pairwise (· ≤ ·) := by
      intro xs hxs hxsS
      induction xs with
      | nil => simp
      | cons a rest ih =>
        rw [List.pairwise_cons] at hxs
        have haS : a ∈ S := hxsS a (List.mem_cons_self)
        have hrestS : ∀ x ∈ rest, x ∈ S := fun x hx => hxsS x (List.mem_cons_of_mem a hx)
        have htail := ih hxs.2 hrestS
        change (a :: (a + 1) :: (a + 2) :: rest.flatMap (fun t => [t, t + 1, t + 2])).Pairwise (· ≤ ·)
        have hbound : ∀ u ∈ rest.flatMap (fun t => [t, t + 1, t + 2]), a + 3 ≤ u := by
          intro u hu
          rw [List.mem_flatMap] at hu
          rcases hu with ⟨t, ht, hut⟩
          have hsep := hSsep a haS t (hrestS t ht) (hxs.1 t ht)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hut
          rcases hut with rfl | rfl | rfl <;> omega
        rw [List.pairwise_cons]; refine ⟨?_, ?_⟩
        · intro u hu
          simp only [List.mem_cons] at hu
          rcases hu with rfl | rfl | hu
          · omega
          · omega
          · have := hbound u hu; omega
        · rw [List.pairwise_cons]; refine ⟨?_, ?_⟩
          · intro u hu
            simp only [List.mem_cons] at hu
            rcases hu with rfl | hu
            · omega
            · have := hbound u hu; omega
          · rw [List.pairwise_cons]; refine ⟨?_, htail⟩
            intro u hu
            have := hbound u hu; omega
    exact hstep L hLsorted (fun x hx => (Finset.mem_sort (· ≤ ·)).mp hx)
  have hMnodup : M.Nodup := by
    have hstep : ∀ (xs : List ℕ), xs.Pairwise (· < ·) →
        (∀ x ∈ xs, x ∈ S) →
        (xs.flatMap (fun t => [t, t + 1, t + 2])).Nodup := by
      intro xs hxs hxsS
      induction xs with
      | nil => simp
      | cons a rest ih =>
        rw [List.pairwise_cons] at hxs
        have haS : a ∈ S := hxsS a (List.mem_cons_self)
        have hrestS : ∀ x ∈ rest, x ∈ S := fun x hx => hxsS x (List.mem_cons_of_mem a hx)
        have htail := ih hxs.2 hrestS
        change (a :: (a + 1) :: (a + 2) :: rest.flatMap (fun t => [t, t + 1, t + 2])).Nodup
        have hbound : ∀ u ∈ rest.flatMap (fun t => [t, t + 1, t + 2]), a + 3 ≤ u := by
          intro u hu
          rw [List.mem_flatMap] at hu
          rcases hu with ⟨t, ht, hut⟩
          have hsep := hSsep a haS t (hrestS t ht) (hxs.1 t ht)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hut
          rcases hut with rfl | rfl | rfl <;> omega
        rw [List.nodup_cons]; refine ⟨?_, ?_⟩
        · intro hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with h | h | h
          · omega
          · omega
          · have := hbound a h; omega
        · rw [List.nodup_cons]; refine ⟨?_, ?_⟩
          · intro hmem
            simp only [List.mem_cons] at hmem
            rcases hmem with h | h
            · omega
            · have := hbound (a + 1) h; omega
          · rw [List.nodup_cons]; refine ⟨?_, htail⟩
            intro hmem
            have := hbound (a + 2) hmem; omega
    exact hstep L hLsorted (fun x hx => (Finset.mem_sort (· ≤ ·)).mp hx)
  have hPerm : ((chainToJtilde J).sort (· ≤ ·)).Perm M := by
    refine (List.perm_ext_iff_of_nodup ((chainToJtilde J).sort_nodup (· ≤ ·)) hMnodup).mpr ?_
    intro u
    rw [Finset.mem_sort]
    simp only [chainToJtilde, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
      M, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨t, ht, h⟩
      exact ⟨t, (Finset.mem_sort (· ≤ ·)).mpr ht, h⟩
    · rintro ⟨t, ht, h⟩
      exact ⟨t, (Finset.mem_sort (· ≤ ·)).mp ht, h⟩
  exact hPerm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    ((chainToJtilde J).pairwise_sort (· ≤ ·)) hMsorted

private lemma flatMap_triple_getD (L : List ℕ) (i : ℕ) (hi : i < L.length) :
    (L.flatMap (fun t => [t, t + 1, t + 2])).getD (3 * i) 0 = L.getD i 0 := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero => simp
    | succ j =>
      have hj : j < rest.length := by simp at hi; omega
      have h3 : 3 * (j + 1) = 3 * j + 3 := by omega
      change (a :: (a + 1) :: (a + 2) :: rest.flatMap (fun t => [t, t + 1, t + 2])).getD (3 * (j + 1)) 0 =
        (a :: rest).getD (j + 1) 0
      rw [h3]
      simpa using ih j hj

lemma q0i_chainToJtilde {k B : ℕ} {J : Finset ℕ} (hJ : J ∈ chains k B) :
    GoldbachTypeI.q0i (chainToJtilde J) k = J.image (fun i => i - 1) := by
  obtain ⟨-, hLlen, -, -⟩ := sorted_sep_of_chains hJ
  set S := J.image (fun i => i - 1)
  set L := S.sort (· ≤ ·)
  ext t
  simp only [GoldbachTypeI.q0i, Finset.mem_image, Finset.mem_range]
  rw [list_sort_chainToJtilde hJ]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [flatMap_triple_getD L i (by omega)]
    have hlt : i < L.length := by omega
    rw [List.getD_eq_getElem L 0 hlt]
    exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlt)
  · intro ht
    have hmem : t ∈ L := (Finset.mem_sort (· ≤ ·)).mpr ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    refine ⟨i, by omega, ?_⟩
    rw [flatMap_triple_getD L i hi, List.getD_eq_getElem L 0 hi]

private lemma mem_q15_iff_exists_fun (x h : ℕ) (L : List ℕ) (hnd : L.Nodup) (a : ℕ) :
    a ∈ GoldbachVaughan.q15 x h L ↔
      ∃ f : ℕ → ℕ, (∀ j ∈ L, f j ∈ GoldbachTypeI.q02 x h j) ∧ (L.map f).prod = a := by
  induction L generalizing a with
  | nil =>
    simp only [GoldbachVaughan.q15, Finset.mem_singleton, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, List.map_nil, List.prod_nil, true_and, exists_const]
    exact eq_comm
  | cons j rest ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hjnot, hrestnd⟩ := hnd
    simp only [GoldbachVaughan.q15, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨⟨p, b⟩, ⟨hp, hb⟩, rfl⟩
      obtain ⟨g, hg, rfl⟩ := (ih hrestnd b).mp hb
      let f : ℕ → ℕ := fun u => if u = j then p else g u
      refine ⟨f, ?_, ?_⟩
      · intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hmem
        · simp [f, hp]
        · have hne : u ≠ j := fun heq => hjnot (heq ▸ hmem)
          simp [f, hne, hg u hmem]
      · simp only [List.map_cons, List.prod_cons, f, ite_true]
        congr 1
        have hmap : rest.map (fun u => if u = j then p else g u) = rest.map g := by
          apply List.map_congr_left
          intro u hu
          have hne : u ≠ j := fun heq => hjnot (heq ▸ hu)
          simp [hne]
        rw [hmap]
    · rintro ⟨f, hf, rfl⟩
      have hj : f j ∈ GoldbachTypeI.q02 x h j := hf j List.mem_cons_self
      have hrest : (rest.map f).prod ∈ GoldbachVaughan.q15 x h rest :=
        (ih hrestnd _).mpr ⟨f, fun u hu => hf u (List.mem_cons_of_mem j hu), rfl⟩
      exact ⟨(f j, (rest.map f).prod), ⟨hj, hrest⟩, by simp⟩

theorem AJ_eq_jx {k x : ℕ} {b : ℤ} {J : Finset ℕ} (hJ : J ∈ chains k (BOf x)) :
    AJ (lam0Of x) b J = GoldbachVaughan.jx x (Int.natAbs b) k (chainToJtilde J) := by
  have hge1 : ∀ i ∈ J, 1 ≤ i := by
    simp only [chains, Finset.mem_filter, Finset.mem_powersetCard] at hJ
    exact fun i hi => (Finset.mem_Icc.mp (hJ.1.1 hi)).1
  set S := J.image (fun i => i - 1)
  have hq0i : GoldbachTypeI.q0i (chainToJtilde J) k = S := q0i_chainToJtilde hJ
  set L := S.sort (· ≤ ·)
  have hLnd : L.Nodup := S.sort_nodup (· ≤ ·)
  have hLto : L.toFinset = S := by ext t; simp [L]
  have hLprod : ∀ g : ℕ → ℕ, (L.map g).prod = ∏ t ∈ S, g t := by
    intro g
    rw [← hLto, List.prod_toFinset g hLnd]
  have hinj : Set.InjOn (fun i : ℕ => i - 1) (J : Set ℕ) := by
    intro i hi j hj hij
    have hi1 := hge1 i hi
    have hj1 := hge1 j hj
    dsimp only at hij; omega
  ext a
  rw [GoldbachVaughan.jx, hq0i, mem_q15_iff_exists_fun x (Int.natAbs b) L hLnd a]
  simp only [AJ, Finset.mem_image, Fintype.mem_piFinset]
  constructor
  · rintro ⟨f, hf, rfl⟩
    let g : ℕ → ℕ := fun t => if ht : t + 1 ∈ J then f ⟨t + 1, ht⟩ else 1
    refine ⟨g, ?_, ?_⟩
    · intro t htL
      have htS : t ∈ S := (Finset.mem_sort (· ≤ ·)).mp htL
      rcases Finset.mem_image.mp htS with ⟨i, hi, rfl⟩
      have hi1 := hge1 i hi
      have hsub : i - 1 + 1 = i := by omega
      have hmem : i - 1 + 1 ∈ J := hsub ▸ hi
      have hg : g (i - 1) = f ⟨i, hi⟩ := by
        dsimp only [g]
        rw [dif_pos hmem]
        congr 1; exact Subtype.ext hsub
      rw [hg, ← markP_eq_q02 x b i hi1]
      exact hf ⟨i, hi⟩
    · rw [hLprod g, Finset.prod_image hinj]
      rw [← Finset.prod_attach J (fun i => g (i - 1))]
      apply Finset.prod_congr rfl
      intro j _
      have hj1 := hge1 j.1 j.2
      have hsub : j.1 - 1 + 1 = j.1 := by omega
      have hmem : j.1 - 1 + 1 ∈ J := hsub ▸ j.2
      dsimp only [g]
      rw [dif_pos hmem]
      congr 1; exact Subtype.ext hsub
  · rintro ⟨g, hg, rfl⟩
    let f : ↥J → ℕ := fun j => g (j.1 - 1)
    refine ⟨f, ?_, ?_⟩
    · intro j
      have hj1 := hge1 j.1 j.2
      rw [markP_eq_q02 x b j.1 hj1]
      have hmem : j.1 - 1 ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem _ j.2)
      exact hg (j.1 - 1) hmem
    · rw [hLprod g, Finset.prod_image hinj, ← Finset.prod_attach J (fun i => g (i - 1))]
      rfl

/-! ## Eventual admissibility of `AJ (lam0Of x) b J` -/

lemma ev_admA_AJ (k : ℕ) (hk : 1 ≤ k) (b : ℤ) (hb : b ≠ 0) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ J ∈ chains k (BOf x),
      AdmA ((3 : ℝ) ^ k) b x (AJ (lam0Of x) b J) := by
  have hGRH : GoldbachQuasiRh.q7f (1 / 2) := GoldbachSubexp.grh_half
  obtain ⟨x_rec, hx_rec16, hrec⟩ := GoldbachTypeI.q56 (by norm_num) (by norm_num) hGRH
  have hh1 : 1 ≤ Int.natAbs b := Int.natAbs_pos.mpr hb
  -- Threshold so that log x < exp((log x)^(1/10)) and (log x)^(1/5) ≤ (log x)^(3/10)
  have hev : ∀ᶠ L : ℝ in atTop, 16 ≤ L ∧ L < Real.exp (L ^ (1 / 10 : ℝ)) := by
    have hlim : Tendsto (fun t : ℝ => t ^ (10 : ℕ) / Real.exp t) atTop (nhds 0) := by
      have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 10
      refine h1.congr' (Filter.eventually_atTop.mpr ⟨1, fun t _ => ?_⟩)
      dsimp only
      rw [Real.exp_neg, div_eq_mul_inv]
    have hcomp : Tendsto (fun L : ℝ => (L ^ (1 / 10 : ℝ)) ^ (10 : ℕ) / Real.exp (L ^ (1 / 10 : ℝ)))
        atTop (nhds 0) := hlim.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10))
    filter_upwards [eventually_ge_atTop (16 : ℝ),
      hcomp.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with L hL16 hlt
    refine ⟨hL16, ?_⟩
    have hLpos : 0 < L := by linarith
    have hpow : (L ^ (1 / 10 : ℝ)) ^ (10 : ℕ) = L := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; norm_num
    rw [hpow, div_lt_one (Real.exp_pos _)] at hlt
    exact hlt
  have htend : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨x_L, hx_L⟩ := eventually_atTop.mp (htend.eventually hev)
  refine ⟨max (max x_rec x_L) (Int.natAbs b + 16), fun x hx J hJ => ?_⟩
  have hxrec : x_rec ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxL : x_L ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxb : Int.natAbs b + 16 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : 1 ≤ x := by omega
  have hhx2 : Int.natAbs b ≤ x ^ 2 := by nlinarith
  obtain ⟨hL16, hLexp⟩ := hx_L x hxL
  have hLpos : 0 < Real.log (x : ℝ) := by linarith
  have hJtilde := chainToJtilde_mem hk hJ
  have hJsub : chainToJtilde J ⊆ Finset.range (GoldbachTypeI.q6j x) :=
    (Finset.mem_powersetCard.mp hJtilde).1
  have hJcard : (chainToJtilde J).card = 3 * k :=
    (Finset.mem_powersetCard.mp hJtilde).2
  have hq0i_sub : GoldbachTypeI.q0i (chainToJtilde J) k ⊆ Finset.range (GoldbachTypeI.q6j x) :=
    (GoldbachTypeI.q5m hJcard).trans hJsub
  have hq0i_card : (GoldbachTypeI.q0i (chainToJtilde J) k).card = k :=
    GoldbachTypeI.qb3 hJcard
  rw [AJ_eq_jx hJ]
  set L := (GoldbachTypeI.q0i (chainToJtilde J) k).sort (· ≤ ·)
  have hLnd : L.Nodup := Finset.sort_nodup _ _
  constructor
  · intro a ha
    have hv := GoldbachVaughan.q1v hx1 hLnd a ha
    refine ⟨hv.1, hv.2.1, hv.2.2.1, fun p hp => ?_⟩
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hpa := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨j, hjL, hpq⟩ := hv.2.2.2.2 p hpP hpa
    have hjlt : j < GoldbachTypeI.q6j x :=
      Finset.mem_range.mp (hq0i_sub ((Finset.mem_sort (· ≤ ·)).mp hjL))
    have hpIoc := (Finset.mem_filter.mp hpq).1
    rw [Finset.mem_Ioc] at hpIoc
    have hlo : Real.exp (GoldbachTypeI.q12 x j) < (p : ℝ) :=
      (Nat.floor_lt (Real.exp_pos _).le).mp hpIoc.1
    have hhi : (p : ℝ) ≤ Real.exp (2 * GoldbachTypeI.q12 x j) :=
      (Nat.le_floor_iff (Real.exp_pos _).le).mp hpIoc.2
    constructor
    · have h12 : Real.log (x : ℝ) ^ (1 / 10 : ℝ) ≤ GoldbachTypeI.q12 x j := by
        unfold GoldbachTypeI.q12
        have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        nlinarith [Real.rpow_nonneg hLpos.le (1 / 10 : ℝ)]
      exact lt_trans hLexp (lt_of_le_of_lt (Real.exp_le_exp.mpr h12) hlo)
    · have hj1 : (j + 1 : ℕ) ≤ GoldbachTypeI.q6j x := hjlt
      have h2j1 : (2 : ℝ) ^ (j + 1) ≤ Real.log (x : ℝ) ^ (1 / 10 : ℝ) := by
        have hfl : ((j + 1 : ℕ) : ℝ) ≤ (1 / 10 : ℝ) * Real.log (Real.log (x : ℝ)) / Real.log 2 := by
          have h1 : ((j + 1 : ℕ) : ℝ) ≤ (GoldbachTypeI.q6j x : ℝ) := by exact_mod_cast hj1
          have hnn : 0 ≤ (1 / 10 : ℝ) * Real.log (Real.log (x : ℝ)) / Real.log 2 := by
            have hll : 0 ≤ Real.log (Real.log (x : ℝ)) := Real.log_nonneg (by linarith)
            have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
            positivity
          exact h1.trans (Nat.floor_le hnn)
        have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hmul : ((j + 1 : ℕ) : ℝ) * Real.log 2 ≤ (1 / 10 : ℝ) * Real.log (Real.log (x : ℝ)) :=
          (le_div_iff₀ hl2).mp hfl
        calc (2 : ℝ) ^ (j + 1) = (Real.exp (Real.log 2)) ^ (j + 1) := by
              rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          _ = Real.exp (((j + 1 : ℕ) : ℝ) * Real.log 2) := (Real.exp_nat_mul (Real.log 2) (j + 1)).symm
          _ ≤ Real.exp ((1 / 10 : ℝ) * Real.log (Real.log (x : ℝ))) := Real.exp_le_exp.mpr hmul
          _ = Real.log (x : ℝ) ^ (1 / 10 : ℝ) := by
              rw [Real.rpow_def_of_pos hLpos, mul_comm]
      have h2q12 : 2 * GoldbachTypeI.q12 x j ≤ Real.log (x : ℝ) ^ (3 / 10 : ℝ) := by
        have heq : 2 * GoldbachTypeI.q12 x j = (2 : ℝ) ^ (j + 1) * Real.log (x : ℝ) ^ (1 / 10 : ℝ) := by
          unfold GoldbachTypeI.q12; rw [pow_succ']; ring
        rw [heq]
        calc (2 : ℝ) ^ (j + 1) * Real.log (x : ℝ) ^ (1 / 10 : ℝ)
            ≤ Real.log (x : ℝ) ^ (1 / 10 : ℝ) * Real.log (x : ℝ) ^ (1 / 10 : ℝ) :=
              mul_le_mul_of_nonneg_right h2j1 (Real.rpow_nonneg hLpos.le _)
          _ = Real.log (x : ℝ) ^ (1 / 5 : ℝ) := by
              rw [← Real.rpow_add hLpos]; norm_num
          _ ≤ Real.log (x : ℝ) ^ (3 / 10 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      exact hhi.trans (Real.exp_le_exp.mpr h2q12)
  · unfold GoldbachVaughan.jx
    rw [GoldbachVaughan.qco hx1 hLnd]
    have hprod_le : (L.map (fun j => ∑ p ∈ GoldbachTypeI.q02 x (Int.natAbs b) j, (1 / (p : ℝ)))).prod ≤
        (3 : ℝ) ^ L.length := by
      have hgen : ∀ (xs : List ℕ), (∀ j ∈ xs, j < GoldbachTypeI.q6j x) →
          (xs.map (fun j => ∑ p ∈ GoldbachTypeI.q02 x (Int.natAbs b) j, (1 / (p : ℝ)))).prod ≤
            (3 : ℝ) ^ xs.length := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons j rest ih =>
          simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
          have hj := hrec x (Int.natAbs b) hxrec hh1 hhx2 j (hxs j List.mem_cons_self)
          have hnn : 0 ≤ (rest.map (fun j => ∑ p ∈ GoldbachTypeI.q02 x (Int.natAbs b) j, (1 / (p : ℝ)))).prod := by
            apply List.prod_nonneg
            intro r hr
            rcases List.mem_map.mp hr with ⟨j', _, rfl⟩
            exact Finset.sum_nonneg (fun _ _ => by positivity)
          exact mul_le_mul hj.2 (ih (fun j' hj' => hxs j' (List.mem_cons_of_mem j hj'))) hnn (by norm_num)
      exact hgen L (fun j hj => Finset.mem_range.mp (hq0i_sub ((Finset.mem_sort (· ≤ ·)).mp hj)))
    have hLlen : L.length = k := by rw [Finset.length_sort, hq0i_card]
    rwa [hLlen] at hprod_le

end

end KcSatheShift
