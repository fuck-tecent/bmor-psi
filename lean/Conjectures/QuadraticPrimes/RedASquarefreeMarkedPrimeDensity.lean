import Mathlib
import Conjectures.QuadraticPrimes.LeventFixedACrtDensity
import Conjectures.QuadraticPrimes.LeventRootCardSplitting
import Conjectures.QuadraticPrimes.SieveSquareTail

namespace Conjectures.QuadraticPrimes

open Finset Filter

namespace SquarefreeMarkedDensity

private def value (k : ℕ) : ℕ := 4 * k ^ 2 + 1

private def markedPrimes (X : ℕ) : Finset ℕ :=
  (range X).filter fun p => p.Prime ∧ p % 4 = 1 ∧ 2 * X < p ^ 5 ∧ p ^ 4 < X

private def block (X : ℕ) : Finset ℕ := Ioc (X / 2) X

private def hits (X m : ℕ) : Finset ℕ := (block X).filter fun k => m ∣ value k

private def roots (m : ℕ) : Finset ℕ := (range m).filter fun k => m ∣ value k

private def squareRoots (m : ℕ) : Finset ℕ := (range m).filter fun k => m ∣ k ^ 2 + 1

private theorem value_modEq {m x y : ℕ} (h : Nat.ModEq m x y) :
    Nat.ModEq m (value x) (value y) :=
  ((h.pow 2).mul_left 4).add_right 1

private theorem two_mul_value (x : ℕ) : (2 * x) ^ 2 + 1 = value x := by
  unfold value
  ring

private theorem roots_card_odd {m : ℕ} (hm : Odd m) : (roots m).card = (squareRoots m).card := by
  obtain ⟨t, ht⟩ := hm
  have hm0 : 0 < m := by omega
  have hcop : Nat.Coprime m 2 := by
    apply (Nat.prime_two.coprime_iff_not_dvd.2 _).symm
    omega
  apply Finset.card_bij (fun r _ => (2 * r) % m)
  · intro r hr
    have hd := (mem_filter.mp hr).2
    have hm' := ((Nat.mod_modEq (2 * r) m).pow 2).add_right 1
    rw [← two_mul_value] at hd
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm0), (hm'.dvd_iff (dvd_refl m)).mpr hd⟩
  · intro r hr s hs hrs
    exact (Nat.ModEq.cancel_left_of_coprime hcop hrs).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp hr).1) (mem_range.mp (mem_filter.mp hs).1)
  · intro s hs
    let r := ((t + 1) * s) % m
    have hred : Nat.ModEq m (2 * r) s := calc
      _ ≡ 2 * ((t + 1) * s) [MOD m] := (Nat.mod_modEq _ _).mul_left _
      _ = m * s + s := by rw [ht]; ring
      _ ≡ s [MOD m] := Nat.ModEq.modulus_mul_add
    have hroot : m ∣ value r := by
      rw [← two_mul_value]
      exact (((hred.pow 2).add_right 1).dvd_iff (dvd_refl m)).mpr (mem_filter.mp hs).2
    exact ⟨r, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm0), hroot⟩,
      (show (2 * r) % m = s % m from hred).trans
        (Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hs).1))⟩

private theorem hit_count_lower {X m : ℕ} (hm : 0 < m) :
    (X / m - (X / 2 / m + 1)) * (roots m).card ≤ (hits X m).card := by
  let slots := Ico (X / 2 / m + 1) (X / m)
  let src := slots ×ˢ roots m
  let f : ℕ × ℕ → ℕ := fun p => p.1 * m + p.2
  have hcard : src.card = (X / m - (X / 2 / m + 1)) * (roots m).card := by
    simp only [src, slots, card_product, Nat.card_Ico]
  rw [← hcard]
  have hdecoded (p : ℕ × ℕ) (hp : p ∈ src) :
      (f p / m, f p % m) = p := by
    have hr := mem_range.mp (mem_filter.mp (mem_product.mp hp).2).1
    obtain ⟨i, r⟩ := p
    change ((i * m + r) / m, (i * m + r) % m) = (i, r)
    rw [Nat.mul_comm i m, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  apply Finset.card_le_card_of_injOn f
  · intro p hp
    obtain ⟨hslot, hroot⟩ := mem_product.mp hp
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hslot
    obtain ⟨hr, hd⟩ := mem_filter.mp hroot
    have hxlo : X / 2 < f p := by
      have hh := (Nat.div_lt_iff_lt_mul hm).1 (show X / 2 / m < p.1 by omega)
      exact hh.trans_le (Nat.le_add_right _ _)
    have hxhi : f p ≤ X := by
      have hh := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hhi)
      have hdiv := Nat.div_mul_le_self X m
      rw [Nat.succ_mul] at hh
      have hr' := mem_range.mp hr
      change p.1 * m + p.2 ≤ X
      omega
    have hmods : Nat.ModEq m (f p) p.2 := by
      have h := congrArg Prod.snd (hdecoded p hp)
      exact h.trans (Nat.mod_eq_of_lt (mem_range.mp hr)).symm
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hxlo, hxhi⟩, ((value_modEq hmods).dvd_iff (dvd_refl m)).mpr hd⟩
  · intro p hp q hq he
    rw [← hdecoded p hp, ← hdecoded q hq, he]

private theorem hit_count_upper {X m : ℕ} (hm : 0 < m) :
    (hits X m).card ≤ (X / m + 1 - X / 2 / m) * (roots m).card := by
  let f := fun k : ℕ => (k / m, k % m)
  let dst := Icc (X / 2 / m) (X / m) ×ˢ roots m
  have hcard : dst.card = (X / m + 1 - X / 2 / m) * (roots m).card := by
    simp only [dst, card_product, Nat.card_Icc,
      Nat.sub_add_comm (Nat.div_le_div_right (Nat.div_le_self X 2))]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn f
  · intro k hk
    obtain ⟨⟨hlo, hhi⟩, hd⟩ := (mem_filter.mp hk).imp_left mem_Ioc.mp
    refine mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.div_le_div_right hlo.le, Nat.div_le_div_right hhi⟩,
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm), ?_⟩⟩
    exact ((value_modEq (Nat.mod_modEq k m)).dvd_iff (dvd_refl m)).mpr hd
  · intro k _ l _ he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    exact (Nat.mod_add_div k m).symm.trans (by rw [show k / m = l / m from h1,
      show k % m = l % m from h2, Nat.mod_add_div])

private theorem hit_count_bounds {X m : ℕ} (hm : 0 < m) :
    (((X - X / 2 : ℕ) : ℝ) / m - 2) * (roots m).card ≤ ((hits X m).card : ℝ) ∧
    ((hits X m).card : ℝ) ≤ (((X - X / 2 : ℕ) : ℝ) / m + 2) * (roots m).card := by
  have hlX : X / 2 ≤ X := Nat.div_le_self _ _
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hfloor (n : ℕ) : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / m ∧
      (n : ℝ) / m < ((n / m : ℕ) : ℝ) + 1 := by
    have h1 := Nat.div_mul_le_self n m
    have h2 := (Nat.div_lt_iff_lt_mul hm).1 (Nat.lt_succ_self (n / m))
    exact ⟨(le_div_iff₀ hmr).2 (by exact_mod_cast h1),
      (div_lt_iff₀ hmr).2 (by exact_mod_cast h2)⟩
  have hsub : ((X - X / 2 : ℕ) : ℝ) / m = (X : ℝ) / m - ((X / 2 : ℕ) : ℝ) / m := by
    rw [Nat.cast_sub hlX, sub_div]
  rw [hsub]
  have hlo := hit_count_lower (X := X) hm
  have hhi := hit_count_upper (X := X) hm
  have hdiv : X / 2 / m ≤ X / m := Nat.div_le_div_right hlX
  constructor
  · refine (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)).trans
      (by exact_mod_cast hlo : (((X / m - (X / 2 / m + 1) : ℕ) : ℝ) * (roots m).card) ≤ (hits X m).card)
    by_cases hle : X / 2 / m + 1 ≤ X / m
    · rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
      linarith [(hfloor X).2, (hfloor (X / 2)).1]
    · simp only [Nat.sub_eq_zero_of_le (le_of_not_ge hle), Nat.cast_zero]
      have he : X / 2 / m = X / m := by omega
      have hllo := (hfloor (X / 2)).1
      rw [he] at hllo
      linarith [(hfloor X).2, hllo]
  · refine (by exact_mod_cast hhi :
      ((hits X m).card : ℝ) ≤ ((X / m + 1 - X / 2 / m : ℕ) : ℝ) * (roots m).card).trans
        (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    rw [Nat.cast_sub (hdiv.trans (Nat.le_succ _)), Nat.cast_succ]
    linarith [(hfloor X).1, (hfloor (X / 2)).2]

private def splitPrimes (l u : ℕ) : Finset ℕ :=
  (Ioc l u).filter fun p => p.Prime ∧ p % 4 = 1

private noncomputable def splitTheta (u : ℕ) : ℝ := ∑ p ∈ splitPrimes 0 u, Real.log (p : ℝ)

private theorem splitTheta_eventually :
    ∃ N : ℕ, ∀ n ≥ N, (49 / 100 : ℝ) * n ≤ splitTheta n ∧ splitTheta n ≤ (51 / 100 : ℝ) * n := by
  have hpnt := Chebyshev.tendsto_sum_log_prime_modEq_div_atTop (q := 4) (a := 1) (by decide)
  rw [show Nat.totient 4 = 2 by decide] at hpnt
  have hlim : Tendsto (fun n : ℕ => splitTheta n / n) atTop (nhds (1 / 2 : ℝ)) := by
    convert hpnt.comp (tendsto_natCast_atTop_atTop (R := ℝ)) using 1
    · funext n
      dsimp [splitTheta, splitPrimes, Function.comp_def]
      congr 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext p
      simp only [mem_filter, mem_Ioc, Nat.ModEq, Nat.reduceMod, Nat.floor_natCast]
    · norm_num
  have hev := hlim.eventually (Ioo_mem_nhds (show (49 / 100 : ℝ) < 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) < 51 / 100 by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast
    ((by decide : 0 < 1).trans_le ((le_max_right N 1).trans hn))
  have hh := hN n ((le_max_left N 1).trans hn)
  exact ⟨((lt_div_iff₀ hnpos).1 hh.1).le, ((div_lt_iff₀ hnpos).1 hh.2).le⟩

private theorem splitTheta_add_interval {l u : ℕ} (hlu : l ≤ u) :
    splitTheta l + (∑ p ∈ splitPrimes l u, Real.log (p : ℝ)) = splitTheta u := by
  have hd : Disjoint (splitPrimes 0 l) (splitPrimes l u) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (mem_Ioc.mp (mem_filter.mp hq).1).1.not_ge (mem_Ioc.mp (mem_filter.mp hp).1).2
  have he : splitPrimes 0 l ∪ splitPrimes l u = splitPrimes 0 u := by
    ext p
    simp only [splitPrimes, mem_union, mem_filter, mem_Ioc]
    constructor <;> intro h
    · rcases h with ⟨⟨h₀, hl⟩, hp⟩ | ⟨⟨hl, hu⟩, hp⟩
      · exact ⟨⟨h₀, hl.trans hlu⟩, hp⟩
      · exact ⟨⟨(Nat.zero_le l).trans_lt hl, hu⟩, hp⟩
    · rcases h with ⟨⟨h₀, hu⟩, hp⟩
      by_cases hl : p ≤ l
      · exact Or.inl ⟨⟨h₀, hl⟩, hp⟩
      · exact Or.inr ⟨⟨lt_of_not_ge hl, hu⟩, hp⟩
  unfold splitTheta
  conv_rhs => rw [← he, sum_union hd]

private theorem reciprocal_mass_one_band {N k L : ℕ}
    (hθ : ∀ n ≥ N, (49 / 100 : ℝ) * n ≤ splitTheta n ∧ splitTheta n ≤ (51 / 100 : ℝ) * n)
    (hk : N ≤ 2 ^ k) (hL : k + 1 ≤ L) :
    1 / (5 * (L : ℝ)) ≤ ∑ p ∈ splitPrimes (2 ^ k) (2 ^ (k + 1)), 1 / (p : ℝ) := by
  have hpow : (2 : ℕ) ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  have hlo := (hθ _ (hk.trans hpow)).1
  have hhi := (hθ _ hk).2
  have hsum := splitTheta_add_interval hpow
  have hmain : (47 / 100 : ℝ) * (2 : ℝ) ^ k ≤
      ∑ p ∈ splitPrimes (2 ^ k) (2 ^ (k + 1)), Real.log (p : ℝ) := by
    push_cast at hlo hhi
    rw [pow_succ] at hlo
    linarith
  have hLr : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hcap (p : ℕ) (hp : p ∈ splitPrimes (2 ^ k) (2 ^ (k + 1))) :
      Real.log (p : ℝ) ≤ ((2 : ℝ) ^ (k + 1) * L) * (1 / (p : ℝ)) := by
    have ⟨hloP, hhiP⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast ((Nat.zero_le _).trans_lt hloP)
    have hpr : (p : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hhiP
    have hlog2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    have hlog : Real.log (p : ℝ) ≤ L := calc
      _ ≤ Real.log ((2 : ℝ) ^ (k + 1)) := Real.log_le_log hp0 hpr
      _ = (k + 1 : ℕ) * Real.log 2 := Real.log_pow _ _
      _ ≤ ((k + 1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ _ := by simpa only [mul_one] using (show ((k + 1 : ℕ) : ℝ) ≤ L by exact_mod_cast hL)
    rw [mul_one_div, le_div_iff₀ hp0]
    exact (mul_le_mul_of_nonneg_right hlog hp0.le).trans (mul_comm (↑L : ℝ) (↑p : ℝ) ▸
      mul_le_mul_of_nonneg_right hpr hLr.le)
  have hmass := hmain.trans (Finset.sum_le_sum (fun p hp => hcap p hp))
  rw [← Finset.mul_sum] at hmass
  have hbase : (0 : ℝ) < 2 ^ k := by positivity
  have hcancel : (2 / 5 : ℝ) ≤ 2 * (L : ℝ) *
      (∑ p ∈ splitPrimes (2 ^ k) (2 ^ (k + 1)), 1 / (p : ℝ)) := by
    apply le_of_mul_le_mul_left _ hbase
    rw [pow_succ] at hmass
    nlinarith only [hmass, hbase]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 5 * (L : ℝ))]
  linarith only [hcancel]

private theorem marked_reciprocal_mass :
    ∃ N : ℕ, ∀ X ≥ N, (1 / 200 : ℝ) ≤ ∑ p ∈ markedPrimes X, 1 / (p : ℝ) := by
  obtain ⟨N, hN⟩ := splitTheta_eventually
  refine ⟨2 ^ (max 200 (5 * N)), ?_⟩
  intro X hX
  let L := Nat.log 2 X
  have hlower : max 200 (5 * N) ≤ L := Nat.le_log_of_pow_le (by decide) hX
  have hL200 : 200 ≤ L := (le_max_left _ _).trans hlower
  have hLN : 5 * N ≤ L := (le_max_right _ _).trans hlower
  have hXpos : X ≠ 0 := (lt_of_lt_of_le (pow_pos (by decide : 0 < (2 : ℕ)) _) hX).ne'
  have hpL : 2 ^ L ≤ X := Nat.pow_log_le_self 2 hXpos
  have hXp : X < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) X
  let I := Ico (L / 5 + 2) (L / 4 - 1)
  let band := fun k : ℕ => splitPrimes (2 ^ k) (2 ^ (k + 1))
  have hsub : I.biUnion band ⊆ markedPrimes X := by
    intro p hp
    obtain ⟨k, hk, hp⟩ := mem_biUnion.mp hp
    obtain ⟨hkl, hku⟩ := mem_Ico.mp hk
    change p ∈ (Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun p => p.Prime ∧ p % 4 = 1) at hp
    obtain ⟨hpI, hprime, hsplit⟩ := mem_filter.mp hp
    obtain ⟨hpl, hpu⟩ := mem_Ioc.mp hpI
    have hlow : 2 * X < p ^ 5 := calc
      _ < 2 * 2 ^ (L + 1) := Nat.mul_lt_mul_of_pos_left hXp (by decide)
      _ = 2 ^ (L + 2) := by rw [pow_succ' 2 (L + 1)]
      _ ≤ (2 ^ k) ^ 5 := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
      _ < _ := Nat.pow_lt_pow_left hpl (by decide)
    have hhigh : p ^ 4 < X := calc
      _ ≤ (2 ^ (k + 1)) ^ 4 := Nat.pow_le_pow_left hpu _
      _ < 2 ^ L := by rw [← pow_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)
      _ ≤ _ := hpL
    have hpX : p < X := (Nat.le_self_pow (by decide : 4 ≠ 0) p).trans_lt hhigh
    exact mem_filter.mpr ⟨mem_range.mpr hpX, hprime, hsplit, hlow, hhigh⟩
  have hdisj : (I : Set ℕ).PairwiseDisjoint band := by
    intro k _ l _ hkl
    have aux (i j : ℕ) (hij : i < j) : Disjoint (band i) (band j) := by
      apply Finset.disjoint_left.mpr
      intro p hp hq
      have h1 := (mem_Ioc.mp (mem_filter.mp hp).1).2
      have h2 := (mem_Ioc.mp (mem_filter.mp hq).1).1
      exact h2.not_ge (h1.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    rcases lt_or_gt_of_ne hkl with h | h
    · exact aux _ _ h
    · exact (aux _ _ h).symm
  have hmass : ∑ k ∈ I, (1 / (5 * (L : ℝ))) ≤
      ∑ k ∈ I, ∑ p ∈ band k, 1 / (p : ℝ) := by
    apply Finset.sum_le_sum
    intro k hk
    obtain ⟨hkl, hku⟩ := mem_Ico.mp hk
    apply reciprocal_mass_one_band hN
    · exact (show N ≤ k by omega).trans k.lt_two_pow_self.le
    · omega
  have hcard : L ≤ 40 * I.card := by
    simp only [I, Nat.card_Ico]
    omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  calc
    _ ≤ ∑ k ∈ I, 1 / (5 * (L : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, le_div_iff₀ (by positivity)]
      have hh : (L : ℝ) ≤ 40 * (I.card : ℝ) := by exact_mod_cast hcard
      linarith
    _ ≤ _ := hmass
    _ = ∑ p ∈ I.biUnion band, 1 / (p : ℝ) := (Finset.sum_biUnion hdisj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

private def smallPrimes (Y : ℕ) : Finset ℕ :=
  (Icc 5 Y).filter Nat.Prime

private def goodFor (X Y q : ℕ) : Finset ℕ :=
  (hits X q).filter fun k => ∀ p ∈ smallPrimes Y, ¬ p ^ 2 ∣ value k

private theorem reciprocal_square_sum_smallPrimes (Y : ℕ) :
    (∑ p ∈ smallPrimes Y, 1 / (p : ℝ) ^ 2) ≤ 1 / 4 := by
  have hstep (p : ℕ) (hp : 5 ≤ p) :
      1 / (p : ℝ) ^ 2 ≤ 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) := by
    have h₁ : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
    have hv : (0 : ℝ) < p := by linarith
    have he : 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) = 1 / (((p : ℝ) - 1) * p) := by
      field_simp
      ring
    rw [he]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have htel (z : ℕ) (hz : 4 ≤ z) :
      (∑ p ∈ Icc 5 z, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ))) = 1 / 4 - 1 / (z : ℝ) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hz
    induction t with
    | zero => simp
    | succ t ih =>
      have hstep : Icc 5 (4 + t.succ) = insert (4 + t + 1) (Icc 5 (4 + t)) := by
        ext p
        simp only [mem_Icc, mem_insert]
        omega
      rw [hstep, sum_insert (by simp), ih (by omega)]
      push_cast
      rw [add_sub_cancel_right]
      ring
  by_cases hY : 4 ≤ Y
  · calc
      _ ≤ ∑ p ∈ Icc 5 Y, 1 / (p : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ ∑ p ∈ Icc 5 Y, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) :=
        Finset.sum_le_sum (fun p hp => hstep p (mem_Icc.mp hp).1)
      _ ≤ _ := by
        rw [htel Y hY]
        exact sub_le_self _ (by positivity)
  · have hemp : Icc 5 Y = ∅ := Icc_eq_empty_of_lt (by omega)
    simp [smallPrimes, hemp]

private theorem roots_count_prime {q : ℕ} (hq : q.Prime) (h₄ : q % 4 = 1) :
    (roots q).card = 2 := by
  have hq₂ : q ≠ 2 := by omega
  rw [roots_card_odd (hq.odd_of_ne_two hq₂)]
  have h := LeventRootCardSplitting q hq
  simpa only [squareRoots, ite_eq_right hq₂, ite_eq_left h₄] using h

private theorem joint_roots_count {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp₅ : 5 ≤ p) (hq₄ : q % 4 = 1) (hne : q ≠ p) :
    (roots (q * p ^ 2)).card ≤ 4 := by
  have hqp : Nat.Coprime q (p ^ 2) := ((Nat.coprime_primes hq hp).2 hne).pow_right 2
  have hoddq := hq.odd_of_ne_two (show q ≠ 2 by omega)
  have hoddp := hp.odd_of_ne_two (show p ≠ 2 by omega)
  rw [roots_card_odd (hoddq.mul (hoddp.pow))]
  have hf : (squareRoots (q * p ^ 2)).card =
      (squareRoots q).card * (squareRoots (p ^ 2)).card :=
    LeventFixedACrtDensity 1 q (p ^ 2) hq.pos (pow_pos hp.pos _) hqp
  rw [hf, ← roots_card_odd hoddq, roots_count_prime hq hq₄]
  exact Nat.mul_le_mul_left _ (SieveSquareTail_aux.roots_sq_le_two p hp (by omega))

private theorem goodFor_lower {X Y q : ℕ} (hq : q.Prime) (hq₄ : q % 4 = 1) (hqY : Y < q) :
    ((X - X / 2 : ℕ) : ℝ) / q - (4 + 8 * (Y : ℝ)) ≤ ((goodFor X Y q).card : ℝ) := by
  classical
  let W : ℝ := ((X - X / 2 : ℕ) : ℝ)
  let bad := (hits X q).filter fun k => ¬ ∀ p ∈ smallPrimes Y, ¬ p ^ 2 ∣ value k
  have hpair : (goodFor X Y q).card + bad.card = (hits X q).card :=
    Finset.card_filter_add_card_filter_not _
  have hbad : bad ⊆ (smallPrimes Y).biUnion fun p => hits X (q * p ^ 2) := by
    intro k hk
    obtain ⟨hkHit, hkBad⟩ := mem_filter.mp hk
    push Not at hkBad
    obtain ⟨p, hp, hpk⟩ := hkBad
    obtain ⟨hblock, hqk⟩ := mem_filter.mp hkHit
    obtain ⟨hp_range, hpprime⟩ := mem_filter.mp hp
    have hpq := (mem_Icc.mp hp_range).2.trans_lt hqY
    have hc := ((Nat.coprime_primes hq hpprime).2 hpq.ne.symm).pow_right 2
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hblock, hc.mul_dvd_of_dvd_of_dvd hqk hpk⟩⟩
  have hbound (p : ℕ) (hp : p ∈ smallPrimes Y) :
      ((hits X (q * p ^ 2)).card : ℝ) ≤ 4 * (W / q) * (1 / (p : ℝ) ^ 2) + 8 := by
    obtain ⟨hp_range, hpprime⟩ := mem_filter.mp hp
    obtain ⟨hp₅, hpY⟩ := mem_Icc.mp hp_range
    have hroots := joint_roots_count hpprime hq hp₅ hq₄ (ne_of_gt (hpY.trans_lt hqY))
    have hpos := mul_pos hq.pos (pow_pos hpprime.pos 2)
    calc
      _ ≤ (W / ((q * p ^ 2 : ℕ) : ℝ) + 2) * ((roots (q * p ^ 2)).card : ℝ) :=
        (hit_count_bounds hpos).2
      _ ≤ (W / ((q * p ^ 2 : ℕ) : ℝ) + 2) * 4 :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hroots) (by dsimp [W]; positivity)
      _ = _ := by
        push_cast
        have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpprime.ne_zero
        have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
        field_simp
        ring
  have hCard : ((smallPrimes Y).card : ℝ) ≤ Y := by
    have h : (smallPrimes Y).card ≤ Y := by
      unfold smallPrimes
      calc
        _ ≤ (Icc 5 Y).card := Finset.card_filter_le _ _
        _ ≤ Y := by rw [Nat.card_Icc]; omega
    exact_mod_cast h
  have hbad_bound : (bad.card : ℝ) ≤ W / q + 8 * (Y : ℝ) := calc
    _ ≤ ∑ p ∈ smallPrimes Y, ((hits X (q * p ^ 2)).card : ℝ) := by
      exact_mod_cast ((Finset.card_le_card hbad).trans Finset.card_biUnion_le)
    _ ≤ ∑ p ∈ smallPrimes Y, (4 * (W / q) * (1 / (p : ℝ) ^ 2) + 8) :=
      Finset.sum_le_sum hbound
    _ = 4 * (W / q) * (∑ p ∈ smallPrimes Y, 1 / (p : ℝ) ^ 2) + 8 * (smallPrimes Y).card := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm (↑(smallPrimes Y).card : ℝ) 8]
    _ ≤ 4 * (W / q) * (1 / 4) + 8 * Y := add_le_add
      (mul_le_mul_of_nonneg_left (reciprocal_square_sum_smallPrimes Y) (by dsimp [W]; positivity))
      (mul_le_mul_of_nonneg_left hCard (by norm_num))
    _ = _ := by ring
  have hmain := (hit_count_bounds (X := X) hq.pos).1
  rw [roots_count_prime hq hq₄, Nat.cast_ofNat] at hmain
  have hpair' : ((goodFor X Y q).card : ℝ) + bad.card = (hits X q).card := by exact_mod_cast hpair
  change _ ≤ ((goodFor X Y q).card : ℝ)
  change (W / q - 2) * 2 ≤ ((hits X q).card : ℝ) at hmain
  linarith only [hpair', hmain, hbad_bound]

private def cleanSmall (Y k : ℕ) : Prop := ∀ p ∈ smallPrimes Y, ¬ p ^ 2 ∣ value k

private noncomputable def goodSmall (X Y : ℕ) : Finset ℕ := by
  classical
  exact (block X).filter fun k => (∃ q ∈ markedPrimes X, q ∣ value k) ∧ cleanSmall Y k

private theorem mem_goodSmall {X Y k : ℕ} :
    k ∈ goodSmall X Y ↔ k ∈ block X ∧ (∃ q ∈ markedPrimes X, q ∣ value k) ∧ cleanSmall Y k := by
  classical
  unfold goodSmall
  exact mem_filter

private theorem markedPrimes_card_le_sqrt (X : ℕ) : (markedPrimes X).card ≤ Nat.sqrt X := by
  have hs : markedPrimes X ⊆ Icc 1 (Nat.sqrt X) := by
    intro p hp
    obtain ⟨_, hprime, _, _, hpow⟩ := mem_filter.mp hp
    refine mem_Icc.mpr ⟨hprime.pos, Nat.le_sqrt'.mpr ?_⟩
    exact (Nat.pow_le_pow_right hprime.pos (by decide : 2 ≤ 4)).trans hpow.le
  exact (Finset.card_le_card hs).trans (by simp)

private theorem marked_divisors_card_le {X k : ℕ} (hX : 1 ≤ X) (hk : k ≤ X) :
    ((markedPrimes X).filter fun p => p ∣ value k).card ≤ 15 := by
  let D := (markedPrimes X).filter fun p => p ∣ value k
  have hval : 0 < value k := by unfold value; omega
  have hd : D ⊆ (value k).primeFactors := by
    intro p hp
    obtain ⟨hpM, hdv⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hpM).2.1, hdv, hval.ne'⟩
  have hprod : (∏ p ∈ D, p) ∣ value k :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hd).trans (Nat.prod_primeFactors_dvd _)
  have hlarge : (2 * X) ^ D.card ≤ (value k) ^ 5 := calc
    _ = ∏ p ∈ D, (2 * X) := by rw [prod_const]
    _ ≤ ∏ p ∈ D, p ^ 5 := Finset.prod_le_prod (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2.2.2.1.le)
    _ = (∏ p ∈ D, p) ^ 5 := Finset.prod_pow _ _ _
    _ ≤ _ := Nat.pow_le_pow_left (Nat.le_of_dvd hval hprod) _
  have hkval : value k ≤ (2 * X) ^ 3 := calc
    _ ≤ 4 * X ^ 2 + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _)) _
    _ ≤ 8 * X ^ 2 := by
      have h : 0 < X ^ 2 := pow_pos hX _
      omega
    _ ≤ 8 * X ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX (by decide))
    _ = _ := by ring
  have hb : 1 < 2 * X := by omega
  have hr := hlarge.trans (Nat.pow_le_pow_left hkval 5)
  rw [← pow_mul] at hr
  by_contra! h
  exact (not_lt_of_ge hr) (Nat.pow_lt_pow_right hb h)

private theorem goodFor_sum_le {X Y : ℕ} (hX : 1 ≤ X) :
    (∑ q ∈ markedPrimes X, (goodFor X Y q).card) ≤ 15 * (goodSmall X Y).card := by
  classical
  have expand (q : ℕ) : (goodFor X Y q).card =
      ∑ k ∈ block X, (if q ∣ value k ∧ cleanSmall Y k then 1 else 0) := by
    unfold goodFor hits cleanSmall
    simp only [filter_filter, card_eq_sum_ones, sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> rfl
  simp_rw [expand]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ k ∈ block X, (if (∃ q ∈ markedPrimes X, q ∣ value k) ∧ cleanSmall Y k then 15 else 0) := by
      apply Finset.sum_le_sum
      intro k hk
      by_cases h : (∃ q ∈ markedPrimes X, q ∣ value k) ∧ cleanSmall Y k
      · rw [ite_eq_left h]
        simp only [h.2, and_true]
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        exact marked_divisors_card_le hX (mem_Ioc.mp hk).2
      · rw [ite_eq_right h]
        apply Nat.le_of_eq
        apply Finset.sum_eq_zero
        intro q hq
        exact ite_eq_right (fun hq' => h ⟨⟨q, hq, hq'.1⟩, hq'.2⟩)
    _ = _ := by
      rw [← Finset.sum_filter]
      simp only [goodSmall, sum_const, smul_eq_mul, mul_comm]

private theorem goodSmall_lower (Y : ℕ) :
    ∃ N : ℕ, ∀ X ≥ N, (X : ℝ) / 12000 ≤ ((goodSmall X Y).card : ℝ) := by
  obtain ⟨N, hN⟩ := marked_reciprocal_mass
  let B := 4 + 8 * Y
  refine ⟨max N (max (Y ^ 5) ((800 * B) ^ 2)), ?_⟩
  intro X hX
  have hrec := hN X ((le_max_left _ _).trans hX)
  have hY : Y ^ 5 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hbig : (800 * B) ^ 2 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hXpos : 1 ≤ X := (show 0 < (800 * B) ^ 2 by dsimp [B]; positivity).trans_le hbig
  have hsqrt := Nat.le_sqrt'.mpr hbig
  have herr : ((B : ℕ) : ℝ) * ((markedPrimes X).card : ℝ) ≤ X / 800 := by
    have hn : 800 * (B * (markedPrimes X).card) ≤ X :=
      (by rw [← mul_assoc]; exact Nat.mul_le_mul hsqrt (markedPrimes_card_le_sqrt X) : _ ≤ _).trans
        ((Nat.le_sqrt.mp (le_refl (Nat.sqrt X))))
    have hr : (800 : ℝ) * (↑B * ↑(markedPrimes X).card) ≤ X := by exact_mod_cast hn
    linarith only [hr]
  let W : ℝ := ((X - X / 2 : ℕ) : ℝ)
  have hW : (X : ℝ) / 2 ≤ W := by
    have h : X ≤ 2 * (X - X / 2) := by omega
    have hr : (X : ℝ) ≤ 2 * W := by dsimp only [W]; exact_mod_cast h
    linarith only [hr]
  have hsum :
      W * (∑ q ∈ markedPrimes X, 1 / (q : ℝ)) - (B : ℝ) * (markedPrimes X).card ≤
        ∑ q ∈ markedPrimes X, ((goodFor X Y q).card : ℝ) := by
    rw [Finset.mul_sum, ← show (∑ _ ∈ markedPrimes X, (B : ℝ)) = (B : ℝ) * (markedPrimes X).card by
        rw [sum_const, nsmul_eq_mul, mul_comm], ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨_, hprime, hsplit, hlo, _⟩ := mem_filter.mp hq
    have hqY : Y < q := by
      by_contra! hh
      have hp := (Nat.pow_le_pow_left hh 5).trans hY
      omega
    have hs := goodFor_lower (X := X) hprime hsplit hqY
    simpa only [W, B, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_one_div] using hs
  have hinc : (X : ℝ) / 400 ≤ W * (∑ q ∈ markedPrimes X, 1 / (q : ℝ)) := calc
    _ = ((X : ℝ) / 2) * (1 / 200) := by ring
    _ ≤ W * (∑ q ∈ markedPrimes X, 1 / (q : ℝ)) :=
      mul_le_mul hW hrec (by norm_num) (by dsimp [W]; positivity)
  have hcard : (∑ q ∈ markedPrimes X, ((goodFor X Y q).card : ℝ)) ≤
      15 * ((goodSmall X Y).card : ℝ) := by exact_mod_cast goodFor_sum_le (Y := Y) hXpos
  linarith only [hinc, hsum, herr, hcard]

private theorem prime_divisor_value_ge_five {p k : ℕ} (hp : p.Prime) (hd : p ∣ value k) :
    5 ≤ p := by
  by_contra! hh
  have hp₂ := hp.two_le
  interval_cases p
  · unfold value at hd
    omega
  · have hr := ((value_modEq (Nat.mod_modEq k 3)).dvd_iff (dvd_refl 3)).mpr hd
    let r := k % 3
    have hlt : r < 3 := Nat.mod_lt _ (by decide)
    change 3 ∣ value r at hr
    interval_cases r <;> norm_num [value] at hr
  · exact (by decide : ¬ Nat.Prime 4) hp

private theorem eventual_tail_small {C : ℝ} (hC : 0 < C) :
    ∃ N : ℕ, ∀ X ≥ N, C * (X : ℝ) ^ (2 / 3 : ℝ) ≤ X / 48000 := by
  have hlim := (tendsto_rpow_neg_atTop (y := 1 / 3) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually
    (Iio_mem_nhds (show (0 : ℝ) < 1 / (48000 * C) by positivity)))
  refine ⟨max N 1, fun X hX => ?_⟩
  have hXpos : (0 : ℝ) < X := by exact_mod_cast
    ((by decide : 0 < 1).trans_le ((le_max_right N 1).trans hX))
  have he := hN X ((le_max_left _ _).trans hX)
  change (X : ℝ) ^ (-(1 / 3 : ℝ)) < 1 / (48000 * C) at he
  have hr : C * (X : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 / 48000 := by
    have hi := (lt_div_iff₀ (show (0 : ℝ) < 48000 * C by positivity)).1 he
    nlinarith only [hi]
  calc
    _ = C * (X : ℝ) ^ ((-(1 / 3 : ℝ)) + 1) := by norm_num
    _ = (C * (X : ℝ) ^ (-(1 / 3 : ℝ))) * (X : ℝ) := by
      rw [Real.rpow_add hXpos, Real.rpow_one, mul_assoc]
    _ ≤ (1 / 48000 : ℝ) * X := mul_le_mul_of_nonneg_right hr hXpos.le
    _ = _ := by ring

private theorem unrestricted_density :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ X ≥ N,
      (X : ℝ) / 24000 ≤ ((((block X).filter fun k =>
        Squarefree (value k) ∧ ∃ q ∈ markedPrimes X, q ∣ value k).card : ℕ) : ℝ) := by
  classical
  obtain ⟨C, hC, htail⟩ := SieveSquareTail
  let Y := max 5 ⌈48000 * C⌉₊
  have hY₅ : 5 ≤ Y := le_max_left _ _
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast ((by decide : 0 < 5).trans_le hY₅)
  have hCY : C / (Y : ℝ) ≤ 1 / 48000 := by
    have h : 48000 * C ≤ (Y : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 5 ⌈48000 * C⌉₊))
    rw [div_le_iff₀ hYpos]
    linarith
  obtain ⟨N₁, hN₁⟩ := goodSmall_lower Y
  obtain ⟨N₂, hN₂⟩ := eventual_tail_small hC
  refine ⟨max 3 (max N₁ N₂), le_max_left _ _, ?_⟩
  intro X hX
  have hx₃ : 3 ≤ X := (le_max_left _ _).trans hX
  have hx₁ : N₁ ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hx₂ : N₂ ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  let good := (goodSmall X Y).filter fun k => Squarefree (value k)
  let bad := (goodSmall X Y).filter fun k => ¬ Squarefree (value k)
  let flagged := (block X).filter fun k =>
    ((Ioc Y (2 * X)).filter fun p => p.Prime ∧ p ^ 2 ∣ value k).Nonempty
  have hpart : good.card + bad.card = (goodSmall X Y).card :=
    Finset.card_filter_add_card_filter_not _
  have hbad : bad ⊆ flagged := by
    intro k hk
    obtain ⟨hg, hsf⟩ := mem_filter.mp hk
    obtain ⟨hkX, _, hclean⟩ := mem_goodSmall.mp hg
    rw [Nat.squarefree_iff_prime_squarefree] at hsf
    push Not at hsf
    obtain ⟨p, hp, hpdiv⟩ := hsf
    have hpp : p ^ 2 ∣ value k := by simpa only [pow_two] using hpdiv
    have hp₅ := prime_divisor_value_ge_five hp (dvd_trans (dvd_mul_right p p) hpdiv)
    have hpY : Y < p := by
      by_contra! h
      exact hclean p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp₅, h⟩, hp⟩) hpp
    have hpX : p ≤ 2 * X := by
      by_contra! h
      have hb : p ^ 2 ≤ value k := Nat.le_of_dvd (by unfold value; omega) hpp
      have hpl : (2 * X + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) _
      have hk_le := Nat.pow_le_pow_left (mem_Ioc.mp hkX).2 2
      unfold value at hb
      nlinarith only [hb, hpl, hk_le, hx₃]
    exact mem_filter.mpr ⟨hkX, ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpY, hpX⟩, hp, hpp⟩⟩⟩
  have htail₁ : (flagged.card : ℝ) ≤ C * ((X : ℝ) / Y + (X : ℝ) ^ (2 / 3 : ℝ)) :=
    htail X Y (by omega) (by omega)
  have htail₂ : C * ((X : ℝ) / Y + (X : ℝ) ^ (2 / 3 : ℝ)) ≤ X / 24000 := by
    have hm : (X : ℝ) * (C / (Y : ℝ)) ≤ (X : ℝ) * (1 / 48000) :=
      mul_le_mul_of_nonneg_left hCY (Nat.cast_nonneg _)
    calc
      _ = (X : ℝ) * (C / (Y : ℝ)) + C * (X : ℝ) ^ (2 / 3 : ℝ) := by ring
      _ ≤ (X : ℝ) * (1 / 48000) + X / 48000 := add_le_add hm (hN₂ X hx₂)
      _ = _ := by ring
  have hbad₁ : (bad.card : ℝ) ≤ flagged.card := by exact_mod_cast (Finset.card_le_card hbad)
  have hpart' : (good.card : ℝ) + bad.card = (goodSmall X Y).card := by exact_mod_cast hpart
  have hgood : (X : ℝ) / 24000 ≤ good.card := by
    linarith only [hN₁ X hx₁, hpart', hbad₁, htail₁, htail₂]
  apply hgood.trans
  exact_mod_cast (Finset.card_le_card (show good ⊆ _ from by
    intro k hk
    obtain ⟨hg, hs⟩ := mem_filter.mp hk
    obtain ⟨hblock, hmark, _⟩ := mem_goodSmall.mp hg
    exact mem_filter.mpr ⟨hblock, hs, hmark⟩))

end SquarefreeMarkedDensity

open SquarefreeMarkedDensity in
theorem RedASquarefreeMarkedPrimeDensity : (by
  classical
  exact
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X ≥ X₀,
      c * (X : ℝ) ≤
        (((Finset.Ioc X (2*X)).filter (fun n =>
          Even n ∧ Squarefree (n^2+1) ∧ ∃ q : ℕ,
            q.Prime ∧ 2*X < q^5 ∧ q^4 < X ∧ q ∣ n^2+1)).card : ℝ)) := by
  classical
  obtain ⟨N, hN, h⟩ := unrestricted_density
  refine ⟨1 / 24000, by norm_num, N, hN, fun X hX => ?_⟩
  rw [one_div_mul_eq_div]
  apply (h X hX).trans
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn (fun k : ℕ => 2 * k)
  · intro k hk
    obtain ⟨hkI, hs, q, hq, hqdiv⟩ := mem_filter.mp hk
    obtain ⟨_, hqprime, _, hqlo, hqhi⟩ := mem_filter.mp hq
    obtain ⟨hkl, hku⟩ := mem_Ioc.mp hkI
    change 2 * k ∈ _
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ⟨k, by omega⟩, ?_, q,
      hqprime, hqlo, hqhi, ?_⟩
    · rwa [two_mul_value]
    · rwa [two_mul_value]
  · intro k _ l _ h
    change 2 * k = 2 * l at h
    omega

end Conjectures.QuadraticPrimes
