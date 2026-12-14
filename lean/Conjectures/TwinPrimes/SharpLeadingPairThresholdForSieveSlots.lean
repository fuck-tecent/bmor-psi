import Mathlib
import Conjectures.TwinPrimes.UniversalCapacityTestForOrderedFactors

namespace LeadingPairPacking

noncomputable section

open Finset

variable {n : ℕ}

private def front (n p : ℕ) : Finset (Fin n) :=
  univ.filter fun i => i.val < p

private def pref (v : Fin n → ℝ) (p : ℕ) : ℝ :=
  ∑ i ∈ front n p, v i

private lemma front_all : front n n = univ := by
  ext i
  simp [front]

private lemma front_card (i : Fin n) : (front n i.val).card = i.val := by
  have he : front n i.val = Iio i := by
    ext j
    simp [front]
  rw [he, Fin.card_Iio]

private lemma front_next (i : Fin n) :
    front n (i.val + 1) = insert i (front n i.val) := by
  ext j
  simp only [front, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
  omega

private lemma pref_next (v : Fin n → ℝ) (i : Fin n) :
    pref v (i.val + 1) = pref v i.val + v i := by
  unfold pref
  have hi : i ∉ front n i.val := by simp [front]
  rw [front_next, sum_insert hi, add_comm]

private lemma pref_mono {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) :
    Monotone (pref v) := by
  intro p q hpq
  unfold pref front
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hi).2 hpq⟩
  · exact fun i _ _ => (hv i).le

private lemma pref_lower {v : Fin n → ℝ} (ha : Antitone v) (i : Fin n) :
    (i.val : ℝ) * v i ≤ pref v i.val := by
  calc
    _ = ∑ _j ∈ front n i.val, v i := by
      rw [sum_const, front_card, nsmul_eq_mul]
    _ ≤ _ := by
      unfold pref
      apply sum_le_sum
      intro j hj
      have hji : j.val < i.val := (mem_filter.mp hj).2
      exact ha (Fin.le_iff_val_le_val.mpr hji.le)

private def load (v : Fin n → ℝ) (f : Fin n → Fin 3) (k : Fin 3) (i : Fin n) : ℝ :=
  if f i = k then v i else 0

private lemma load_total (v : Fin n → ℝ) (f : Fin n → Fin 3) (p : ℕ) :
    pref (load v f 0) p + pref (load v f 1) p + pref (load v f 2) p = pref v p := by
  unfold pref
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold load
  have cases3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases cases3 (f i) with h | h | h <;> simp +decide [h]

private lemma load_all (v : Fin n → ℝ) (f : Fin n → Fin 3) (k : Fin 3) :
    pref (load v f k) n = ∑ i, if f i = k then v i else 0 := by
  exact congrArg (fun s : Finset (Fin n) => ∑ i ∈ s, load v f k i) front_all

private lemma load_next (v : Fin n → ℝ) (f : Fin n → Fin 3) (i : Fin n)
    (a k : Fin 3) :
    pref (load v (fun j => if j = i then a else f j) k) (i.val + 1) =
      pref (load v f k) i.val + if a = k then v i else 0 := by
  rw [pref_next]
  refine congrArg₂ (fun a b : ℝ => a + b) ?_ ?_
  · unfold pref
    apply sum_congr rfl
    intro j hj
    have h : j ≠ i := by
      have hlt : j.val < i.val := (mem_filter.mp hj).2
      exact ne_of_lt (Fin.lt_def.mpr hlt)
    simp [load, h]
  · simp [load]

-- In the middle phase k counts the items placed in the middle.
private def middle (v : Fin n → ℝ) (p : ℕ) (s y : ℝ) : Prop :=
  ∃ k : ℕ, 3*y ≤ k*s ∧
    ∀ j : Fin n, p ≤ j.val → 3*v j ≤ s ∧ (k : ℝ)*v j ≤ y

private def good (v : Fin n → ℝ) (u : ℝ) (p : ℕ) (x y z : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x ≤ u ∧ y ≤ 4/15 ∧ u+z ≤ 2/5 ∧ u+y+z ≤ 3/5 ∧
    (1/5 ≤ y ∨ 1/3 ≤ u+z ∨
      (1/5 ≤ pref v 2 ∧ p ≤ 2 ∧ x = 0 ∧ z = 0) ∨
      (pref v 2 < 1/5 ∧ p ≤ 3 ∧ y = 0) ∨ middle v p (x+z) y)

private lemma grow_middle {v : Fin n → ℝ} (ha : Antitone v) (hv : ∀ i, 0 < v i)
    (i : Fin n) {s y : ℝ} (hs : 0 ≤ s) (hy : y < 1/5)
    (hb : s+y+2*v i ≤ 3/5) (hm : middle v i.val s y) :
    y+v i ≤ 4/15 ∧ middle v (i.val+1) s (y+v i) := by
  obtain ⟨k, hk, hj⟩ := hm
  obtain ⟨hi, hki⟩ := hj i le_rfl
  constructor
  · by_cases h : k ≤ 2
    · have h' : (k : ℝ) ≤ 2 := by exact_mod_cast h
      have hks := mul_le_mul_of_nonneg_right h' hs
      linarith
    · have h' : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
      have hki' := mul_le_mul_of_nonneg_right h' (hv i).le
      linarith
  · refine ⟨k+1, ?_, ?_⟩
    · rw [Nat.cast_add, Nat.cast_one, add_mul]
      linarith
    · intro j h
      obtain ⟨h₁, h₂⟩ := hj j (by omega)
      have hji := ha (show i ≤ j from Fin.le_iff_val_le_val.mpr (by omega))
      refine ⟨h₁, ?_⟩
      rw [Nat.cast_add, Nat.cast_one, add_mul]
      linarith

-- Once the middle or right threshold is reached, only two bins are needed.
set_option maxHeartbeats 800000 in
private lemma advance {v : Fin n → ℝ} (ha : Antitone v) (hv : ∀ i, 0 < v i)
    (hpair : pref v 2 ≤ 4/15) (i : Fin n) (u x y z : ℝ)
    (ht : x+y+z = pref v i.val) (hb : pref v i.val + 2*v i ≤ 3/5)
    (hg : good v u i.val x y z) :
    good v u (i.val+1) (x+v i) y z ∨
    good v u (i.val+1) x (y+v i) z ∨
    good v u (i.val+1) x y (z+v i) := by
  obtain ⟨hx, hy, hz, hL, hM, hR, hS, hcase⟩ := hg
  have hi := hv i
  by_cases hr : 1/5 ≤ y ∨ 1/3 ≤ u+z
  · by_cases hl : x+v i ≤ u
    · left
      refine ⟨add_nonneg hx hi.le, hy, hz, hl, hM, hR, hS, ?_⟩
      exact hr.elim Or.inl (fun h => Or.inr (Or.inl h))
    · have hfree : u+y+z+v i ≤ 3/5 := by linarith only [ht, hb, hl]
      rcases hr with h | h
      · right
        right
        exact ⟨hx, hy, add_nonneg hz hi.le, hL, hM, by linarith only [hfree, h],
          by linarith only [hfree], Or.inl h⟩
      · right
        left
        exact ⟨hx, add_nonneg hy hi.le, hz, hL, by linarith only [hfree, h], hR,
          by linarith only [hfree], Or.inr (Or.inl h)⟩
  have hsmall : y < 1/5 := lt_of_not_ge fun h => hr (Or.inl h)
  have hright : u+z < 1/3 := lt_of_not_ge fun h => hr (Or.inr h)
  have hmstep (hm : middle v i.val (x+z) y) :
      good v u (i.val+1) x (y+v i) z := by
    obtain ⟨hle, hnext⟩ := grow_middle ha hv i (add_nonneg hx hz) hsmall
      (by linarith only [ht, hb]) hm
    exact ⟨hx, add_nonneg hy hi.le, hz, hL, hle, hR, by linarith only [hle, hright],
      Or.inr (Or.inr (Or.inr (Or.inr hnext)))⟩
  rcases hcase with h | h | ⟨hp, hidx, hzero, hzero'⟩ | ⟨hp, hidx, hzero⟩ | hm
  · exact False.elim (hsmall.not_ge h)
  · exact False.elim (hright.not_ge h)
  · have hlt : i.val < 2 := by
      by_contra! h
      have hpre := pref_mono hv h
      linarith only [hpre, hp, ht, hzero, hzero', hsmall]
    have hle : i.val + 1 ≤ 2 := hlt
    have hpre := pref_mono hv hle
    rw [pref_next] at hpre
    right
    left
    have hbound : y+v i ≤ 4/15 := by linarith only [hpre, ht, hx, hz, hpair]
    exact ⟨hx, add_nonneg hy hi.le, hz, hL, hbound, hR, by linarith only [hbound, hright],
      Or.inr (Or.inr (Or.inl ⟨hp, hle, hzero, hzero'⟩))⟩
  · by_cases hthree : i.val = 3
    · right
      left
      apply hmstep
      refine ⟨0, by simp [hzero], ?_⟩
      intro j hj
      have hji := ha (show i ≤ j from Fin.le_iff_val_le_val.mpr hj)
      have hlo := pref_lower ha i
      rw [hthree] at hlo ht
      norm_num at hlo
      exact ⟨by linarith only [hlo, hji, ht, hzero], by simp [hzero]⟩
    have htwo : i.val ≤ 2 := by omega
    have hsize : x+z+2*v i ≤ 2/5 := by
      by_cases hlt : i.val < 2
      · have hpre := pref_mono hv (show i.val+1 ≤ 2 from hlt)
        rw [pref_next] at hpre
        linarith only [ht, hpre, hx, hy, hz, hp]
      · have he : i.val = 2 := by omega
        have hlo := pref_lower ha i
        rw [he] at hlo ht
        norm_num at hlo
        linarith only [ht, hlo, hp, hy]
    have hnext : i.val+1 ≤ 3 := by omega
    by_cases hl : x+v i ≤ u
    · left
      exact ⟨add_nonneg hx hi.le, hy, hz, hl, hM, hR, hS,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, hnext, hzero⟩)))⟩
    · right
      right
      exact ⟨hx, hy, add_nonneg hz hi.le, hL, hM, by linarith only [hsize, hl],
        by linarith only [hsize, hl, hzero],
        Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, hnext, hzero⟩)))⟩
  · exact Or.inr (Or.inl (hmstep hm))

private lemma pack {v : Fin n → ℝ} (ha : Antitone v) (hv : ∀ i, 0 < v i)
    (hb : ∀ i : Fin n, pref v i.val + 2*v i ≤ 3/5)
    (hpair : pref v 2 ≤ 4/15) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1/3)
    (p : ℕ) (hp : p ≤ n) :
    ∃ f : Fin n → Fin 3, good v u p
      (pref (load v f 0) p) (pref (load v f 1) p) (pref (load v f 2) p) := by
  induction p with
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    have hz (w : Fin n → ℝ) : pref w 0 = 0 := by simp [pref, front]
    simp only [hz]
    refine ⟨le_rfl, le_rfl, le_rfl, hu, by norm_num, by linarith, by linarith, ?_⟩
    rcases le_or_gt (1/5 : ℝ) (pref v 2) with h | h
    · exact Or.inr (Or.inr (Or.inl ⟨h, by decide, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, by decide, rfl⟩)))
  | succ p ih =>
    obtain ⟨f, hf⟩ := ih (by omega)
    let i : Fin n := ⟨p, hp⟩
    have h := advance ha hv hpair i u _ _ _ (load_total v f i.val) (hb i) hf
    have put (a : Fin 3)
        (hg : good v u (i.val+1)
          (pref (load v f 0) i.val + if a = 0 then v i else 0)
          (pref (load v f 1) i.val + if a = 1 then v i else 0)
          (pref (load v f 2) i.val + if a = 2 then v i else 0)) :
        ∃ g : Fin n → Fin 3, good v u (i.val+1)
          (pref (load v g 0) (i.val+1)) (pref (load v g 1) (i.val+1))
          (pref (load v g 2) (i.val+1)) := by
      refine ⟨fun j => if j = i then a else f j, ?_⟩
      rw [load_next, load_next, load_next]
      exact hg
    rcases h with h | h | h
    · apply put 0
      simpa +decide using h
    · apply put 1
      simpa +decide using h
    · apply put 2
      simpa +decide using h

private def sample (n : ℕ) (e : ℝ) (i : Fin n) : ℝ :=
  e + if i.val < 3 then 2/15 else 0

private lemma sample_anti (e : ℝ) : Antitone (sample n e) := by
  intro i j hij
  have h : i.val ≤ j.val := hij
  unfold sample
  by_cases hj : j.val < 3
  · simp [hj, lt_of_le_of_lt h hj]
  · rw [ite_eq_right hj]
    split <;> linarith

private lemma sample_pos {e : ℝ} (he : 0 < e) (i : Fin n) : 0 < sample n e i := by
  unfold sample
  split <;> linarith

private lemma sample_total (hn : 3 < n) {e : ℝ} (he : ((n : ℝ)+1)*e = 1/5) :
    pref (sample n e) n = 3/5-e := by
  have hc : (front n 3).card = 3 := front_card (⟨3, hn⟩ : Fin n)
  unfold pref
  rw [front_all]
  change (∑ i : Fin n, (e + if i.val < 3 then 2/15 else 0)) = 3/5-e
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← sum_filter, sum_const, nsmul_eq_mul]
  unfold front at hc
  rw [hc]
  push_cast
  linarith

private lemma sample_bound (e : ℝ) (i : Fin n) :
    pref (sample n e) i.val ≤ (i.val : ℝ)*(e+2/15) := by
  calc
    _ ≤ ∑ _j ∈ front n i.val, (e+2/15) := by
      unfold pref
      apply sum_le_sum
      intro j _
      unfold sample
      split <;> linarith
    _ = _ := by rw [sum_const, front_card, nsmul_eq_mul]

private lemma sample_prefix {e : ℝ} (he : 0 < e) (he' : e ≤ 1/60)
    (ht : pref (sample n e) n = 3/5-e) (i : Fin n) :
    pref (sample n e) i.val + 2*sample n e i ≤ 3/5 := by
  by_cases hi : i.val < 3
  · have hval : (i.val : ℝ) ≤ 2 := by exact_mod_cast (show i.val ≤ 2 by omega)
    have h := (sample_bound e i).trans
      (mul_le_mul_of_nonneg_right hval (by linarith : 0 ≤ e+2/15))
    have hvi : sample n e i = e+2/15 := by simp [sample, hi]
    linarith
  · have h := pref_mono (v := sample n e) (sample_pos he)
      (show i.val+1 ≤ n from i.isLt)
    rw [pref_next, ht] at h
    have hvi : sample n e i = e := by simp [sample, hi]
    linarith

private lemma choose_sample {c : ℝ} (hc : 4/15 < c) :
    ∃ (n : ℕ) (e : ℝ), 3 < n ∧ 0 < e ∧ e ≤ 1/60 ∧
      ((n : ℝ)+1)*e = 1/5 ∧ 2*(e+2/15) ≤ c := by
  have hd : 0 < c-4/15 := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (max (12 : ℝ) ((2/5)/(c-4/15)))
  have hlarge : (12 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hratio : (2/5)/(c-4/15) < (n : ℝ)+1 :=
    lt_trans (lt_of_le_of_lt (le_max_right _ _) hn) (by linarith)
  have hn' : 12 < n := by exact_mod_cast hlarge
  have hpos : 0 < (n : ℝ)+1 := by linarith
  refine ⟨n, (1/5)/((n : ℝ)+1), by omega, by positivity, ?_, ?_, ?_⟩
  · apply (div_le_iff₀ hpos).mpr
    linarith
  · exact mul_div_cancel₀ _ hpos.ne'
  · have hprod := (div_lt_iff₀ hd).mp hratio
    have he : (1/5)/((n : ℝ)+1) ≤ (c-4/15)/2 := by
      apply (div_le_iff₀ hpos).mpr
      linarith
    linarith

set_option maxHeartbeats 800000 in
private lemma impossible_sample (hn : 3 < n) {e : ℝ} (he : 0 < e)
    (ht : pref (sample n e) n = 3/5-e) (f : Fin n → Fin 3)
    (hl : pref (load (sample n e) f 0) n ≤ 2/15)
    (hm : 2*(2/15)+pref (load (sample n e) f 1) n +
      2*pref (load (sample n e) f 2) n ≤ 1)
    (hr : 2*(2/15)+5*pref (load (sample n e) f 1) n +
      2*pref (load (sample n e) f 2) n ≤ 2) : False := by
  let w := fun k => pref (load (sample n e) f k) n
  have hsum : w 0 + w 1 + w 2 = 3/5-e := (load_total (sample n e) f n).trans ht
  change w 0 ≤ 2/15 at hl
  change 2*(2/15)+w 1+2*w 2 ≤ 1 at hm
  change 2*(2/15)+5*w 1+2*w 2 ≤ 2 at hr
  have hcap (k : Fin 3) : w k < (e+2/15)+(e+2/15) := by
    have cases3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases cases3 k with rfl | rfl | rfl <;> linarith only [he, hl, hm, hr, hsum]
  have hsub (k : Fin 3) (s : Finset (Fin n)) :
      (∑ i ∈ s, load (sample n e) f k i) ≤ w k := by
    unfold w pref
    rw [front_all]
    apply sum_le_sum_of_subset_of_nonneg (subset_univ s)
    intro i _ _
    unfold load
    split
    · exact (sample_pos he i).le
    · exact le_rfl
  have hno (i : Fin n) (hi : i.val < 3) : f i ≠ 0 := by
    intro h
    have hle := hsub 0 {i}
    rw [sum_singleton] at hle
    unfold load at hle
    rw [ite_eq_left h] at hle
    simp only [sample, ite_eq_left hi] at hle
    linarith
  have hdiff (i j : Fin n) (hi : i.val < 3) (hj : j.val < 3) (hne : i ≠ j) :
      f i ≠ f j := by
    intro h
    have hle := hsub (f j) {i,j}
    rw [sum_pair hne] at hle
    unfold load at hle
    rw [ite_eq_left h, ite_eq_left rfl] at hle
    simp only [sample, ite_eq_left hi, ite_eq_left hj] at hle
    exact (hcap (f j)).not_ge hle
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let d : Fin n := ⟨2, by omega⟩
  have ha := hno a (by simp [a])
  have hb := hno b (by simp [b])
  have hd := hno d (by simp [d])
  have hab := hdiff a b (by simp [a]) (by simp [b]) (by simp [Fin.ext_iff, a, b])
  have had := hdiff a d (by simp [a]) (by simp [d]) (by simp [Fin.ext_iff, a, d])
  have hbd := hdiff b d (by simp [b]) (by simp [d]) (by simp [Fin.ext_iff, b, d])
  have clash : ∀ x y z : Fin 3, x ≠ 0 → y ≠ 0 → z ≠ 0 →
      x ≠ y → x ≠ z → y ≠ z → False := by decide
  exact clash (f a) (f b) (f d) ha hb hd hab had hbd

end

end LeadingPairPacking

open LeadingPairPacking

theorem Conjectures.TwinPrimes.SharpLeadingPairThresholdForSieveSlots : (by
  classical
  exact
    ∀ c : ℝ,
    let works := ∀ (n : ℕ) (v : Fin n → ℝ), Antitone v → (∀ i, 0 < v i) →
     (∀ i, (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), v j) + 2*v i ≤ 3/5) →
     (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < 2), v i) ≤ c →
     ∀ u : ℝ, 0 ≤ u → u ≤ 1/3 →
     ∃ f : Fin n → Fin 3,
      let w := fun k => ∑ i, if f i = k then v i else 0
      w 0 ≤ u ∧ 2*u+w 1+2*w 2 ≤ 1 ∧ 2*u+5*w 1+2*w 2 ≤ 2
    (works ↔ c ≤ 4/15)) := by
  classical
  intro c
  constructor
  · intro works
    by_contra! hc
    obtain ⟨n, e, hn, he, hsmall, heq, hpair⟩ := choose_sample hc
    have ht := sample_total hn heq
    have hpre := sample_prefix he hsmall ht
    have htwo := sample_bound e (⟨2, by omega⟩ : Fin n)
    change pref (sample n e) 2 ≤ ((2 : ℕ) : ℝ)*(e+2/15) at htwo
    norm_num at htwo
    have hp : pref (sample n e) 2 ≤ c := by linarith
    obtain ⟨f, hl, hm, hr⟩ := works n (sample n e) (sample_anti e) (sample_pos he)
      (by simpa only [pref, front, Fin.lt_def] using hpre) hp
      (2/15) (by norm_num) (by norm_num)
    apply impossible_sample hn he ht f
    · simpa only [load_all] using hl
    · simpa only [load_all] using hm
    · simpa only [load_all] using hr
  · intro hc n v ha hv hb hp u hu hu'
    have hb' : ∀ i : Fin n, pref v i.val + 2*v i ≤ 3/5 := by
      simpa only [pref, front, Fin.lt_def] using hb
    obtain ⟨f, hg⟩ := pack ha hv hb' (le_trans hp hc) u hu hu' n le_rfl
    obtain ⟨_, hy, _, hL, hM, hR, hS, _⟩ := hg
    refine ⟨f, ?_⟩
    simp only [load_all] at hy hL hM hR hS
    exact ⟨hL, by linarith, by linarith⟩
