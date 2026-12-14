import Mathlib

namespace SidonOccupancy

open Finset

private def ascPairs (T : Finset ℕ) :=
  (T ×ˢ T).filter fun z => z.1 < z.2

private lemma countPairs (T : Finset ℕ) :
    T.card ^ 2 = T.card + 2 * (ascPairs T).card := by
  let U := T ×ˢ T
  have hd : (U.filter (fun z => z.1 = z.2)).card = T.card := by
    apply card_nbij' Prod.fst (fun a => (a,a))
    · intro z hz
      exact (mem_product.mp (mem_filter.mp hz).1).1
    · intro a ha
      exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, ha⟩, rfl⟩
    · intro z hz
      exact Prod.ext rfl (mem_filter.mp hz).2
    · intro a _
      rfl
  have hg : (U.filter (fun z => z.2 < z.1)).card = (ascPairs T).card := by
    apply card_nbij' Prod.swap Prod.swap
    · intro z hz
      obtain ⟨hz, hz'⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_product.mpr (mem_product.mp hz).symm, hz'⟩
    · intro z hz
      obtain ⟨hz, hz'⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_product.mpr (mem_product.mp hz).symm, hz'⟩
    · intro z _
      rfl
    · intro z _
      rfl
  have h₁ := card_filter_add_card_filter_not (s := U) (fun z => z.1 = z.2)
  have h₂ := card_filter_add_card_filter_not
    (s := U.filter (fun z => ¬z.1 = z.2)) (fun z => z.1 < z.2)
  have h₃ : (U.filter (fun z => ¬z.1 = z.2)).filter (fun z => z.1 < z.2) = ascPairs T := by
    ext z
    simp only [ascPairs, U, mem_filter]
    grind
  have h₄ : (U.filter (fun z => ¬z.1 = z.2)).filter (fun z => ¬z.1 < z.2) =
      U.filter (fun z => z.2 < z.1) := by
    ext z
    simp only [mem_filter]
    grind
  rw [h₃, h₄, hg] at h₂
  rw [hd, ← h₂, show U.card = T.card ^ 2 from (card_product T T).trans (pow_two _).symm] at h₁
  omega

private lemma bandUnique {a b n : ℕ}
    (ha : 2 ^ (a - 1) < n ∧ n ≤ 2 ^ a)
    (hb : 2 ^ (b - 1) < n ∧ n ≤ 2 ^ b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact False.elim ((not_lt.mpr (ha.2.trans
      (Nat.pow_le_pow_right (by decide) (show a ≤ b - 1 by omega)))) hb.1)
  · exact h
  · exact False.elim ((not_lt.mpr (hb.2.trans
      (Nat.pow_le_pow_right (by decide) (show b ≤ a - 1 by omega)))) ha.1)

private lemma binGap {H q x y : ℕ} (hH : 0 < H) (hx : 0 < x) (hxy : x < y)
    (he : ((x-1) / H, x % q) = ((y-1) / H, y % q)) :
    q ∣ y-x ∧ y-x ≤ H-1 := by
  have h₁ : (x-1) / H = (y-1) / H := congrArg Prod.fst he
  have h₂ : x % q = y % q := congrArg Prod.snd he
  have h₃ := Nat.div_add_mod (x-1) H
  rw [h₁] at h₃
  have h₄ := Nat.div_add_mod (y-1) H
  have h₅ := Nat.mod_lt (y-1) hH
  exact ⟨(Nat.modEq_iff_dvd' hxy.le).mp h₂, by omega⟩

private lemma boundPairs {ι : Type} (I : Finset ι) (F : ι → Finset ℕ)
    (S : Finset ℕ) {q H : ℕ} (hq : 0 < q)
    (sidon : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a < b → c < d → b - a = d - c → a = c ∧ b = d)
    (hsub : ∀ i ∈ I, F i ⊆ S)
    (huniq : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ F i, x ∈ F j → i = j)
    (hgap : ∀ i ∈ I, ∀ x ∈ F i, ∀ y ∈ F i, x < y → q ∣ y-x ∧ y-x ≤ H-1) :
    ∑ i ∈ I, (ascPairs (F i)).card ≤ (H-1)/q := by
  classical
  let P : ι → Finset (ℕ × ℕ) := fun i => ascPairs (F i)
  change ∑ i ∈ I, (P i).card ≤ (H-1)/q
  rw [← card_sigma]
  have info : ∀ (i : ι) (x y : ℕ), (⟨i,(x,y)⟩ : (Σ _ : ι, ℕ × ℕ)) ∈ I.sigma P →
      i ∈ I ∧ x ∈ F i ∧ y ∈ F i ∧ x < y ∧ q ∣ y-x ∧ y-x ≤ H-1 := by
    intro i x y hz
    obtain ⟨hi, hpair⟩ := mem_sigma.mp hz
    obtain ⟨hmem, hlt⟩ := mem_filter.mp hpair
    obtain ⟨hx, hy⟩ := mem_product.mp hmem
    exact ⟨hi, hx, hy, hlt, hgap i hi x hx y hy hlt⟩
  have hc : (Icc 1 ((H-1)/q)).card = (H-1)/q := by simp
  refine le_trans ?_ hc.le
  apply card_le_card_of_injOn (fun z => (z.2.2 - z.2.1) / q)
  · rintro ⟨i,x,y⟩ hz
    obtain ⟨_, _, _, hlt, hdvd, hle⟩ := info i x y hz
    change (y-x)/q ∈ Icc 1 ((H-1)/q)
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hq, Nat.div_le_div_right hle⟩
  · rintro ⟨i,a,b⟩ hi ⟨j,c,d⟩ hj he
    obtain ⟨hi',ha,hb,hab,h₁,_⟩ := info i a b hi
    obtain ⟨hj',hc',hd,hcd,h₂,_⟩ := info j c d hj
    change (b-a)/q = (d-c)/q at he
    have he' : b-a = d-c := by rw [← Nat.mul_div_cancel' h₁, he, Nat.mul_div_cancel' h₂]
    obtain ⟨rfl, rfl⟩ := sidon a (hsub i hi' ha) b (hsub i hi' hb)
      c (hsub j hj' hc') d (hsub j hj' hd) hab hcd he'
    have hij := huniq i hi' j hj' a ha hc'
    subst j
    rfl

end SidonOccupancy

open SidonOccupancy Finset

theorem Conjectures.Erdos.E1191SimultaneousBandOccupancy : (by
  classical
  exact ∀ (S J : Finset ℕ) (W : ℕ → Finset ℕ) (h q : ℕ),
    let H := (2 : ℕ) ^ h
    let bin := fun x : ℕ => ((x - 1) / H, x % q)
    let mass := ∑ j ∈ J, ((W j).card : ℝ) / Real.sqrt ((2 : ℝ) ^ j)
    let occupied := ∑ j ∈ J, (((W j).image bin).card : ℝ) / (2 : ℝ) ^ j
    let N := ∑ j ∈ J, (W j).card
    0 < q →
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a < b → c < d → b - a = d - c → a = c ∧ b = d) →
    (∀ j ∈ J, h < j ∧ W j ⊆ S ∧
      ∀ x ∈ W j, 2 ^ (j - 1) < x ∧ x ≤ 2 ^ j) →
    mass ^ 2 ≤ occupied * ((N : ℝ) + 2 * (((H - 1) / q : ℕ) : ℝ))) := by
  classical
  intro S J W h q H bin mass occupied N hq sidon bands
  let bins (j : ℕ) := (W j).image bin
  let I : Finset (Σ _ : ℕ, ℕ × ℕ) := J.sigma bins
  let F (z : Σ _ : ℕ, ℕ × ℕ) := (W z.1).filter fun x => bin x = z.2
  have total (j : ℕ) : ∑ b ∈ bins j, (F ⟨j,b⟩).card = (W j).card := by
    exact (card_eq_sum_card_fiberwise (s := W j) (t := bins j) (f := bin)
      (fun x hx => mem_image_of_mem bin hx)).symm
  have sub : ∀ i ∈ I, F i ⊆ S := by
    intro i hi x hx
    exact (bands i.1 (mem_sigma.mp hi).1).2.1 (mem_filter.mp hx).1
  have uniq : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ F i, x ∈ F j → i = j := by
    rintro ⟨i,b⟩ hi ⟨j,c⟩ hj x hx hx'
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    obtain ⟨h₃,h₄⟩ := mem_filter.mp hx'
    have he : i = j := bandUnique ((bands i (mem_sigma.mp hi).1).2.2 x h₁)
      ((bands j (mem_sigma.mp hj).1).2.2 x h₃)
    have hbc : b = c := h₂.symm.trans h₄
    subst j c
    rfl
  have gap : ∀ i ∈ I, ∀ x ∈ F i, ∀ y ∈ F i, x < y → q ∣ y-x ∧ y-x ≤ H-1 := by
    intro i hi x hx y hy hxy
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    have h₃ := ((bands i.1 (mem_sigma.mp hi).1).2.2 x h₁).1
    exact binGap (show 0 < H by unfold H; positivity) (lt_trans (by positivity) h₃) hxy
      (h₂.trans (mem_filter.mp hy).2.symm)
  have hpairs := boundPairs I F S hq sidon sub uniq gap
  have ht : ∑ i ∈ I, (F i).card = N := by
    unfold I N
    rw [sum_sigma]
    exact sum_congr rfl fun j _ => total j
  have hs : ∑ i ∈ I, (F i).card ^ 2 ≤ N + 2 * ((H-1)/q) := by
    simp_rw [countPairs]
    rw [sum_add_distrib, ← mul_sum, ht]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hpairs) _
  let weight (i : Σ _ : ℕ, ℕ × ℕ) := 1 / Real.sqrt ((2 : ℝ) ^ i.1)
  let count (i : Σ _ : ℕ, ℕ × ℕ) := ((F i).card : ℝ)
  have hm : ∑ i ∈ I, weight i * count i = mass := by
    unfold I mass
    rw [sum_sigma]
    refine sum_congr rfl fun j _ => ?_
    change ∑ b ∈ bins j, (1 / Real.sqrt ((2 : ℝ) ^ j)) * ((F ⟨j,b⟩).card : ℝ)
      = ((W j).card : ℝ) / Real.sqrt ((2 : ℝ) ^ j)
    rw [← mul_sum, ← Nat.cast_sum, total]
    ring
  have ho : ∑ i ∈ I, weight i ^ 2 = occupied := by
    unfold I occupied
    rw [sum_sigma]
    refine sum_congr rfl fun j _ => ?_
    change ∑ _b ∈ bins j, (1 / Real.sqrt ((2 : ℝ) ^ j)) ^ 2 =
      ((bins j).card : ℝ) / (2 : ℝ) ^ j
    rw [sum_const, nsmul_eq_mul, div_pow, Real.sq_sqrt (by positivity)]
    ring
  have hs' : ∑ i ∈ I, count i ^ 2 ≤ (N : ℝ) + 2 * (((H-1)/q : ℕ) : ℝ) := by
    unfold count
    exact_mod_cast hs
  have hc := sum_mul_sq_le_sq_mul_sq I weight count
  rw [hm, ho] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left hs' (by rw [← ho]; positivity))
