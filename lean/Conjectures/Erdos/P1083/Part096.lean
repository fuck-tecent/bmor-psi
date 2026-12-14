import Mathlib
import Conjectures.Erdos.P1083.Part094

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackD.Profiles.Budget
noncomputable section
namespace DistinctDistances
namespace TrackD
open scoped BigOperators
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000 in
theorem prof_budget_balance_arith (d : ℕ) (hd : 3 ≤ d) :
    ∃ c θ₀ : ℝ, 0 < c ∧ 0 < θ₀ ∧ ∀ t : Fin d → ℝ, Monotone t →
      |∑ i, t i| ≤ θ₀ → (∃ i, 1 / 2 - θ₀ ≤ |t i|) →
        t ⟨0, by omega⟩ ≤ -c ∧ c ≤ t ⟨d - 1, by omega⟩ ∧
        t ⟨0, by omega⟩ + t ⟨1, by omega⟩ ≤ -c := by
  let c : ℝ := 1 / (64 * (d : ℝ))
  let θ₀ : ℝ := c
  have hdR : 3 ≤ (d : ℝ) := by exact_mod_cast hd
  have hc : 0 < c := by dsimp [c]; positivity
  have hθ : 0 < θ₀ := by simpa [θ₀] using hc
  have hθsmall : θ₀ ≤ 1 / 192 := by
    dsimp [θ₀, c]
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 192)
    nlinarith [hdR]
  have hmargin : 1 / 2 - θ₀ ≥ 1 / 3 := by linarith
  have hdc : (d : ℝ) * c = 1 / 64 := by
    dsimp [c]
    field_simp
  refine ⟨c, θ₀, hc, hθ, ?_⟩
  intro t hmono hsum hlarge
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  let i2 : Fin d := ⟨2, by omega⟩
  let ilast : Fin d := ⟨d - 1, by omega⟩
  let S : ℝ := ∑ i, t i
  have hSabs : |S| ≤ θ₀ := by simpa [S] using hsum
  have hSlo : -θ₀ ≤ S := (abs_le.mp hSabs).1
  have hShi : S ≤ θ₀ := (abs_le.mp hSabs).2
  have hsplit (i : Fin d) :
      (∑ j ∈ Finset.Iio i, t j) + (∑ j ∈ Finset.Ici i, t j) = S := by
    have hu : Finset.Iio i ∪ Finset.Ici i = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ici, Finset.mem_univ]
      constructor
      · intro _
        trivial
      · intro _
        exact lt_or_ge j i
    have hdis : Disjoint (Finset.Iio i) (Finset.Ici i) := by
      refine Finset.disjoint_left.mpr ?_
      intro j hj₁ hj₂
      have hj₁' : j < i := by simpa only [Finset.mem_Iio] using hj₁
      have hj₂' : i ≤ j := by simpa only [Finset.mem_Ici] using hj₂
      exact (not_lt_of_ge hj₂') hj₁'
    dsimp [S]
    rw [← Finset.sum_union hdis, hu]
  have hsplit' (i : Fin d) :
      (∑ j ∈ Finset.Iic i, t j) + (∑ j ∈ Finset.Ioi i, t j) = S := by
    have hu : Finset.Iic i ∪ Finset.Ioi i = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_Iic, Finset.mem_Ioi, Finset.mem_univ]
      constructor
      · intro _
        trivial
      · intro _
        exact le_or_gt j i
    have hdis : Disjoint (Finset.Iic i) (Finset.Ioi i) := by
      refine Finset.disjoint_left.mpr ?_
      intro j hj₁ hj₂
      have hj₁' : j ≤ i := by simpa only [Finset.mem_Iic] using hj₁
      have hj₂' : i < j := by simpa only [Finset.mem_Ioi] using hj₂
      exact (not_lt_of_ge hj₁') hj₂'
    dsimp [S]
    rw [← Finset.sum_union hdis, hu]
  have htailLower (i : Fin d) (h : ℝ)
      (hh : ∀ j ∈ Finset.Ici i, h ≤ t j) :
      ((d - i.val : ℕ) : ℝ) * h ≤ ∑ j ∈ Finset.Ici i, t j := by
    have hs := Finset.sum_le_sum (fun j hj => hh j hj)
    have hcst : (∑ j ∈ Finset.Ici i, h) = ((d - i.val : ℕ) : ℝ) * h := by
      simp [Finset.sum_const]
    rw [hcst] at hs
    exact hs
  have hprefixLower (i : Fin d) (a : ℝ)
      (ha : ∀ j ∈ Finset.Iio i, a ≤ t j) :
      ((i.val : ℝ) * a) ≤ ∑ j ∈ Finset.Iio i, t j := by
    have hs := Finset.sum_le_sum (fun j hj => ha j hj)
    have hcst : (∑ j ∈ Finset.Iio i, a) = (i.val : ℝ) * a := by
      simp [Finset.sum_const]
    rw [hcst] at hs
    exact hs
  have hsumLower (i : Fin d) (a h : ℝ)
      (ha : ∀ j ∈ Finset.Iio i, a ≤ t j)
      (hh : ∀ j ∈ Finset.Ici i, h ≤ t j) :
      (i.val : ℝ) * a + ((d - i.val : ℕ) : ℝ) * h ≤ S := by
    have hp := hprefixLower i a ha
    have ht := htailLower i h hh
    calc
      (i.val : ℝ) * a + ((d - i.val : ℕ) : ℝ) * h ≤
          (∑ j ∈ Finset.Iio i, t j) + (∑ j ∈ Finset.Ici i, t j) := add_le_add hp ht
      _ = S := hsplit i
  have hsumUpper (i : Fin d) (h z : ℝ)
      (hh : ∀ j ∈ Finset.Iic i, t j ≤ -h)
      (hz : ∀ j ∈ Finset.Ioi i, t j ≤ z) :
      S ≤ -((i.val + 1 : ℕ) : ℝ) * h + ((d - i.val - 1 : ℕ) : ℝ) * z := by
    have hpre := Finset.sum_le_sum (fun j hj => hh j hj)
    have htail := Finset.sum_le_sum (fun j hj => hz j hj)
    have hcpre : (∑ j ∈ Finset.Iic i, -(h : ℝ)) = -((i.val + 1 : ℕ) : ℝ) * h := by
      have hcard : (Finset.Iic i).card = i.val + 1 := by simp
      rw [Finset.sum_const]
      rw [nsmul_eq_mul, hcard]
      ring
    have hctail : (∑ j ∈ Finset.Ioi i, (z : ℝ)) = ((d - i.val - 1 : ℕ) : ℝ) * z := by
      have hcard : (Finset.Ioi i).card = d - i.val - 1 := by
        rw [Fin.card_Ioi]
        omega
      rw [Finset.sum_const]
      rw [nsmul_eq_mul, hcard]
    rw [hcpre] at hpre
    rw [hctail] at htail
    rw [← hsplit' i]
    linarith
  have hprefixPair (i : Fin d) (hi : 2 ≤ i.val) :
      t i0 + ((i.val : ℝ) - 1) * t i1 ≤ ∑ j ∈ Finset.Iio i, t j := by
    let D := Finset.Iio i \ {i0}
    have h0 : i0 ∈ Finset.Iio i := by
      have hival : 0 < i.val := by omega
      apply Finset.mem_Iio.mpr
      apply Fin.lt_iff_val_lt_val.mpr
      simpa [i0] using hival
    have hsub : ({i0} : Finset (Fin d)) ⊆ Finset.Iio i := by
      intro j hj
      have : j = i0 := by simpa using hj
      simpa [this] using h0
    have hcard : D.card = i.val - 1 := by
      dsimp [D]
      rw [Finset.card_sdiff_of_subset hsub]
      simp [Fin.card_Iio]
    have hdecomp : ({i0} : Finset (Fin d)) ∪ D = Finset.Iio i := by
      ext j
      simp only [D, Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff]
      constructor
      · rintro (rfl | ⟨hj, hne⟩)
        · simpa using h0
        · exact hj
      · intro hj
        by_cases heq : j = i0
        · exact Or.inl heq
        · exact Or.inr ⟨hj, heq⟩
    have hdis : Disjoint ({i0} : Finset (Fin d)) D := by
      refine Finset.disjoint_left.mpr ?_
      intro j hj₁ hj₂
      have heq : j = i0 := by simpa using hj₁
      exact (Finset.mem_sdiff.mp hj₂).2 (by simpa [heq])
    have hsumD : ((D.card : ℝ) * t i1) ≤ ∑ j ∈ D, t j := by
      have hcst : (∑ j ∈ D, t i1) = (D.card : ℝ) * t i1 := by
        simp [Finset.sum_const]
      have hle := Finset.sum_le_sum (s := D) (by
        intro j hj
        have hjD := Finset.mem_sdiff.mp hj
        have hne : j ≠ i0 := by simpa using hjD.2
        have hjpos : 0 < j.val := by
          have hnz : j.val ≠ 0 := by
            intro heq
            apply hne
            exact Fin.ext (by simpa [i0] using heq)
          exact Nat.pos_of_ne_zero hnz
        have hle : i1 ≤ j := Fin.le_iff_val_le_val.mpr
          (by simpa [i1] using Nat.succ_le_of_lt hjpos)
        exact hmono hle)
      rw [hcst] at hle
      exact hle
    have hsum : (∑ j ∈ Finset.Iio i, t j) = t i0 + ∑ j ∈ D, t j := by
      rw [← hdecomp, Finset.sum_union hdis]
      simp
    have hcardR : (D.card : ℝ) = (i.val : ℝ) - 1 := by
      rw [hcard, Nat.cast_sub (by omega : 1 ≤ i.val)]
      simp
    rw [hcardR] at hsumD
    rw [hsum]
    linarith [hsumD]
  rcases hlarge with ⟨i, hi⟩
  rcases le_total 0 (t i) with hnonneg | hnonpos
  · have hti : 1 / 2 - θ₀ ≤ t i := by rwa [abs_of_nonneg hnonneg] at hi
    have hidx : 1 ≤ i.val := by
      by_contra hnot
      have heq : i.val = 0 := by omega
      have heq' : i = i0 := Fin.ext heq
      subst i
      have ht := hsumLower i0 0 (1 / 2 - θ₀)
        (by
          intro j hj
          have hjlt : j < i0 := Finset.mem_Iio.mp hj
          have : j.val < 0 := Fin.lt_iff_val_lt_val.mp hjlt
          omega)
        (by
          intro j hj
          exact le_trans hti (hmono (Finset.mem_Ici.mp hj)))
      simp [i0] at ht
      have hdpos : 0 < (d : ℝ) := by linarith
      nlinarith [hmargin, hShi, hdpos]
    have hsumPos : (i.val : ℝ) * t i0 + ((d - i.val : ℕ) : ℝ) * (1 / 2 - θ₀) ≤ S :=
      hsumLower i (t i0) (1 / 2 - θ₀)
        (by
          intro j hj
          exact hmono (Fin.le_iff_val_le_val.mpr (by simp [i0])))
        (by
          intro j hj
          exact le_trans hti (hmono (Finset.mem_Ici.mp hj)))
    have hfirst : t i0 ≤ -c := by
      by_contra hnot
      have hgt : -c < t i0 := lt_of_not_ge hnot
      have hnpos : 0 < (i.val : ℝ) := by exact_mod_cast (show 0 < i.val by omega)
      have hprod : -((i.val : ℝ) * c) < (i.val : ℝ) * t i0 :=
        by simpa [mul_neg] using mul_lt_mul_of_pos_left hgt hnpos
      have hile : (i.val : ℝ) * c ≤ (d : ℝ) * c :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_of_lt i.isLt)) hc.le
      have htailCount : ((d - i.val : ℕ) : ℝ) * (1 / 2 - θ₀) ≥ 1 / 3 := by
        have hcount : 1 ≤ d - i.val := by omega
        have hcountR : 1 ≤ ((d - i.val : ℕ) : ℝ) := by exact_mod_cast hcount
        have hmul := mul_le_mul_of_nonneg_left hmargin
          (by positivity : 0 ≤ ((d - i.val : ℕ) : ℝ))
        have hbase : (1 / 3 : ℝ) ≤ ((d - i.val : ℕ) : ℝ) * (1 / 3) := by
          nlinarith [hcountR]
        exact hbase.trans hmul
      have hlow : (1 / 3 : ℝ) - 1 / 64 < S := by
        nlinarith [hsumPos, hdc, htailCount, hile, hprod]
      linarith [hShi, hθsmall]
    have hlast : c ≤ t ilast := by
      have hitail : i ≤ ilast := Fin.le_iff_val_le_val.mpr (by simp [ilast]; omega)
      have hti' : c ≤ t i := by linarith [hti, hmargin]
      exact le_trans hti' (hmono hitail)
    have hpair : t i0 + t i1 ≤ -c := by
      by_cases hidx1 : i.val = 1
      · have heq : i = i1 := Fin.ext hidx1
        subst i
        have hpref2 : (∑ j ∈ Finset.Iio i2, t j) = t i0 + t i1 := by
          have hset : Finset.Iio i2 = ({i0, i1} : Finset (Fin d)) := by
            ext j
            simp only [Finset.mem_Iio, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hj
              have hjv : j.val < 2 := Fin.lt_iff_val_lt_val.mp hj
              rcases (show j.val = 0 ∨ j.val = 1 by omega) with h0 | h1
              · exact Or.inl (Fin.ext h0)
              · exact Or.inr (Fin.ext h1)
            · intro hj
              rcases hj with hj | hj
              · subst j
                simp [i0, i2]
              · subst j
                simp [i1, i2]
          rw [hset]
          simp [Finset.sum_insert, i0, i1]
        have htail2 := htailLower i2 (1 / 2 - θ₀) (by
          intro j hj
          have hi1i2 : i1 ≤ i2 := Fin.le_iff_val_le_val.mpr (by simp [i1, i2])
          exact le_trans hti (hmono (le_trans hi1i2 (Finset.mem_Ici.mp hj))))
        have hs := hsplit i2
        rw [hpref2] at hs
        have hcount : 1 ≤ d - 2 := by omega
        have hcountR : 1 ≤ ((d - 2 : ℕ) : ℝ) := by exact_mod_cast hcount
        have htaillarge : ((d - 2 : ℕ) : ℝ) * (1 / 2 - θ₀) ≥ 1 / 3 := by
          have hmul := mul_le_mul_of_nonneg_left hmargin
            (by positivity : 0 ≤ ((d - 2 : ℕ) : ℝ))
          have hbase : (1 / 3 : ℝ) ≤ ((d - 2 : ℕ) : ℝ) * (1 / 3) := by
            nlinarith [hcountR]
          exact hbase.trans hmul
        by_contra hnot
        have hgt : -c < t i0 + t i1 := lt_of_not_ge hnot
        have hsum' : S ≥ t i0 + t i1 + ((d - 2 : ℕ) : ℝ) * (1 / 2 - θ₀) := by
          have htail' : ((d - 2 : ℕ) : ℝ) * (1 / 2 - θ₀) ≤ ∑ j ∈ Finset.Ici i2, t j := by
            simpa [i2] using htail2
          calc
            t i0 + t i1 + ((d - 2 : ℕ) : ℝ) * (1 / 2 - θ₀) ≤
                t i0 + t i1 + ∑ j ∈ Finset.Ici i2, t j := by linarith
            _ = S := hs
        linarith [hShi, htaillarge, hθsmall]
      · have hidx2 : 2 ≤ i.val := by omega
        have htail := htailLower i (1 / 2 - θ₀) (by
          intro j hj
          exact le_trans hti (hmono (Finset.mem_Ici.mp hj)))
        have hsum' : t i0 + ((i.val : ℝ) - 1) * t i1 +
            ((d - i.val : ℕ) : ℝ) * (1 / 2 - θ₀) ≤ S := by
          have hp := hprefixPair i hidx2
          calc
            t i0 + ((i.val : ℝ) - 1) * t i1 +
                ((d - i.val : ℕ) : ℝ) * (1 / 2 - θ₀) ≤
                (∑ j ∈ Finset.Iio i, t j) + (∑ j ∈ Finset.Ici i, t j) :=
              (add_le_add) hp htail
            _ = S := hsplit i
        have hmono01 : t i0 ≤ t i1 := hmono (Fin.le_iff_val_le_val.mpr (by simp [i0, i1]))
        have havg : (i.val : ℝ) * (t i0 + t i1) ≤
            2 * (t i0 + ((i.val : ℝ) - 1) * t i1) := by
          have hcoef : 0 ≤ (i.val : ℝ) - 2 := by
            exact_mod_cast (show 0 ≤ i.val - 2 by omega)
          nlinarith [mul_nonneg hcoef (sub_nonneg.mpr hmono01)]
        by_contra hnot
        have hgt : -c < t i0 + t i1 := lt_of_not_ge hnot
        have hnle : (i.val : ℝ) * c ≤ (d : ℝ) * c :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_of_lt i.isLt)) hc.le
        have htailCount : ((d - i.val : ℕ) : ℝ) * (1 / 2 - θ₀) ≥ 1 / 3 := by
          have hcount : 1 ≤ d - i.val := by omega
          have hcountR : 1 ≤ ((d - i.val : ℕ) : ℝ) := by exact_mod_cast hcount
          have hmul := mul_le_mul_of_nonneg_left hmargin
            (by positivity : 0 ≤ ((d - i.val : ℕ) : ℝ))
          have hbase : (1 / 3 : ℝ) ≤ ((d - i.val : ℕ) : ℝ) * (1 / 3) := by
            nlinarith [hcountR]
          exact hbase.trans hmul
        have hprefLower : -((d : ℝ) * c) <
            2 * (t i0 + ((i.val : ℝ) - 1) * t i1) := by
          nlinarith [havg, hgt, hnle]
        linarith [hsum', hShi, htailCount, hdc, hθsmall, hprefLower]
    exact ⟨hfirst, hlast, hpair⟩
  · have hti : t i ≤ -(1 / 2 - θ₀) := by
      have habs : |t i| = -t i := abs_of_nonpos hnonpos
      rw [habs] at hi
      linarith
    have hfirst : t i0 ≤ -c := by
      have hi0 : i0 ≤ i := Fin.le_iff_val_le_val.mpr (by simp [i0])
      have ht0 : t i0 ≤ t i := hmono hi0
      linarith [ht0, hti, hmargin]
    have hlast : c ≤ t ilast := by
      by_cases hidx : i.val = d - 1
      · have heq : i = ilast := Fin.ext hidx
        subst i
        have hti' : t ilast ≤ -(1 / 2 - θ₀) := by simpa [ilast] using hti
        have hsumup : S ≤ -((d : ℝ) * (1 / 2 - θ₀)) := by
          have hle : ∀ j : Fin d, t j ≤ -(1 / 2 - θ₀) := by
            intro j
            have hj : j ≤ ilast := Fin.le_iff_val_le_val.mpr (by
              simp [ilast]
              omega)
            exact le_trans (hmono hj) hti'
          have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d)))
            (fun j _ => hle j)
          have hcst : (∑ j : Fin d, -(1 / 2 - θ₀ : ℝ)) =
              (d : ℝ) * (-(1 / 2 - θ₀)) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            ring
          have hs' : S ≤ (d : ℝ) * (-(1 / 2 - θ₀)) := by
            dsimp [S]
            calc
              (∑ j : Fin d, t j) ≤ ∑ j : Fin d, -(1 / 2 - θ₀) := hs
              _ = (d : ℝ) * (-(1 / 2 - θ₀)) := hcst
          calc
            S ≤ (d : ℝ) * (-(1 / 2 - θ₀)) := hs'
            _ = -((d : ℝ) * (1 / 2 - θ₀)) := by ring
        have hdlarge : (d : ℝ) * (1 / 2 - θ₀) ≥ 1 := by nlinarith [hdR, hmargin]
        nlinarith [hsumup, hSlo, hdlarge, hθsmall]
      · have hsumup : S ≤ -((i.val + 1 : ℕ) : ℝ) * (1 / 2 - θ₀) +
            ((d - i.val - 1 : ℕ) : ℝ) * t ilast :=
          hsumUpper i (1 / 2 - θ₀) (t ilast)
            (by
              intro j hj
              exact le_trans (hmono (Finset.mem_Iic.mp hj)) hti)
            (by
              intro j hj
              have hjlast : j ≤ ilast := Fin.le_iff_val_le_val.mpr (by
                have hjlt : j.val < d := j.isLt
                simp [ilast]
                omega)
              exact hmono hjlast)
        have hcount : 1 ≤ d - i.val - 1 := by omega
        have hcountR : 1 ≤ ((d - i.val - 1 : ℕ) : ℝ) := by exact_mod_cast hcount
        have hcountLe : ((d - i.val - 1 : ℕ) : ℝ) ≤ d := by
          exact_mod_cast (show d - i.val - 1 ≤ d by omega)
        by_contra hnot
        have hlt : t ilast < c := lt_of_not_ge hnot
        have htail : ((d - i.val - 1 : ℕ) : ℝ) * t ilast < 1 / 64 := by
          have hmul : ((d - i.val - 1 : ℕ) : ℝ) * t ilast <
              ((d - i.val - 1 : ℕ) : ℝ) * c := by
            exact mul_lt_mul_of_pos_left hlt (by
              exact_mod_cast (show 0 < d - i.val - 1 by omega))
          have hmc : ((d - i.val - 1 : ℕ) : ℝ) * c ≤ (d : ℝ) * c :=
            mul_le_mul_of_nonneg_right hcountLe hc.le
          calc
            ((d - i.val - 1 : ℕ) : ℝ) * t ilast <
                ((d - i.val - 1 : ℕ) : ℝ) * c := hmul
            _ ≤ (d : ℝ) * c := hmc
            _ = 1 / 64 := hdc
        have hfirstTerm : -((i.val + 1 : ℕ) : ℝ) * (1 / 2 - θ₀) ≤ -(1 / 3) := by
          have hqN : 1 ≤ i.val + 1 := by omega
          have hq : 1 ≤ ((i.val + 1 : ℕ) : ℝ) := by exact_mod_cast hqN
          have hmul := mul_le_mul_of_nonneg_left hmargin
            (by positivity : 0 ≤ ((i.val + 1 : ℕ) : ℝ))
          have hbase : (1 / 3 : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) * (1 / 3) := by
            simpa only [one_mul] using
              (mul_le_mul_of_nonneg_right hq (by norm_num : (0 : ℝ) ≤ 1 / 3))
          have hfirstlarge : (1 / 3 : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) * (1 / 2 - θ₀) :=
            hbase.trans hmul
          calc
            -((i.val + 1 : ℕ) : ℝ) * (1 / 2 - θ₀) =
                -(((i.val + 1 : ℕ) : ℝ) * (1 / 2 - θ₀)) := by ring
            _ ≤ -(1 / 3 : ℝ) := neg_le_neg hfirstlarge
        have hSlt : S < -(1 / 3 : ℝ) + 1 / 64 := by
          calc
            S ≤ -((i.val + 1 : ℕ) : ℝ) * (1 / 2 - θ₀) +
                ((d - i.val - 1 : ℕ) : ℝ) * t ilast := hsumup
            _ ≤ -(1 / 3 : ℝ) + ((d - i.val - 1 : ℕ) : ℝ) * t ilast :=
              (add_le_add) hfirstTerm le_rfl
            _ < -(1 / 3 : ℝ) + 1 / 64 := by linarith
        have hbound : -(1 / 3 : ℝ) + 1 / 64 < -θ₀ := by linarith [hθsmall]
        linarith [hSlo]
    have hpair : t i0 + t i1 ≤ -c := by
      by_cases hidx : i.val = 0
      · have heq : i = i0 := Fin.ext hidx
        have ht0 : t i0 ≤ -(1 / 2 - θ₀) := by simpa [heq] using hti
        by_cases hb : t i1 < (1 / 2 - θ₀) / 2
        · have hcsmall : c ≤ 1 / 192 := by simpa [θ₀] using hθsmall
          calc
            t i0 + t i1 ≤ -(1 / 2 - θ₀) + (1 / 2 - θ₀) / 2 :=
              (add_le_add) ht0 (le_of_lt hb)
            _ = -((1 / 2 - θ₀) / 2) := by ring
            _ ≤ -c := by linarith [hmargin, hcsmall]
        · have hb' : (1 / 2 - θ₀) / 2 ≤ t i1 := le_of_not_gt hb
          have hsumRel : t i0 + ((d - 1 : ℕ) : ℝ) * t i1 ≤ S := by
            have hrel := hsumLower i1 (t i0) (t i1) (by
              intro j hj
              have hj' : j = i0 := by
                have hjv : j.val < 1 := Fin.lt_iff_val_lt_val.mp (Finset.mem_Iio.mp hj)
                exact Fin.ext (by omega)
              subst j
              exact le_rfl) (by
              intro j hj
              exact hmono (Finset.mem_Ici.mp hj))
            simpa [i1] using hrel
          have hpairbound : t i0 + t i1 ≤ θ₀ - ((d - 2 : ℕ) : ℝ) * t i1 := by
            have hnat : d - 1 = (d - 2) + 1 := by omega
            have hcast : ((d - 1 : ℕ) : ℝ) = ((d - 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
            have hsumRel' : t i0 + (((d - 2 : ℕ) : ℝ) + 1) * t i1 ≤ S := by
              rw [← hcast]
              exact hsumRel
            have hsumRel'' : t i0 + t i1 + ((d - 2 : ℕ) : ℝ) * t i1 ≤ θ₀ := by
              calc
                t i0 + t i1 + ((d - 2 : ℕ) : ℝ) * t i1 =
                    t i0 + (((d - 2 : ℕ) : ℝ) + 1) * t i1 := by ring
                _ ≤ θ₀ := hsumRel'.trans hShi
            linarith [hsumRel'']
          have hcoef : 1 ≤ ((d - 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ d - 2 by omega)
          have hbpos : 0 < t i1 := by linarith [hb', hmargin]
          have hmult : (1 / 6 : ℝ) ≤ ((d - 2 : ℕ) : ℝ) * t i1 := by
            have hcoefmul := mul_le_mul_of_nonneg_right hcoef (le_of_lt hbpos)
            have hbsmall : (1 / 6 : ℝ) ≤ t i1 := by linarith [hb', hmargin]
            calc
              (1 / 6 : ℝ) ≤ t i1 := hbsmall
              _ = 1 * t i1 := by ring
              _ ≤ ((d - 2 : ℕ) : ℝ) * t i1 := by simpa only [one_mul] using hcoefmul
          have hθc : θ₀ = c := rfl
          have hcsmall : c ≤ 1 / 192 := by simpa [θ₀] using hθsmall
          linarith [hpairbound, hmult, hcsmall, hθsmall, hθc]
      · have hidx' : 1 ≤ i.val := by omega
        have hi0 : i0 ≤ i := Fin.le_iff_val_le_val.mpr (by simp [i0])
        have hi1 : i1 ≤ i := Fin.le_iff_val_le_val.mpr (by simpa [i1] using hidx')
        have ht0 : t i0 ≤ -(1 / 2 - θ₀) := le_trans (hmono hi0) hti
        have ht1 : t i1 ≤ -(1 / 2 - θ₀) := le_trans (hmono hi1) hti
        have hcsmall : c ≤ 1 / 192 := by simpa [θ₀] using hθsmall
        have hθc : θ₀ = c := rfl
        calc
          t i0 + t i1 ≤ -(1 / 2 - θ₀) + -(1 / 2 - θ₀) := add_le_add ht0 ht1
          _ ≤ -c := by nlinarith [hmargin, hcsmall, hθsmall, hθc]
    exact ⟨hfirst, hlast, hpair⟩
theorem prof_budget_bezout (d : ℕ) (hd : 3 ≤ d) :
    ∀ θ > 0, ∃ θ₁ > 0, ∀ (P : Finset (Pt d)) (X : Piece d) (ξ K : ℝ),
      PieceGood P θ₁ ξ K X → 0 ≤ X.width → ∀ j : ℕ, j ≤ d →
      ∀ 𝒜 : Finset (AffineVariety d),
        (∀ Z ∈ 𝒜, X.path.IsCarrier j Z ∧ ∃ x ∈ X.pts, toC x ∈ Z) →
        (∑ Z ∈ 𝒜, (Z.degree : ℝ) ≤
            eScale (cfgB P) X.width X.path.time j * Real.exp (θ * X.width)) ∧
        ((X.pts.filter (fun x => ∃ Z ∈ 𝒜, toC x ∈ Z)).card : ℝ) ≤
          (∑ Z ∈ 𝒜, (Z.degree : ℝ)) * tailScale (cfgB P) X.width X.path.time j *
            Real.exp (θ * X.width) := by
  intro θ hθ
  let θ₁ : ℝ := θ / (d : ℝ)
  have hdR : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hθ₁ : 0 < θ₁ := by dsimp [θ₁]; positivity
  have hθ₁d : (d : ℝ) * θ₁ = θ := by
    dsimp [θ₁]
    field_simp
  refine ⟨θ₁, hθ₁, ?_⟩
  intro P X ξ K hX hs j hj 𝒜 h𝒜
  by_cases hpts : X.pts.Nonempty
  · have hcutDegree : ∀ i : Fin d, 1 ≤ (X.path.cut i).totalDegree := by
      intro i
      exact dprofiles2_cut_degree_pos P X θ₁ ξ K hX hpts i
    let fpre : Fin j → Poly d := dprofiles2PrefixCut X.path hj
    have hpreDegree : ∀ i, 1 ≤ (fpre i).totalDegree := by
      intro i
      simpa [fpre, dprofiles2PrefixCut] using
        hcutDegree ⟨i.val, i.isLt.trans_le hj⟩
    have hsystemPrefix := dprofiles2_system_eq_prefix X.path hj
    have hcomponents : ∀ Z ∈ 𝒜,
        Z.IsComponentOf (Ideal.span (Set.range fpre)) := by
      intro Z hZ
      have hZcarrier : Z.ideal ∈ (X.path.system j).minimalPrimes := (h𝒜 Z hZ).1
      rw [hsystemPrefix] at hZcarrier
      exact hZcarrier
    have hpure : AffineFamily.IsPure 𝒜 (d - j) := by
      intro Z hZ
      obtain ⟨x, hx, hxZ⟩ := (h𝒜 Z hZ).2
      have hZlocal : Z ∈ X.path.localCarriers j (toC x) :=
        ⟨(h𝒜 Z hZ).1, hxZ⟩
      exact prof_partition_pure X x hx (hX.vanish x hx) (hX.proper x hx) j hj Z hZlocal
    have hsumBezout :
        (∑ Z ∈ 𝒜, Z.degree) ≤
          ∏ i : Fin j, ((fpre i).totalDegree : ℚ) :=
      TrackA.fa_bezout_components hj fpre hpreDegree 𝒜 hpure hcomponents
    have hpreReal :
        (∑ Z ∈ 𝒜, (Z.degree : ℝ)) ≤
          ∏ i : Fin j, ((fpre i).totalDegree : ℝ) := by
      calc
        (∑ Z ∈ 𝒜, (Z.degree : ℝ)) = ((∑ Z ∈ 𝒜, Z.degree : ℚ) : ℝ) := by norm_cast
        _ ≤ ∏ i : Fin j, (((fpre i).totalDegree : ℚ) : ℝ) := by exact_mod_cast hsumBezout
        _ = _ := by simp
    have hpreProduct := dprofiles2_prefix_degree_product P X θ₁ hX.degree j hj
    have hjR : (j : ℝ) ≤ (d : ℝ) := by exact_mod_cast hj
    have hjθ : (j : ℝ) * θ₁ ≤ θ := by
      calc
        (j : ℝ) * θ₁ ≤ (d : ℝ) * θ₁ := mul_le_mul_of_nonneg_right hjR hθ₁.le
        _ = θ := hθ₁d
    have hpreExp :
        Real.exp ((j : ℝ) * θ₁ * X.width) ≤ Real.exp (θ * X.width) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right hjθ hs
    have heScaleNonneg : 0 ≤ eScale (cfgB P) X.width X.path.time j := by
      unfold eScale cutScale testDeg
      apply Finset.prod_nonneg
      intro i hi
      dsimp [cfgB]
      positivity
    have hpreBound :
        ∏ i : Fin j, ((fpre i).totalDegree : ℝ) ≤
          eScale (cfgB P) X.width X.path.time j * Real.exp (θ * X.width) :=
      hpreProduct.trans (mul_le_mul_of_nonneg_left hpreExp heScaleNonneg)
    have hsumBound :
        (∑ Z ∈ 𝒜, (Z.degree : ℝ)) ≤
          eScale (cfgB P) X.width X.path.time j * Real.exp (θ * X.width) :=
      hpreReal.trans hpreBound
    let ftail : Fin (d - j) → Poly d := dprofiles2TailCut X.path hj
    have htailDegree : ∀ i, 1 ≤ (ftail i).totalDegree := by
      intro i
      simpa [ftail, dprofiles2TailCut] using
        hcutDegree ⟨j + i.val, by omega⟩
    let pointsOn (Z : AffineVariety d) : Finset (Pt d) :=
      X.pts.filter (fun x => toC x ∈ Z)
    have hcount (Z : AffineVariety d) (hZ : Z ∈ 𝒜) :
        ((pointsOn Z).card : ℝ) ≤
          (Z.degree : ℝ) * ∏ i : Fin (d - j), ((ftail i).totalDegree : ℝ) := by
      have hIsolated : ∀ x ∈ pointsOn Z, pointIdeal (toC x) ∈
          (Z.ideal ⊔ Ideal.span (Set.range ftail)).minimalPrimes := by
        intro x hx
        exact dprofiles2_final_point_minimal P X θ₁ ξ K hX x
          (Finset.mem_filter.mp hx).1 j hj Z ⟨(h𝒜 Z hZ).1, (Finset.mem_filter.mp hx).2⟩
      have hvanTail : ∀ x ∈ pointsOn Z, ∀ i,
          MvPolynomial.eval (toC x) (ftail i) = 0 := by
        intro x hx i
        exact hX.vanish x (Finset.mem_filter.mp hx).1 ⟨j + i.val, by omega⟩
      have hcountQ := dprofiles2_isolated_cut_product_bound Z
        ((h𝒜 Z hZ).1.isPrime) ftail (pointsOn Z) hvanTail htailDegree hIsolated
      exact_mod_cast hcountQ
    let unionPoints : Finset (Pt d) := X.pts.filter (fun x =>
      ∃ Z ∈ 𝒜, toC x ∈ Z)
    have hcover : unionPoints ⊆ 𝒜.biUnion pointsOn := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxP, hxA⟩
      rcases hxA with ⟨Z, hZ, hxZ⟩
      exact Finset.mem_biUnion.mpr ⟨Z, hZ, Finset.mem_filter.mpr ⟨hxP, hxZ⟩⟩
    have hcardCover :
        (unionPoints.card : ℝ) ≤ ∑ Z ∈ 𝒜, ((pointsOn Z).card : ℝ) := by
      calc
        (unionPoints.card : ℝ) ≤ ((𝒜.biUnion pointsOn).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hcover
        _ ≤ ∑ Z ∈ 𝒜, ((pointsOn Z).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
    have hsumCount :
        (∑ Z ∈ 𝒜, ((pointsOn Z).card : ℝ)) ≤
          (∑ Z ∈ 𝒜, (Z.degree : ℝ)) *
            (∏ i : Fin (d - j), ((ftail i).totalDegree : ℝ)) := by
      calc
        _ ≤ ∑ Z ∈ 𝒜, (Z.degree : ℝ) *
            ∏ i : Fin (d - j), ((ftail i).totalDegree : ℝ) := by
              apply Finset.sum_le_sum
              intro Z hZ
              exact hcount Z hZ
        _ = _ := by rw [Finset.sum_mul]
    have htailProduct := dprofiles2_tail_degree_product P X θ₁ hX.degree j hj
    have hdjR : ((d - j : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d j
    have hdjθ : ((d - j : ℕ) : ℝ) * θ₁ ≤ θ := by
      calc
        ((d - j : ℕ) : ℝ) * θ₁ ≤ (d : ℝ) * θ₁ := mul_le_mul_of_nonneg_right hdjR hθ₁.le
        _ = θ := hθ₁d
    have htailExp :
        Real.exp (((d - j : ℕ) : ℝ) * θ₁ * X.width) ≤ Real.exp (θ * X.width) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right hdjθ hs
    have htailScaleNonneg : 0 ≤ tailScale (cfgB P) X.width X.path.time j := by
      unfold tailScale cutScale testDeg
      apply Finset.prod_nonneg
      intro i hi
      dsimp [cfgB]
      positivity
    have htailBound :
        (∏ i : Fin (d - j), ((ftail i).totalDegree : ℝ)) ≤
          tailScale (cfgB P) X.width X.path.time j * Real.exp (θ * X.width) :=
      htailProduct.trans (mul_le_mul_of_nonneg_left htailExp htailScaleNonneg)
    have hsumDegNonneg : 0 ≤ ∑ Z ∈ 𝒜, (Z.degree : ℝ) := by
      apply Finset.sum_nonneg
      intro Z hZ
      have hIrred := (hpure Z hZ).1
      have hq : 0 ≤ Z.degree := by
        change 0 ≤ OAI.QuarticPowerFree.affineDegree Z.ideal
        have h := OAI.QuarticPowerFree.one_le_affineDegree Z.ideal hIrred.ne_top
        linarith
      exact_mod_cast hq
    constructor
    · exact hsumBound
    · calc
        (unionPoints.card : ℝ) ≤ _ := hcardCover.trans hsumCount
        _ ≤ (∑ Z ∈ 𝒜, (Z.degree : ℝ)) *
            (tailScale (cfgB P) X.width X.path.time j * Real.exp (θ * X.width)) :=
              mul_le_mul_of_nonneg_left htailBound hsumDegNonneg
        _ = _ := by ring
  · have hXempty : X.pts = ∅ := Finset.not_nonempty_iff_eq_empty.mp hpts
    have hAempty : 𝒜 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro Z hZ
      obtain ⟨x, hx, _⟩ := (h𝒜 Z hZ).2
      exact hpts ⟨x, hx⟩
    constructor
    · have hBnonneg : 0 ≤ cfgB P := by
        dsimp [cfgB]
        exact Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hscale : 0 ≤ eScale (cfgB P) X.width X.path.time j := by
        unfold eScale cutScale testDeg
        apply Finset.prod_nonneg
        intro i hi
        dsimp [cfgB]
        positivity
      simpa [hAempty] using mul_nonneg hscale (Real.exp_nonneg _)
    · simp [hXempty, hAempty]
theorem prof_budget_rank (d : ℕ) (hd : 3 ≤ d) :
    ∃ Cd : ℝ, 0 < Cd ∧ ∀ θ > 0, ∀ α₀ > 0, ∃ θ₁ > 0, ∃ s₁ : ℝ,
      ∀ (P : Finset (Pt d)) (X : Piece d) (ξ K : ℝ), 0 < ξ → 1 ≤ K →
        PieceGood P θ₁ ξ K X → s₁ ≤ X.width →
        ∀ j : ℕ, j ≤ d → ∀ b : ℝ, OnPlateau X.path.time j ξ b →
          1 ≤ testDeg (cfgB P) X.width b →
          ∀ S ⊆ X.pts, α₀ * X.pts.card ≤ S.card →
            sigma (cfgB P) X.width X.path.time b * Real.exp (-(Cd * ξ + θ) * X.width) ≤
              hilbertOfSet (toC '' (S : Set (Pt d))) ⌊testDeg (cfgB P) X.width b⌋₊ := by
  exact budget_rank_proof d hd
set_option maxHeartbeats 500000 in
theorem prof_budget_sum (d : ℕ) (hd : 3 ≤ d) :
    ∀ θ > 0, ∃ θ₁ > 0, ∃ ξ₀ > 0, ∃ s₁ : ℝ, ∀ (P : Finset (Pt d)) (X : Piece d) (ξ K : ℝ),
      0 < ξ → ξ ≤ ξ₀ → 1 ≤ K → PieceGood P θ₁ ξ K X → s₁ ≤ X.width →
        |∑ i, X.path.time i| ≤ θ := by
  intro θ hθ
  obtain ⟨Cd, hCd, hRank⟩ := prof_budget_rank d hd
  let θr : ℝ := θ / 4
  have hθr : 0 < θr := by dsimp [θr]; positivity
  obtain ⟨θr₁, hθr₁, sr, hRank⟩ := hRank θr hθr 1 (by norm_num)
  let θb : ℝ := θ / 8
  have hθb : 0 < θb := by dsimp [θb]; positivity
  obtain ⟨θb₁, hθb₁, hBezout⟩ := prof_budget_bezout d hd θb hθb
  let θ₁ : ℝ := min (min θr₁ θb₁) (θ / 8)
  have hθ₁ : 0 < θ₁ := by dsimp [θ₁]; positivity
  have hθ₁r : θ₁ ≤ θr₁ := by
    dsimp [θ₁]
    exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hθ₁b : θ₁ ≤ θb₁ := by
    dsimp [θ₁]
    exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hθ₁small : θ₁ ≤ θ / 8 := by
    dsimp [θ₁]
    exact min_le_right _ _
  let ξ₀ : ℝ := θ / (4 * Cd)
  have hξ₀ : 0 < ξ₀ := by dsimp [ξ₀]; positivity
  let s₁ : ℝ := max sr 1
  have hs₁ : 0 < s₁ := by dsimp [s₁]; positivity
  refine ⟨θ₁, hθ₁, ξ₀, hξ₀, s₁, ?_⟩
  intro P X ξ K hξ hξ₀K hK hX hs
  have hspos : 0 < X.width := lt_of_lt_of_le hs₁ hs
  have hsnonneg : 0 ≤ X.width := hspos.le
  have hsr : sr ≤ X.width := le_trans (le_max_left _ _) hs
  have hNbase : 0 ≤ cfgN P := by dsimp [cfgN]; positivity
  have hBnonneg : 0 ≤ cfgB P := by dsimp [cfgB]; positivity
  have hlog : 0 < Real.log (cfgB P) := by
    obtain ⟨a, ha⟩ := hX.width_dyadic
    have hpow : 0 < (2 : ℝ) ^ a := by positivity
    rw [ha] at hspos
    exact (div_pos_iff_of_pos_right hpow).mp hspos
  have hBgt : 1 < cfgB P := (Real.log_pos_iff hBnonneg).mp hlog
  have hNpos : 0 < cfgN P := by
    by_contra hn
    have hn0 : cfgN P = 0 := le_antisymm (le_of_not_gt hn) hNbase
    have hcard0R : (P.card : ℝ) = 0 := by simpa [cfgN] using hn0
    have hcard0 : P.card = 0 := by exact_mod_cast hcard0R
    have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have hexpne : (1 : ℝ) / (d : ℝ) ≠ 0 := div_ne_zero one_ne_zero hdne
    have hBzero : cfgB P = 0 := by
      rw [cfgB, hcard0]
      simpa only [Nat.cast_zero] using Real.zero_rpow hexpne
    linarith
  have hXsizePos : 0 < cfgN P * Real.exp (-θ₁ * X.width) :=
    mul_pos hNpos (Real.exp_pos _)
  have hXcardPosR : 0 < (X.pts.card : ℝ) := lt_of_lt_of_le hXsizePos hX.size
  have hXcardPos : 0 < X.pts.card := by exact_mod_cast hXcardPosR
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hXcardPos
  have hXr : PieceGood P θr₁ ξ K X :=
    dprofiles2_pieceGood_mono P X hθ₁r hsnonneg hX
  have hXb : PieceGood P θb₁ ξ K X :=
    dprofiles2_pieceGood_mono P X hθ₁b hsnonneg hX
  have hBpow : cfgB P ^ d = cfgN P := by
    dsimp [cfgB, cfgN]
    have hPcardNonneg : 0 ≤ (P.card : ℝ) := Nat.cast_nonneg _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hPcardNonneg]
    have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have hpow : (1 : ℝ) / (d : ℝ) * (d : ℝ) = 1 := by field_simp
    rw [hpow, Real.rpow_one]
  let Dprod : ℝ := ∏ i : Fin d, cutScale (cfgB P) X.width X.path.time i
  have hDprodNonneg : 0 ≤ Dprod := by
    apply Finset.prod_nonneg
    intro i hi
    unfold cutScale testDeg
    exact mul_nonneg hBnonneg (Real.exp_nonneg _)
  let Tsum : ℝ := ∑ i : Fin d, X.path.time i
  have hDprodEq : Dprod = cfgN P * Real.exp (Tsum * X.width) := by
    calc
      Dprod = (∏ i : Fin d, cfgB P) * (∏ i : Fin d, Real.exp (X.path.time i * X.width)) := by
        simp [Dprod, cutScale, testDeg, Finset.prod_mul_distrib]
      _ = cfgB P ^ d * Real.exp (∑ i : Fin d, X.path.time i * X.width) := by
        simp [Finset.prod_const, Fintype.card_fin, ← Real.exp_sum]
      _ = cfgN P * Real.exp (Tsum * X.width) := by
        rw [hBpow, Finset.sum_mul]
  let b : ℝ := 2 + θr₁ + ξ
  have hplateau : OnPlateau X.path.time d ξ b := by
    intro i
    constructor
    · intro _
      have hi := (hXr.time_range i).2
      dsimp [b]
      linarith
    · intro hi
      omega
  have htest : 1 ≤ testDeg (cfgB P) X.width b := by
    have hExp : 1 ≤ Real.exp (b * X.width) :=
      Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) hsnonneg)
    unfold testDeg
    exact one_le_mul_of_one_le_of_one_le hBgt.le hExp
  have hDleT (i : Fin d) : cutScale (cfgB P) X.width X.path.time i ≤
      testDeg (cfgB P) X.width b := by
    unfold cutScale testDeg
    apply mul_le_mul_of_nonneg_left _ hBnonneg
    apply Real.exp_le_exp.mpr
    have hi := (hXr.time_range i).2
    dsimp [b]
    exact mul_le_mul_of_nonneg_right (by linarith) hsnonneg
  have hsigma : sigma (cfgB P) X.width X.path.time b = Dprod := by
    unfold sigma Dprod
    apply Finset.prod_congr rfl
    intro i hi
    exact min_eq_right (hDleT i)
  have hRankAt := hRank P X ξ K hξ hK hXr hsr d (by omega) b hplateau htest
    X.pts subset_rfl (by simp)
  have hHilbert :
      hilbertOfSet (toC '' (X.pts : Set (Pt d))) ⌊testDeg (cfgB P) X.width b⌋₊ ≤ X.pts.card :=
    dprofiles2_hilbertOfSet_image_le_card toC X.pts _
  have hDexp : Dprod * Real.exp (-(Cd * ξ + θr) * X.width) ≤ cfgN P := by
    calc
      Dprod * Real.exp (-(Cd * ξ + θr) * X.width) =
          sigma (cfgB P) X.width X.path.time b * Real.exp (-(Cd * ξ + θr) * X.width) := by
            rw [hsigma]
      _ ≤ hilbertOfSet (toC '' (X.pts : Set (Pt d)))
          ⌊testDeg (cfgB P) X.width b⌋₊ := hRankAt
      _ ≤ (X.pts.card : ℝ) := by exact_mod_cast hHilbert
      _ ≤ cfgN P := by
        change (X.pts.card : ℝ) ≤ (P.card : ℝ)
        exact_mod_cast Finset.card_le_card hX.subset
  have hDupper : Dprod ≤ cfgN P * Real.exp ((Cd * ξ + θr) * X.width) := by
    calc
      Dprod = (Dprod * Real.exp (-(Cd * ξ + θr) * X.width)) *
          Real.exp ((Cd * ξ + θr) * X.width) := by
        rw [mul_assoc, ← Real.exp_add]
        have harg : -(Cd * ξ + θr) * X.width + (Cd * ξ + θr) * X.width = 0 := by ring
        rw [harg, Real.exp_zero, mul_one]
      _ ≤ cfgN P * Real.exp ((Cd * ξ + θr) * X.width) :=
        mul_le_mul_of_nonneg_right hDexp (Real.exp_nonneg _)
  have hExpUpper : Real.exp (Tsum * X.width) ≤ Real.exp ((Cd * ξ + θr) * X.width) := by
    have h := hDupper
    rw [hDprodEq] at h
    exact (mul_le_mul_iff_of_pos_left hNpos).mp h
  have hTsumUpper : Tsum ≤ Cd * ξ + θr :=
    (mul_le_mul_iff_of_pos_right hspos).mp (Real.exp_le_exp.mp hExpUpper)
  let top : AffineVariety d := AffineVariety.whole
  let 𝒜 : Finset (AffineVariety d) := {top}
  have hsys0 : X.path.system 0 = ⊥ := by simp [CutPath.system]
  have htopIdeal : top.ideal = ⊥ := by
    dsimp [top, AffineVariety.whole, AffineVariety.ofIdeal]
    exact Ideal.radical_bot_of_isReduced
  have htopCarrier : X.path.IsCarrier 0 top := by
    change top.ideal ∈ (X.path.system 0).minimalPrimes
    rw [hsys0, htopIdeal]
    rw [Ideal.minimalPrimes_eq_subsingleton_self]
    simp
  have htopPoint (x : Pt d) : toC x ∈ top := by
    change toC x ∈ top.points
    simp [top, AffineVariety.whole, AffineVariety.ofIdeal, AffineVariety.points]
  have hA : ∀ Z ∈ 𝒜, X.path.IsCarrier 0 Z ∧ ∃ x ∈ X.pts, toC x ∈ Z := by
    intro Z hZ
    have hZeq : Z = top := Finset.mem_singleton.mp hZ
    subst Z
    exact ⟨htopCarrier, x₀, hx₀, htopPoint x₀⟩
  obtain ⟨hdeg, hmass⟩ := hBezout P X ξ K hXb hsnonneg 0 (by omega) 𝒜 hA
  have hdegExp : (∑ Z ∈ 𝒜, (Z.degree : ℝ)) ≤ Real.exp (θb * X.width) := by
    simpa [𝒜, eScale] using hdeg
  have hfilter : X.pts.filter (fun y => ∃ Z ∈ 𝒜, toC y ∈ Z) = X.pts := by
    ext y
    constructor
    · intro hy
      exact (Finset.mem_filter.mp hy).1
    · intro hy
      apply Finset.mem_filter.mpr
      refine ⟨hy, ?_⟩
      exact ⟨top, by simp [𝒜], htopPoint y⟩
  have htail0 : tailScale (cfgB P) X.width X.path.time 0 = Dprod := by
    simp [Dprod, tailScale]
  have hmass' : (X.pts.card : ℝ) ≤
      (∑ Z ∈ 𝒜, (Z.degree : ℝ)) * tailScale (cfgB P) X.width X.path.time 0 *
        Real.exp (θb * X.width) := by
    simpa [hfilter] using hmass
  have hmassBound : (X.pts.card : ℝ) ≤ Dprod * Real.exp ((2 * θb) * X.width) := by
    calc
      (X.pts.card : ℝ) ≤
          (∑ Z ∈ 𝒜, (Z.degree : ℝ)) * Dprod * Real.exp (θb * X.width) := by
            simpa [htail0] using hmass'
      _ = (∑ Z ∈ 𝒜, (Z.degree : ℝ)) *
          (Dprod * Real.exp (θb * X.width)) := by ring
      _ ≤ Real.exp (θb * X.width) * (Dprod * Real.exp (θb * X.width)) :=
        mul_le_mul_of_nonneg_right hdegExp (mul_nonneg hDprodNonneg (Real.exp_nonneg _))
      _ = Dprod * Real.exp ((2 * θb) * X.width) := by
        calc
          _ = Dprod * (Real.exp (θb * X.width) * Real.exp (θb * X.width)) := by ring
          _ = Dprod * Real.exp (θb * X.width + θb * X.width) := by rw [← Real.exp_add]
          _ = _ := by congr 1; ring
  have hsizeMass : cfgN P * Real.exp (-θ₁ * X.width) ≤
      Dprod * Real.exp ((2 * θb) * X.width) := hX.size.trans hmassBound
  have hNlower : cfgN P ≤ Dprod * Real.exp ((θ₁ + 2 * θb) * X.width) := by
    calc
      cfgN P = (cfgN P * Real.exp (-θ₁ * X.width)) * Real.exp (θ₁ * X.width) := by
        calc
          _ = cfgN P * (Real.exp (-θ₁ * X.width) * Real.exp (θ₁ * X.width)) := by
            rw [← Real.exp_add]
            simp
          _ = _ := by ring
      _ ≤ (Dprod * Real.exp ((2 * θb) * X.width)) * Real.exp (θ₁ * X.width) :=
        mul_le_mul_of_nonneg_right hsizeMass (Real.exp_nonneg _)
      _ = Dprod * Real.exp ((θ₁ + 2 * θb) * X.width) := by
        calc
          _ = Dprod * (Real.exp ((2 * θb) * X.width) * Real.exp (θ₁ * X.width)) := by ring
          _ = Dprod * Real.exp ((2 * θb) * X.width + θ₁ * X.width) := by rw [← Real.exp_add]
          _ = _ := by congr 1; ring
  have hExpLower : 1 ≤ Real.exp ((Tsum + (θ₁ + 2 * θb)) * X.width) := by
    have hNlower' := hNlower
    rw [hDprodEq] at hNlower'
    have hNfact : cfgN P * Real.exp (Tsum * X.width) *
        Real.exp ((θ₁ + 2 * θb) * X.width) =
          cfgN P * Real.exp ((Tsum + (θ₁ + 2 * θb)) * X.width) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 1
      ring
    rw [hNfact] at hNlower'
    have hquot : cfgN P / cfgN P ≤ Real.exp ((Tsum + (θ₁ + 2 * θb)) * X.width) :=
      (div_le_iff₀ hNpos).2 (by simpa [mul_comm] using hNlower')
    simpa [hNpos.ne'] using hquot
  have hTsumLower : -(θ₁ + 2 * θb) ≤ Tsum := by
    have harg : 0 ≤ (Tsum + (θ₁ + 2 * θb)) * X.width := Real.one_le_exp_iff.mp hExpLower
    have harg' : 0 ≤ Tsum + (θ₁ + 2 * θb) :=
      (mul_nonneg_iff_of_pos_right hspos).mp harg
    linarith
  have herr : θ₁ + 2 * θb ≤ θ := by
    dsimp [θb]
    linarith only [hθ₁small, hθ]
  have hTsumLower' : -θ ≤ Tsum := le_trans (by nlinarith [herr]) hTsumLower
  have hCdξ : Cd * ξ ≤ θ / 4 := by
    calc
      Cd * ξ ≤ Cd * ξ₀ := mul_le_mul_of_nonneg_left hξ₀K hCd.le
      _ = θ / 4 := by dsimp [ξ₀]; field_simp
  have hTsumUpper' : Tsum ≤ θ := by
    calc
      Tsum ≤ Cd * ξ + θr := hTsumUpper
      _ ≤ θ := by
        dsimp [θr]
        linarith only [hCdξ, hθ]
  simpa [Tsum] using (abs_le.mpr ⟨hTsumLower', hTsumUpper'⟩)
theorem prof_budget (d : ℕ) (hd : 3 ≤ d) :
    ∃ c Cd : ℝ, 0 < c ∧ 0 < Cd ∧ ∀ θ > 0, ∀ α₀ > 0, ∃ θ₁ > 0, ∃ ξ₀ > 0, ∃ s₁ : ℝ,
      ∀ (P : Finset (Pt d)) (X : Piece d) (ξ K : ℝ), 0 < ξ → ξ ≤ ξ₀ → 1 ≤ K →
        PieceGood P θ₁ ξ K X → s₁ ≤ X.width →
        (|∑ i, X.path.time i| ≤ θ ∧
          X.path.time ⟨0, by omega⟩ ≤ -c ∧ c ≤ X.path.time ⟨d - 1, by omega⟩ ∧
          X.path.time ⟨0, by omega⟩ + X.path.time ⟨1, by omega⟩ ≤ -c) ∧
        (∀ j : ℕ, j ≤ d → ∀ 𝒜 : Finset (AffineVariety d),
          (∀ Z ∈ 𝒜, X.path.IsCarrier j Z ∧ ∃ x ∈ X.pts, toC x ∈ Z) →
          (∑ Z ∈ 𝒜, (Z.degree : ℝ) ≤
              eScale (cfgB P) X.width X.path.time j * Real.exp (θ * X.width)) ∧
          ((X.pts.filter (fun x => ∃ Z ∈ 𝒜, toC x ∈ Z)).card : ℝ) ≤
            (∑ Z ∈ 𝒜, (Z.degree : ℝ)) * tailScale (cfgB P) X.width X.path.time j *
              Real.exp (θ * X.width)) ∧
        (∀ j : ℕ, j ≤ d → ∀ b : ℝ, OnPlateau X.path.time j ξ b →
          1 ≤ testDeg (cfgB P) X.width b →
          ∀ S ⊆ X.pts, α₀ * X.pts.card ≤ S.card →
            sigma (cfgB P) X.width X.path.time b * Real.exp (-(Cd * ξ + θ) * X.width) ≤
              hilbertOfSet (toC '' (S : Set (Pt d))) ⌊testDeg (cfgB P) X.width b⌋₊) := by
  obtain ⟨c, θbal, hc, hθbal, hbalance⟩ := prof_budget_balance_arith d hd
  obtain ⟨Cd, hCd, hRank⟩ := prof_budget_rank d hd
  refine ⟨c, Cd, hc, hCd, ?_⟩
  intro θ hθ α₀ hα₀
  let θsumGoal : ℝ := min θ θbal
  have hθsumGoal : 0 < θsumGoal := by
    dsimp [θsumGoal]
    exact lt_min hθ hθbal
  obtain ⟨θsum', hθsum', ξ₀', hξ₀', ssum', hsum'⟩ :=
    prof_budget_sum d hd θsumGoal hθsumGoal
  obtain ⟨θbez', hθbez', hBezout'⟩ := prof_budget_bezout d hd θ hθ
  obtain ⟨θrank', hθrank', srank', hRank'⟩ := hRank θ hθ α₀ hα₀
  let θ₁' : ℝ := min (min θsum' θbez') (min θrank' θbal)
  let s₁' : ℝ := max (max ssum' srank') 0
  have hθ₁' : 0 < θ₁' := by dsimp [θ₁']; positivity
  have hθ₁sum' : θ₁' ≤ θsum' := by
    dsimp [θ₁']
    exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hθ₁bez' : θ₁' ≤ θbez' := by
    dsimp [θ₁']
    exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hθ₁rank' : θ₁' ≤ θrank' := by
    dsimp [θ₁']
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hθ₁bal' : θ₁' ≤ θbal := by
    dsimp [θ₁']
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hs₁'sum : ssum' ≤ s₁' := by
    dsimp [s₁']
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hs₁'rank : srank' ≤ s₁' := by
    dsimp [s₁']
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hs₁'nonneg : 0 ≤ s₁' := by
    dsimp [s₁']
    exact le_max_right _ _
  refine ⟨θ₁', hθ₁', ξ₀', hξ₀', s₁', ?_⟩
  intro P X ξ K hξ hξ₀X hK hX hs₁X
  have hsSum : ssum' ≤ X.width := le_trans hs₁'sum hs₁X
  have hsRank : srank' ≤ X.width := le_trans hs₁'rank hs₁X
  have hsnonneg : 0 ≤ X.width := le_trans hs₁'nonneg hs₁X
  have hXsum : PieceGood P θsum' ξ K X :=
    dprofiles2_pieceGood_mono P X hθ₁sum' hsnonneg hX
  have hXbez : PieceGood P θbez' ξ K X :=
    dprofiles2_pieceGood_mono P X hθ₁bez' hsnonneg hX
  have hXrank : PieceGood P θrank' ξ K X :=
    dprofiles2_pieceGood_mono P X hθ₁rank' hsnonneg hX
  have hXbal : PieceGood P θbal ξ K X :=
    dprofiles2_pieceGood_mono P X hθ₁bal' hsnonneg hX
  have htimesum := hsum' P X ξ K hξ hξ₀X hK hXsum hsSum
  have htimesumBal : |∑ i, X.path.time i| ≤ θbal := by
    exact le_trans htimesum (min_le_right θ θbal)
  obtain ⟨i, hi⟩ := hXbal.imbalance
  have hiBal : 1 / 2 - θbal ≤ |X.path.time i| := by
    exact le_trans (by nlinarith [hθ₁bal']) hi
  obtain ⟨hfirst, hlast, hpair⟩ :=
    hbalance X.path.time hXbal.mono htimesumBal ⟨i, hiBal⟩
  refine ⟨⟨?_, hfirst, hlast, hpair⟩, ?_, ?_⟩
  · exact le_trans htimesum (min_le_left θ θbal)
  · intro j hj 𝒜 h𝒜
    exact hBezout' P X ξ K hXbez hsnonneg j hj 𝒜 h𝒜
  · intro j hj b hb hT S hS hcard
    exact hRank' P X ξ K hξ hK hXrank hsRank j hj b hb hT S hS hcard
end
end TrackD
end DistinctDistances
end

-- DistinctDistances.TrackD.Profiles.JacobianGeometry
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
def evaluatedJacobian (E : List (Poly d)) (x : Point d) :
    Matrix (Fin E.length) (Fin d) ℂ :=
  (TrackA.jacobian E).map (MvPolynomial.eval x)
set_option maxHeartbeats 1000000 in
theorem evaluatedJacobian_kernel (E : List (Poly d)) (x : Point d) :
    LinearMap.ker (evaluatedJacobian E x).mulVecLin = jacKer E.toFinset x := by
  ext v
  simp only [LinearMap.mem_ker, jacKer, Submodule.mem_iInf]
  constructor
  · intro hv f hf
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hf)
    have h := congrFun hv i
    have h' : differential (E.get i) x v = 0 := by
      simpa [evaluatedJacobian, TrackA.jacobian, Matrix.mulVecLin_apply,
        Matrix.mulVec, dotProduct, differential, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul] using h
    simpa only [hi] using h'
  · intro hv
    funext i
    have h := hv (E.get i) (List.mem_toFinset.mpr (List.get_mem E i))
    simpa [evaluatedJacobian, TrackA.jacobian, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, differential, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul] using h
set_option maxHeartbeats 1000000 in
theorem minor_certificate_finrank (E : List (Poly d)) (q : ℕ) (g : Poly d)
    (hg : g ∈ Submodule.span ℂ (TrackA.jacobianMinors E q))
    (x : Point d) (hx : MvPolynomial.eval x g ≠ 0) :
    Module.finrank ℂ (jacKer E.toFinset x) + q ≤ d := by
  have hex : ∃ f ∈ TrackA.jacobianMinors E q, MvPolynomial.eval x f ≠ 0 := by
    by_contra hn
    push Not at hn
    have hzero : ∀ p ∈ Submodule.span ℂ (TrackA.jacobianMinors E q),
        MvPolynomial.eval x p = 0 := by
      intro p hp
      induction hp using Submodule.span_induction with
      | mem f hf => exact hn f hf
      | zero => simp
      | add f h hf hh ihf ihh => simp [map_add, ihf, ihh]
      | smul a f hf ih => simpa using congrArg (fun z : ℂ => a * z) ih
    exact hx (hzero g hg)
  obtain ⟨f, ⟨rows, cols, rfl⟩, hf⟩ := hex
  have hdet : ((evaluatedJacobian E x).submatrix rows cols).det ≠ 0 := by
    have heq : ((evaluatedJacobian E x).submatrix rows cols).det =
        MvPolynomial.eval x ((TrackA.jacobian E).submatrix rows cols).det := by
      rw [RingHom.map_det]
      rfl
    rw [heq]
    exact hf
  have hrank : q ≤ (evaluatedJacobian E x).rank := by
    have h := Matrix.rank_submatrix_le (evaluatedJacobian E x) rows cols
    rwa [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at h
  have hdim := LinearMap.finrank_range_add_finrank_ker (evaluatedJacobian E x).mulVecLin
  rw [evaluatedJacobian_kernel] at hdim
  have hdim' : (evaluatedJacobian E x).rank + Module.finrank ℂ (jacKer E.toFinset x) = d := by
    simpa [Matrix.rank] using hdim
  omega
set_option maxHeartbeats 1000000 in
theorem polynomial_matrix_rank_open (M : Matrix (Fin d) (Fin d) (Poly d)) (x : Point d) :
    ∃ g : Poly d, MvPolynomial.eval x g ≠ 0 ∧
      ∀ y : Point d, MvPolynomial.eval y g ≠ 0 →
        (M.map (MvPolynomial.eval x)).rank ≤ (M.map (MvPolynomial.eval y)).rank := by
  obtain ⟨V, U, e, _, _, hnormal⟩ := Matrix.exists_rank_normal_form (M.map (MvPolynomial.eval x))
  let r := (M.map (MvPolynomial.eval x)).rank
  let rows : Fin r → Fin d := fun i => e.symm (Sum.inl i)
  let N := V.map MvPolynomial.C * M * U.map MvPolynomial.C
  let P := N.submatrix rows rows
  have hmap (y : Point d) : N.map (MvPolynomial.eval y) = V * M.map (MvPolynomial.eval y) * U := by
    have hV : (V.map MvPolynomial.C).map (MvPolynomial.eval y) = V := by
      ext i j
      simp
    have hU : (U.map MvPolynomial.C).map (MvPolynomial.eval y) = U := by
      ext i j
      simp
    simp only [N, Matrix.map_mul, hV, hU]
  have hP : P.map (MvPolynomial.eval x) = 1 := by
    change (N.map (MvPolynomial.eval x)).submatrix rows rows = 1
    rw [hmap, hnormal]
    ext i j
    simp [rows, Matrix.submatrix, Matrix.fromBlocks, Matrix.one_apply]
  have hdet : MvPolynomial.eval x P.det = 1 := by
    rw [RingHom.map_det]
    change (P.map (MvPolynomial.eval x)).det = 1
    rw [hP, Matrix.det_one]
  refine ⟨P.det, by rw [hdet]; exact one_ne_zero, ?_⟩
  intro y hy
  have hyP : (P.map (MvPolynomial.eval y)).det ≠ 0 := by
    change ((MvPolynomial.eval y).mapMatrix P).det ≠ 0
    rwa [← RingHom.map_det]
  calc
    (M.map (MvPolynomial.eval x)).rank = (P.map (MvPolynomial.eval y)).rank := by
      rw [Matrix.rank_of_det_ne_zero hyP, Fintype.card_fin]
    _ ≤ (N.map (MvPolynomial.eval y)).rank :=
      Matrix.rank_submatrix_le (N.map (MvPolynomial.eval y)) rows rows
    _ ≤ (M.map (MvPolynomial.eval y)).rank := by
      rw [hmap]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
set_option maxHeartbeats 1000000 in
theorem tangent_square_equations (X : AffineVariety d) (x : Point d) :
    ∃ f : Fin d → Poly d, (∀ i, f i ∈ X.ideal) ∧
      LinearMap.ker (Matrix.map (fun i j => MvPolynomial.pderiv j (f i) :
        Matrix (Fin d) (Fin d) (Poly d)) (MvPolynomial.eval x)).mulVecLin =
        X.tangentSpace x := by
  let S : Set (Module.Dual ℂ (Point d)) := {l | ∃ p ∈ X.ideal, differential p x = l}
  let r := Module.finrank ℂ (Submodule.span ℂ S)
  obtain ⟨v, hv, hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  have hr : r ≤ d := by
    have h := Submodule.finrank_le (Submodule.span ℂ S)
    simpa [r, Subspace.dual_finrank_eq] using h
  have hchoose (i : Fin r) : ∃ p ∈ X.ideal, differential p x = v i := hv i
  choose p hp hdiff using hchoose
  let f : Fin d → Poly d := fun i => if hi : i.val < r then p ⟨i.val, hi⟩ else 0
  have hf : ∀ i, f i ∈ X.ideal := by
    intro i
    dsimp [f]
    split_ifs with hi
    · exact hp ⟨i.val, hi⟩
    · exact X.ideal.zero_mem
  refine ⟨f, hf, ?_⟩
  ext u
  simp only [LinearMap.mem_ker, AffineVariety.tangentSpace, Submodule.mem_iInf]
  constructor
  · intro hu q
    have huv : ∀ i : Fin r, v i u = 0 := by
      intro i
      have h := congrFun hu (⟨i.val, i.isLt.trans_le hr⟩ : Fin d)
      change (∑ k, MvPolynomial.eval x (MvPolynomial.pderiv k
        (f ⟨i.val, i.isLt.trans_le hr⟩)) * u k) = 0 at h
      have hfval : f ⟨i.val, i.isLt.trans_le hr⟩ = p i := by simp [f, i.isLt]
      simpa [Matrix.mulVecLin_apply, Matrix.map_apply, Matrix.mulVec, dotProduct,
        hfval, ← hdiff i, differential, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul] using h
    have hq : differential q.val x ∈ Submodule.span ℂ (Set.range v) := by
      rw [hspan]
      exact Submodule.subset_span ⟨q.val, q.property, rfl⟩
    have hzero : ∀ l ∈ Submodule.span ℂ (Set.range v), l u = 0 := by
      intro l hl
      induction hl using Submodule.span_induction with
      | mem l hl => obtain ⟨i, rfl⟩ := hl; exact huv i
      | zero => simp
      | add a b ha hb iha ihb => simp [iha, ihb]
      | smul c a ha ih => simp [ih]
    exact hzero _ hq
  · intro hu
    funext i
    have h := hu ⟨f i, hf i⟩
    change (∑ k, MvPolynomial.eval x (MvPolynomial.pderiv k (f i)) * u k) = 0
    simpa [differential, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul] using h
set_option maxHeartbeats 1000000 in
theorem tangent_finrank_ge_dimension (X : AffineVariety d) (hX : X.IsIrreducible)
    (x : Point d) (hx : x ∈ X) : X.dimension ≤ Module.finrank ℂ (X.tangentSpace x) := by
  obtain ⟨f, hf, hker⟩ := tangent_square_equations X x
  let M : Matrix (Fin d) (Fin d) (Poly d) := fun i j => MvPolynomial.pderiv j (f i)
  obtain ⟨g, hgx, hgrank⟩ := polynomial_matrix_rank_open M x
  have hopen : ForGeneralPoint X (fun y => MvPolynomial.eval y g ≠ 0) :=
    ⟨g, ⟨x, hx, hgx⟩, fun y hy hgy => hgy⟩
  obtain ⟨y, hy, hdim, hgy⟩ := ((general_tangent_finrank X hX).and hX hopen).exists
  have hle : X.tangentSpace y ≤ LinearMap.ker (M.map (MvPolynomial.eval y)).mulVecLin := by
    intro u hu
    rw [LinearMap.mem_ker]
    funext i
    have h := (Submodule.mem_iInf _).mp hu ⟨f i, hf i⟩
    change (∑ k, MvPolynomial.eval y (MvPolynomial.pderiv k (f i)) * u k) = 0
    simpa [differential, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul] using h
  have hmono := Submodule.finrank_mono hle
  rw [hdim] at hmono
  have hrank := hgrank y hgy
  have hxsum := LinearMap.finrank_range_add_finrank_ker (K := ℂ)
    (M.map (MvPolynomial.eval x)).mulVecLin
  have hysum := LinearMap.finrank_range_add_finrank_ker (K := ℂ)
    (M.map (MvPolynomial.eval y)).mulVecLin
  change LinearMap.ker (M.map (MvPolynomial.eval x)).mulVecLin = X.tangentSpace x at hker
  rw [hker] at hxsum
  change (M.map (MvPolynomial.eval x)).rank +
    Module.finrank ℂ (X.tangentSpace x) = Module.finrank ℂ (Point d) at hxsum
  change (M.map (MvPolynomial.eval y)).rank +
    Module.finrank ℂ (LinearMap.ker (M.map (MvPolynomial.eval y)).mulVecLin) =
      Module.finrank ℂ (Point d) at hysum
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hxsum hysum
  have hbound : Module.finrank ℂ (LinearMap.ker (M.map (MvPolynomial.eval y)).mulVecLin) ≤
      Module.finrank ℂ (X.tangentSpace x) := by omega
  exact hmono.trans hbound
theorem tangent_le_jacKer (Z : AffineVariety d) (E : Finset (Poly d))
    (hE : ∀ f ∈ E, f ∈ Z.ideal) (x : Point d) : Z.tangentSpace x ≤ jacKer E x := by
  intro v hv
  simp only [jacKer, Submodule.mem_iInf]
  intro f hf
  exact (Submodule.mem_iInf _).mp hv ⟨f, hE f hf⟩
set_option maxHeartbeats 1000000 in
theorem carrier_smooth_of_minor (Z : AffineVariety d) (hZ : Z.IsIrreducible)
    (j : ℕ) (hj : j ≤ d) (hdim : Z.dimension = d - j)
    (E : List (Poly d)) (hE : ∀ f ∈ E, f ∈ Z.ideal)
    (g : Poly d) (hg : g ∈ Submodule.span ℂ (TrackA.jacobianMinors E j))
    (x : Point d) (hx : x ∈ Z) (hgx : MvPolynomial.eval x g ≠ 0) :
    Z.IsSmoothAt x ∧ Z.tangentSpace x = jacKer E.toFinset x := by
  have hle := tangent_le_jacKer Z E.toFinset (fun f hf => hE f (List.mem_toFinset.mp hf)) x
  have hlo := tangent_finrank_ge_dimension Z hZ x hx
  have hhi := minor_certificate_finrank E j g hg x hgx
  have heq := Submodule.eq_of_le_of_finrank_le hle (by rw [hdim] at hlo; omega)
  have htandim : Module.finrank ℂ (Z.tangentSpace x) = Z.dimension := by
    have hm := Submodule.finrank_mono hle
    rw [hdim] at hlo ⊢
    omega
  refine ⟨⟨hx, ?_⟩, heq⟩
  rw [Z.localDimension_eq_dimension x hZ hx]
  exact htandim
theorem local_carrier_exists (X : Piece d) (x : Pt d) (hx : x ∈ X.pts)
    (hvan : ∀ i, MvPolynomial.eval (toC x) (X.path.cut i) = 0) (j : ℕ) :
    ∃ Z, Z ∈ X.path.localCarriers j (toC x) := by
  have hsys : X.path.system j ≤ pointIdeal (toC x) := by
    apply Ideal.span_le.mpr
    rintro f ⟨i, hi, rfl⟩
    change X.path.cut i ∈ MvPolynomial.vanishingIdeal ℂ {toC x}
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro y hy
    have hyx : y = toC x := Set.mem_singleton_iff.mp hy
    subst y
    exact hvan i
  obtain ⟨I, hI, hIx⟩ := Ideal.exists_minimalPrimes_le hsys
  let Z : AffineVariety d := ⟨I, hI.isPrime.isRadical⟩
  refine ⟨Z, hI, ?_⟩
  intro f hf
  exact MvPolynomial.mem_vanishingIdeal_iff.mp (hIx hf) (toC x) (by simp)
def FamilyJacRegularAt (F : AffineFamily.Family d) (E : List (Poly d)) (g : Poly d)
    (y : Point d) : Prop :=
  MvPolynomial.eval y g ≠ 0 ∧
    ∃ Z, (Z ∈ F ∧ y ∈ Z) ∧
      (∀ Z', Z' ∈ F ∧ y ∈ Z' → Z' = Z) ∧
      Z.IsSmoothAt y ∧ Z.tangentSpace y = jacKer E.toFinset y
set_option maxHeartbeats 1000000 in
theorem jacobian_bad_points_accounting (X : Piece d) (j : ℕ) (hj : j ≤ d)
    (hvan : ∀ x ∈ X.pts, ∀ i, MvPolynomial.eval (toC x) (X.path.cut i) = 0)
    (F bad : AffineFamily.Family d) (E : List (Poly d)) (g : Poly d)
    (hF : ∀ x ∈ X.pts, ∀ Z ∈ X.path.localCarriers j (toC x), Z ∈ F)
    (hpure : AffineFamily.IsPure F (d - j))
    (hE : ∀ Z ∈ F, ∀ f ∈ E, f ∈ Z.ideal)
    (hg : g ∈ Submodule.span ℂ (TrackA.jacobianMinors E j))
    (hproper : ∀ Z ∈ F, Z ∉ bad → g ∉ Z.ideal)
    (hunique : ∀ y : Point d, MvPolynomial.eval y g ≠ 0 →
      ∀ Z ∈ F, ∀ Z' ∈ F, y ∈ Z → y ∈ Z' → Z = Z')
    (δ ε : ℝ)
    (hbad : ((X.pts.filter (fun x => ∃ Z ∈ X.path.localCarriers j (toC x),
      Z ∈ bad)).card : ℝ) ≤ δ * X.pts.card)
    (hcuts : ((X.pts.filter (fun x => ∃ Z ∈ X.path.localCarriers j (toC x),
      g ∉ Z.ideal ∧ MvPolynomial.eval (toC x) g = 0)).card : ℝ) ≤ ε * X.pts.card) :
    ((X.pts.filter (fun x => ¬ FamilyJacRegularAt F E g (toC x))).card : ℝ) ≤
      (δ + ε) * X.pts.card := by
  let B := X.pts.filter (fun x => ∃ Z ∈ X.path.localCarriers j (toC x), Z ∈ bad)
  let C := X.pts.filter (fun x => ∃ Z ∈ X.path.localCarriers j (toC x),
    g ∉ Z.ideal ∧ MvPolynomial.eval (toC x) g = 0)
  have hsub : X.pts.filter (fun x => ¬ FamilyJacRegularAt F E g (toC x)) ⊆ B ∪ C := by
    intro x hx
    obtain ⟨hxX, hnot⟩ := Finset.mem_filter.mp hx
    obtain ⟨Z, hZ⟩ := local_carrier_exists X x hxX (hvan x hxX) j
    have hZF := hF x hxX Z hZ
    by_cases hzero : MvPolynomial.eval (toC x) g = 0
    · by_cases hZbad : Z ∈ bad
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxX, Z, hZ, hZbad⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hxX, Z, hZ, hproper Z hZF hZbad, hzero⟩)
    · apply False.elim
      apply hnot
      refine ⟨hzero, Z, ⟨hZF, hZ.2⟩, ?_, ?_⟩
      · intro Z' hZ'
        exact hunique (toC x) hzero Z' hZ'.1 Z hZF hZ'.2 hZ.2
      · exact carrier_smooth_of_minor Z (hpure Z hZF).1 j hj (hpure Z hZF).2
          E (hE Z hZF) g hg (toC x) hZ.2 hzero
  have hcard : (X.pts.filter (fun x => ¬ FamilyJacRegularAt F E g (toC x))).card ≤
      B.card + C.card := (Finset.card_le_card hsub).trans (Finset.card_union_le B C)
  have hcardR : ((X.pts.filter (fun x => ¬ FamilyJacRegularAt F E g (toC x))).card : ℝ) ≤
      (B.card : ℝ) + C.card := by exact_mod_cast hcard
  calc
    _ ≤ (B.card : ℝ) + C.card := hcardR
    _ ≤ δ * X.pts.card + ε * X.pts.card := add_le_add hbad hcuts
    _ = (δ + ε) * X.pts.card := by ring
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.PoolFamilies
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
def pieceCarrierFamily (X : Piece d) (j : ℕ) : AffineFamily.Family d :=
  (pathComponents X.path j).filter (fun Z => ∃ x ∈ X.pts, toC x ∈ Z)
def poolCarrierFamily (pl : Finset (Piece d)) (j : ℕ) : AffineFamily.Family d :=
  pl.biUnion (fun X => pieceCarrierFamily X j)
theorem mem_pieceCarrierFamily (X : Piece d) (j : ℕ) (Z : AffineVariety d) :
    Z ∈ pieceCarrierFamily X j ↔ X.path.IsCarrier j Z ∧ ∃ x ∈ X.pts, toC x ∈ Z := by
  simp only [pieceCarrierFamily, Finset.mem_filter, mem_pathComponents_iff]
theorem mem_poolCarrierFamily (pl : Finset (Piece d)) (j : ℕ) (Z : AffineVariety d) :
    Z ∈ poolCarrierFamily pl j ↔ PoolCarrier pl j Z := by
  simp only [poolCarrierFamily, Finset.mem_biUnion, mem_pieceCarrierFamily, PoolCarrier]
theorem poolCarrierFamily_pure (P : Finset (Pt d)) (pl : Finset (Piece d))
    (θ ξ K : ℝ) (hpl : ∀ X ∈ pl, PieceGood P θ ξ K X) (j : ℕ) (hj : j ≤ d) :
    AffineFamily.IsPure (poolCarrierFamily pl j) (d - j) := by
  intro Z hZ
  obtain ⟨X, hX, hZ, x, hx, hxZ⟩ := (mem_poolCarrierFamily pl j Z).mp hZ
  exact prof_partition_pure X x hx ((hpl X hX).vanish x hx) ((hpl X hX).proper x hx)
    j hj Z ⟨hZ, hxZ⟩
theorem poolCarrierFamily_from_lists (pl : Finset (Piece d)) (j : ℕ)
    (L : Piece d → ℕ) (hL : ∀ X ∈ pl, 1 ≤ L X)
    (hdegree : ∀ X ∈ pl, ∀ i : Fin d, i.val < j → (X.path.cut i).totalDegree ≤ L X) :
    TrackA.FromAffineLists (poolCarrierFamily pl j) (∑ X ∈ pl, L X) := by
  let e : pl ≃ Fin pl.card := Fintype.equivFinOfCardEq (by simp)
  refine ⟨pl.card, (fun i => pieceCarrierFamily (e.symm i).val j),
    (fun i => L (e.symm i).val), ?_, ?_, ?_⟩
  · intro i
    refine ⟨hL (e.symm i).val (e.symm i).property, ?_⟩
    refine ⟨{f | ∃ k : Fin d, k.val < j ∧ (e.symm i).val.path.cut k = f}, ?_, ?_⟩
    · rintro f ⟨k, hk, rfl⟩
      exact hdegree (e.symm i).val (e.symm i).property k hk
    · intro Z hZ
      exact ((mem_pieceCarrierFamily (e.symm i).val j Z).mp hZ).1
  · intro Z
    constructor
    · intro hZ
      obtain ⟨X, hX, hZX⟩ := Finset.mem_biUnion.mp hZ
      refine ⟨e ⟨X, hX⟩, ?_⟩
      simpa using hZX
    · rintro ⟨i, hZi⟩
      exact Finset.mem_biUnion.mpr ⟨(e.symm i).val, (e.symm i).property, hZi⟩
  · symm
    calc
      (∑ i : Fin pl.card, L (e.symm i).val) = ∑ X : pl, L X.val :=
        Equiv.sum_comp e.symm (fun X : pl => L X.val)
      _ = ∑ X ∈ pl, L X := by simpa only [Finset.sum_coe_sort] using Finset.sum_attach pl L
theorem pool_family_equations (pl : Finset (Piece d)) (j : ℕ)
    (E : List (Poly d))
    (hE : ∀ f ∈ E, f ∈ (AffineFamily.locus (poolCarrierFamily pl j)).ideal) :
    ∀ Z, PoolCarrier pl j Z → ∀ f ∈ E, f ∈ Z.ideal := by
  intro Z hZ f hf
  apply (mem_ideal_iff_eval_zero Z f).mpr
  intro x hx
  have hxF : x ∈ (AffineFamily.locus (poolCarrierFamily pl j)).points := by
    rw [AffineFamily.points_locus]
    exact Set.mem_iUnion₂.mpr ⟨Z, (mem_poolCarrierFamily pl j Z).mpr hZ, hx⟩
  exact (mem_ideal_iff_eval_zero (AffineFamily.locus (poolCarrierFamily pl j)) f).mp (hE f hf) x hxF
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.Regularity
noncomputable section
namespace DistinctDistances
namespace TrackD
open scoped BigOperators
open scoped Classical
noncomputable section
variable {d : ℕ}
def JacRegularAt (pl : Finset (Piece d)) (j : ℕ) (F : Finset (Poly d)) (gph : Poly d)
    (y : Point d) : Prop :=
  MvPolynomial.eval y gph ≠ 0 ∧
    ∃ Z : AffineVariety d, (PoolCarrier pl j Z ∧ y ∈ Z) ∧
      (∀ Z' : AffineVariety d, PoolCarrier pl j Z' ∧ y ∈ Z' → Z' = Z) ∧
      Z.IsSmoothAt y ∧ Z.tangentSpace y = jacKer F y
theorem familyJacRegularAt_iff (pl : Finset (Piece d)) (j : ℕ)
    (E : List (Poly d)) (g : Poly d) (y : Point d) :
    FamilyJacRegularAt (poolCarrierFamily pl j) E g y ↔
      JacRegularAt pl j E.toFinset g y := by
  simp only [FamilyJacRegularAt, JacRegularAt, mem_poolCarrierFamily]
theorem jacobian_pool_certificate (P : Finset (Pt d)) (pl : Finset (Piece d))
    (θ ξ K : ℝ) (hpl : ∀ X ∈ pl, PieceGood P θ ξ K X)
    (j : ℕ) (hj : j ≤ d) (T : ℝ) (E : List (Poly d)) (g : Poly d)
    (bad : AffineFamily.Family d)
    (hE : ∀ f ∈ E, f ∈ (AffineFamily.locus (poolCarrierFamily pl j)).ideal ∧
      (f.totalDegree : ℝ) ≤ T)
    (hgdeg : (g.totalDegree : ℝ) ≤ T)
    (hg : g ∈ Submodule.span ℂ (TrackA.jacobianMinors E j))
    (hproper : ∀ Z ∈ poolCarrierFamily pl j, Z ∉ bad → g ∉ Z.ideal)
    (hunique : ∀ y : Point d, MvPolynomial.eval y g ≠ 0 →
      ∀ Z ∈ poolCarrierFamily pl j, ∀ Z' ∈ poolCarrierFamily pl j,
        y ∈ Z → y ∈ Z' → Z = Z')
    (δ ε : ℝ)
    (hbad : ∀ X ∈ pl, ((X.pts.filter (fun x =>
      ∃ Z ∈ X.path.localCarriers j (toC x), Z ∈ bad)).card : ℝ) ≤ δ * X.pts.card)
    (hcuts : ∀ X ∈ pl, ((X.pts.filter (fun x =>
      ∃ Z ∈ X.path.localCarriers j (toC x),
        g ∉ Z.ideal ∧ MvPolynomial.eval (toC x) g = 0)).card : ℝ) ≤ ε * X.pts.card) :
    (∀ f ∈ E.toFinset, (f.totalDegree : ℝ) ≤ T) ∧
      (g.totalDegree : ℝ) ≤ T ∧
      (∀ Z, PoolCarrier pl j Z → ∀ f ∈ E.toFinset, f ∈ Z.ideal) ∧
      (∀ y : Point d, MvPolynomial.eval y g ≠ 0 →
        Module.finrank ℂ (jacKer E.toFinset y) + j ≤ d) ∧
      ∀ X ∈ pl, ((X.pts.filter (fun x =>
        ¬ JacRegularAt pl j E.toFinset g (toC x))).card : ℝ) ≤ (δ + ε) * X.pts.card := by
  have hmem := pool_family_equations pl j E (fun f hf => (hE f hf).1)
  refine ⟨(fun f hf => (hE f (List.mem_toFinset.mp hf)).2), hgdeg,
    (fun Z hZ f hf => hmem Z hZ f (List.mem_toFinset.mp hf)),
    (fun y hy => minor_certificate_finrank E j g hg y hy), ?_⟩
  intro X hX
  have hcount := jacobian_bad_points_accounting X j hj ((hpl X hX).vanish)
    (poolCarrierFamily pl j) bad E g (by
      intro x hx Z hZ
      exact (mem_poolCarrierFamily pl j Z).mpr ⟨X, hX, hZ.1, x, hx, hZ.2⟩)
    (poolCarrierFamily_pure P pl θ ξ K hpl j hj)
    (fun Z hZ => hmem Z ((mem_poolCarrierFamily pl j Z).mp hZ))
    hg hproper hunique δ ε (hbad X hX) (hcuts X hX)
  simpa only [familyJacRegularAt_iff] using hcount
private theorem dnonreal_vanishing_on_affineSpan (G : AffineSubspace ℝ (Pt d))
    (x₀ : Pt d) (hx₀ : x₀ ∈ G) (f : Poly d)
    (hvan : ∀ x ∈ G, MvPolynomial.eval (toC x) f = 0)
    (z : Point d) (hz : z ∈ affineSpan ℂ (toC '' (G : Set (Pt d)))) :
    MvPolynomial.eval z f = 0 := by
  classical
  let T : Set (Point d) := toC '' (G : Set (Pt d))
  let S : Set (Point d) := (fun y : Point d => y -ᵥ toC x₀) '' T
  let r : ℕ := Module.finrank ℂ (Submodule.span ℂ S)
  obtain ⟨v, hvS, hvspan, _⟩ :
      ∃ v : Fin r → Point d, (∀ i, v i ∈ S) ∧
        Submodule.span ℂ (Set.range v) = Submodule.span ℂ S ∧ LinearIndependent ℂ v := by
    simpa [r] using Submodule.exists_fun_fin_finrank_span_eq ℂ S
  have hx₀T : toC x₀ ∈ T := Set.mem_image_of_mem toC hx₀
  have hdir : (affineSpan ℂ T).direction = Submodule.span ℂ (Set.range v) := by
    rw [direction_affineSpan,
      vectorSpan_eq_span_vsub_set_right ℂ hx₀T]
    exact hvspan.symm
  have hvWitness : ∀ i, ∃ x : Pt d, x ∈ G ∧ toC x -ᵥ toC x₀ = v i := by
    intro i
    rcases hvS i with ⟨y, hy, hyv⟩
    rcases hy with ⟨x, hx, hxy⟩
    refine ⟨x, hx, ?_⟩
    simpa [hxy] using hyv
  choose x hxG hvx using hvWitness
  have hvxC (i : Fin r) : v i = toC (x i -ᵥ x₀) := by
    rw [← hvx i]
    ext j
    simp [toC]
  let param : Fin d → MvPolynomial (Fin r) ℂ := fun j =>
    MvPolynomial.C (toC x₀ j) +
      ∑ i, MvPolynomial.C (v i j) * MvPolynomial.X i
  let q : MvPolynomial (Fin r) ℂ := MvPolynomial.aeval param f
  have hEval (u : Fin r → ℂ) :
      MvPolynomial.eval u q =
        MvPolynomial.eval (fun j => toC x₀ j + ∑ i, u i * v i j) f := by
    have hcomp : (MvPolynomial.aeval u).comp (MvPolynomial.aeval param) =
        MvPolynomial.aeval (fun j => toC x₀ j + ∑ i, u i * v i j) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp [param, mul_comm]
    simpa [q] using congrArg (fun φ : Poly d →ₐ[ℂ] ℂ => φ f) hcomp
  have hrealPoint (u : Fin r → ℝ) :
      (fun j => toC x₀ j + ∑ i, (u i : ℂ) * v i j) =
        toC ((∑ i, u i • (x i -ᵥ x₀)) +ᵥ x₀) := by
    funext j
    simp [toC, hvxC, Finset.sum_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    <;> ring
  have hpointG (u : Fin r → ℝ) :
      (∑ i, u i • (x i -ᵥ x₀)) +ᵥ x₀ ∈ G := by
    apply AffineSubspace.vadd_mem_of_mem_direction
    · exact Submodule.sum_mem _ fun i hi =>
        G.direction.smul_mem _ (AffineSubspace.vsub_mem_direction (hxG i) hx₀)
    · exact hx₀
  have hqzero : q = 0 := by
    apply MvPolynomial.funext_set
      (s := fun _ : Fin r => Set.range (fun t : ℝ => (t : ℂ)))
      (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
    intro u hu
    have hucoord : ∀ i, u i ∈ Set.range (fun t : ℝ => (t : ℂ)) := by
      intro i
      exact (Set.mem_pi.mp hu) i (Set.mem_univ i)
    choose t ht using hucoord
    have huEq : u = fun i => (t i : ℂ) := by
      funext i
      exact (ht i).symm
    rw [huEq, hEval, hrealPoint]
    exact hvan _ (hpointG t)
  have hzdir : z -ᵥ toC x₀ ∈ Submodule.span ℂ (Set.range v) := by
    rw [← hdir]
    exact AffineSubspace.vsub_mem_direction hz (subset_affineSpan ℂ T hx₀T)
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hzdir
  have hqu : MvPolynomial.eval u q = 0 := by rw [hqzero]; simp
  rw [hEval] at hqu
  have hzEq : z = fun j => toC x₀ j + ∑ i, u i * v i j := by
    calc
      z = (z -ᵥ toC x₀) +ᵥ toC x₀ := by simp
      _ = (∑ i, u i • v i) +ᵥ toC x₀ := by rw [hu]
      _ = _ := by
        ext j
        simp [Finset.sum_apply, smul_eq_mul]
        ring
  rw [hzEq]
  exact hqu
private def dnonrealAffineLinearPoly (L : Point d →ₗ[ℂ] ℂ) (a : Point d) : Poly d :=
  (∑ i : Fin d, MvPolynomial.C (L (Pi.single i 1)) * MvPolynomial.X i) -
    MvPolynomial.C (L a)
private theorem dnonrealAffineLinearPoly_degree (L : Point d →ₗ[ℂ] ℂ) (a : Point d) :
    (dnonrealAffineLinearPoly L a).totalDegree ≤ 1 := by
  classical
  have hsum :
      (∑ i : Fin d, MvPolynomial.C (L (Pi.single i 1)) * MvPolynomial.X i).totalDegree ≤ 1 := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro i hi
    calc
      _ ≤ (MvPolynomial.C (L (Pi.single i 1))).totalDegree +
          (MvPolynomial.X i : Poly d).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ = 1 := by simp
  unfold dnonrealAffineLinearPoly
  rw [sub_eq_add_neg]
  calc
    _ ≤ max _ _ := MvPolynomial.totalDegree_add _ _
    _ ≤ 1 := max_le hsum (by simp)
private theorem dnonrealAffineLinearPoly_eval (L : Point d →ₗ[ℂ] ℂ) (a y : Point d) :
    MvPolynomial.eval y (dnonrealAffineLinearPoly L a) = L (y -ᵥ a) := by
  classical
  have hy : y = ∑ i : Fin d, y i • (Pi.single i (1 : ℂ) : Point d) := by
    ext j
    simp [Pi.single_apply]
  unfold dnonrealAffineLinearPoly
  rw [MvPolynomial.eval_sub]
  simp only [MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  have hlin :
      (∑ i : Fin d, L (Pi.single i (1 : ℂ)) * y i) = L y := by
    calc
      _ = ∑ i : Fin d, L (y i • (Pi.single i (1 : ℂ) : Point d)) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [map_smul, mul_comm]
      _ = L (∑ i : Fin d, y i • (Pi.single i (1 : ℂ) : Point d)) := by rw [map_sum]
      _ = L y := congrArg L hy.symm
  rw [vsub_eq_sub, map_sub, hlin]
private theorem dnonreal_affine_separator (Z : AffineVariety d) (hflat : IsFlat Z)
    (hnonreal : ¬ IsRealFlat Z) (hne : ∃ x : Pt d, toC x ∈ Z) :
    ∃ f : Poly d, f.totalDegree ≤ 1 ∧
      (∀ x : Pt d, toC x ∈ Z → MvPolynomial.eval (toC x) f = 0) ∧
      ∃ z ∈ Z, MvPolynomial.eval z f ≠ 0 := by
  classical
  obtain ⟨F, hF⟩ := hflat
  rcases hne with ⟨x₀, hx₀Z⟩
  have hx₀F : toC x₀ ∈ F := by
    change toC x₀ ∈ Z.points at hx₀Z
    rw [hF] at hx₀Z
    exact hx₀Z
  let G : AffineSubspace ℝ (Pt d) :=
    { carrier := {x | toC x ∈ F}
      smul_vsub_vadd_mem' := by
        rintro t p₁ p₂ p₃ hp₁ hp₂ hp₃
        change toC p₁ ∈ F at hp₁
        change toC p₂ ∈ F at hp₂
        change toC p₃ ∈ F at hp₃
        have ht := F.smul_vsub_vadd_mem' (t : ℂ) hp₁ hp₂ hp₃
        change toC (t • (p₁ -ᵥ p₂) +ᵥ p₃) ∈ F
        have hmap : toC (t • (p₁ -ᵥ p₂) +ᵥ p₃) =
            (t : ℂ) • (toC p₁ -ᵥ toC p₂) +ᵥ toC p₃ := by
          ext i
          simp [toC, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub]
        rw [hmap]
        exact ht }
  have hGmem (x : Pt d) : x ∈ G ↔ toC x ∈ F := Iff.rfl
  have hx₀G : x₀ ∈ G := hGmem x₀ |>.2 hx₀F
  let T : Set (Point d) := toC '' (G : Set (Pt d))
  let H : AffineSubspace ℂ (Point d) := affineSpan ℂ T
  have hTsub : T ⊆ Z.points := by
    rintro y ⟨x, hxG, rfl⟩
    rw [hF]
    exact (hGmem x).mp hxG
  have hTsubF : T ⊆ (F : Set (Point d)) := by
    rintro y ⟨x, hxG, rfl⟩
    exact (hGmem x).mp hxG
  have hHle : H ≤ F := affineSpan_le_of_subset_coe hTsubF
  have hHne : H ≠ F := by
    intro hHF
    have hclosure : AffineVariety.closure T = Z := by
      apply AffineVariety.ext
      apply le_antisymm
      · intro f hf
        change f ∈ MvPolynomial.vanishingIdeal ℂ T at hf
        change f ∈ Z.ideal
        rw [← AffineVariety.vanishingIdeal_points Z]
        rw [MvPolynomial.mem_vanishingIdeal_iff] at hf ⊢
        intro z hz
        have hfvan : ∀ x ∈ G, MvPolynomial.eval (toC x) f = 0 := by
          intro x hx
          exact hf (toC x) (Set.mem_image_of_mem toC hx)
        have hzF : z ∈ F := by
          change z ∈ Z.points at hz
          rw [hF] at hz
          exact hz
        have hzH : z ∈ H := by rw [hHF]; exact hzF
        exact dnonreal_vanishing_on_affineSpan G x₀ hx₀G f hfvan z hzH
      · intro f hf
        change f ∈ Z.ideal at hf
        rw [← AffineVariety.vanishingIdeal_points Z] at hf
        change f ∈ MvPolynomial.vanishingIdeal ℂ T
        rw [MvPolynomial.mem_vanishingIdeal_iff] at hf ⊢
        intro z hz
        rcases hz with ⟨x, hxG, rfl⟩
        exact hf (toC x) (hTsub (Set.mem_image_of_mem toC hxG))
    have hreal : IsRealFlat Z := by
      refine ⟨G, ⟨x₀, hx₀G⟩, ?_⟩
      change Z.points = (AffineVariety.closure T).points
      rw [hclosure]
    exact hnonreal hreal
  have hHlt : H < F := lt_of_le_of_ne hHle hHne
  obtain ⟨z, hzF, hznotH⟩ := AffineSubspace.exists_of_lt hHlt
  have hx₀H : toC x₀ ∈ H := subset_affineSpan ℂ T
    (Set.mem_image_of_mem toC hx₀G)
  have hvnot : z -ᵥ toC x₀ ∉ H.direction := by
    intro hv
    have hzH : (z -ᵥ toC x₀) +ᵥ toC x₀ ∈ H :=
      AffineSubspace.vadd_mem_of_mem_direction hv hx₀H
    exact hznotH (by simpa using hzH)
  obtain ⟨L, hLv, hker⟩ := Submodule.exists_le_ker_of_notMem hvnot
  let f : Poly d := dnonrealAffineLinearPoly L (toC x₀)
  refine ⟨f, ?_, ?_, ?_⟩
  · exact dnonrealAffineLinearPoly_degree L (toC x₀)
  · intro x hxZ
    have hxF : toC x ∈ F := by
      change toC x ∈ Z.points at hxZ
      rw [hF] at hxZ
      exact hxZ
    have hxG : x ∈ G := (hGmem x).2 hxF
    have hxH : toC x ∈ H := subset_affineSpan ℂ T
      (Set.mem_image_of_mem toC hxG)
    rw [dnonrealAffineLinearPoly_eval]
    apply hker
    exact AffineSubspace.vsub_mem_direction hxH hx₀H
  · refine ⟨z, ?_, ?_⟩
    · change z ∈ Z.points
      rw [hF]
      exact hzF
    · rw [dnonrealAffineLinearPoly_eval]
      exact hLv
def CarrierAssignment (pl : Finset (Piece d)) (j : ℕ) (α : Pt d → AffineVariety d) : Prop :=
  ∀ X ∈ pl, ∀ p ∈ X.pts, X.path.IsCarrier j (α p) ∧ toC p ∈ α p
private def dprofiles2PairSourceSlice (F : PairPoly d) (x : Point d) : Poly d :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i : Fin d ⊕ Fin d => match i with
      | Sum.inl k => MvPolynomial.C (x k)
      | Sum.inr k => MvPolynomial.X k) F
private def dprofiles2PairTargetSlice (F : PairPoly d) (y : Point d) : Poly d :=
  dprofiles2PairSourceSlice (MvPolynomial.rename Sum.swap F) y
private theorem dprofiles2PairSourceSlice_degree (F : PairPoly d) (x : Point d) :
    (dprofiles2PairSourceSlice F x).totalDegree ≤ F.totalDegree := by
  classical
  change (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : Fin d ⊕ Fin d => match i with
        | Sum.inl k => MvPolynomial.C (x k)
        | Sum.inr k => MvPolynomial.X k) F).totalDegree ≤ F.totalDegree
  conv_lhs => rw [MvPolynomial.as_sum F]
  simp only [map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m hm
  rw [MvPolynomial.eval₂Hom_monomial]
  have hfactor (i : Fin d ⊕ Fin d) (e : ℕ) :
      ((match i with
        | Sum.inl k => MvPolynomial.C (x k)
        | Sum.inr k => MvPolynomial.X k) ^ e).totalDegree ≤
        (match i with | Sum.inl _ => 0 | Sum.inr _ => e) := by
    cases i with
    | inl k =>
      calc
        _ ≤ e * (MvPolynomial.C (x k) : Poly d).totalDegree :=
          MvPolynomial.totalDegree_pow _ _
        _ = 0 := by simp
    | inr k => simpa using (MvPolynomial.totalDegree_pow (MvPolynomial.X k) e)
  have hprod :
      (m.prod fun i e => (match i with
        | Sum.inl k => MvPolynomial.C (x k)
        | Sum.inr k => MvPolynomial.X k) ^ e).totalDegree ≤
      m.sum fun i e => (match i with | Sum.inl _ => 0 | Sum.inr _ => e) := by
    have hprodDegree :
        (m.support.prod fun i => (match i with
          | Sum.inl k => MvPolynomial.C (x k)
          | Sum.inr k => MvPolynomial.X k) ^ m i).totalDegree ≤
          ∑ i ∈ m.support, ((match i with
            | Sum.inl k => MvPolynomial.C (x k)
            | Sum.inr k => MvPolynomial.X k) ^ m i).totalDegree :=
      MvPolynomial.totalDegree_finsetProd _ _
    have hterms :
        (∑ i ∈ m.support, ((match i with
            | Sum.inl k => MvPolynomial.C (x k)
            | Sum.inr k => MvPolynomial.X k) ^ m i).totalDegree) ≤
          ∑ i ∈ m.support, (match i with | Sum.inl _ => 0 | Sum.inr _ => m i) :=
      Finset.sum_le_sum (fun i hi => hfactor i (m i))
    rw [Finsupp.prod, Finsupp.sum]
    exact hprodDegree.trans hterms
  have hle :
      (m.sum fun i e => (match i with | Sum.inl _ => 0 | Sum.inr _ => e)) ≤
        m.sum fun _ e => e := by
    apply Finsupp.sum_le_sum
    intro i e
    cases i <;> simp
  calc
    _ ≤ (MvPolynomial.C (F.coeff m)).totalDegree +
        (m.prod fun i e => (match i with
          | Sum.inl k => MvPolynomial.C (x k)
          | Sum.inr k => MvPolynomial.X k) ^ e).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
    _ ≤ m.sum fun _ e => e := by
      simp only [MvPolynomial.totalDegree_C, zero_add]
      exact hprod.trans hle
    _ ≤ F.totalDegree := MvPolynomial.le_totalDegree hm
private theorem dprofiles2PairTargetSlice_degree (F : PairPoly d) (y : Point d) :
    (dprofiles2PairTargetSlice F y).totalDegree ≤ F.totalDegree := by
  classical
  have h := dprofiles2PairSourceSlice_degree (d := d) (MvPolynomial.rename Sum.swap F) y
  have h1 := MvPolynomial.totalDegree_rename_le Sum.swap F
  simpa [dprofiles2PairTargetSlice] using h.trans h1
private theorem dprofiles2PairSourceSlice_eval (F : PairPoly d) (x y : Point d) :
    MvPolynomial.eval y (dprofiles2PairSourceSlice F x) =
      MvPolynomial.eval (pairPt x y) F := by
  classical
  change MvPolynomial.eval y (MvPolynomial.eval₂ MvPolynomial.C
      (fun i : Fin d ⊕ Fin d => match i with
        | Sum.inl k => MvPolynomial.C (x k)
        | Sum.inr k => MvPolynomial.X k) F) = _
  rw [MvPolynomial.eval_eval₂]
  have hcoeff : (MvPolynomial.eval y).comp MvPolynomial.C = RingHom.id ℂ := by
    ext z
    simp
  rw [hcoeff, MvPolynomial.eval₂_id]
  have hvars : (fun i : Fin d ⊕ Fin d => MvPolynomial.eval y
      (match i with
        | Sum.inl k => MvPolynomial.C (x k)
        | Sum.inr k => MvPolynomial.X k)) = pairPt x y := by
    funext i
    cases i <;> simp [pairPt]
  simp [hvars]
private theorem dprofiles2PairTargetSlice_eval (F : PairPoly d) (x y : Point d) :
    MvPolynomial.eval x (dprofiles2PairTargetSlice F y) =
      MvPolynomial.eval (pairPt x y) F := by
  classical
  change MvPolynomial.eval x (dprofiles2PairSourceSlice (MvPolynomial.rename Sum.swap F) y) = _
  rw [dprofiles2PairSourceSlice_eval]
  rw [MvPolynomial.eval_rename]
  have hp : pairPt y x ∘ Sum.swap = pairPt x y := by
    funext i
    cases i <;> rfl
  rw [hp]
private theorem dprofiles2_close_plateau {d : ℕ} (t u : Fin d → ℝ) (j : ℕ)
    (η b ρ : ℝ) (hclose : ∀ i, |u i - t i| ≤ ρ) (hρ : ρ ≤ η / 2)
    (hplateau : OnPlateau t j (2 * η) b) : OnPlateau u j η b := by
  intro i
  have hdiff := abs_le.mp (hclose i)
  constructor
  · intro hi
    have ht := (hplateau i).1 hi
    nlinarith
  · intro hi
    have ht := (hplateau i).2 hi
    nlinarith
private theorem dprofiles2_cardPairsBoundFst {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β) (B : Finset (α × β))
    (hB : B ⊆ S ×ˢ T) (u : ℝ)
    (hfiber : ∀ x ∈ S, ((T.filter (fun y => (x, y) ∈ B)).card : ℝ) ≤
      u * (T.card : ℝ)) :
    (B.card : ℝ) ≤ u * (S.card : ℝ) * (T.card : ℝ) := by
  classical
  have hmaps : (B : Set (α × β)).MapsTo Prod.fst S := by
    intro z hz
    exact (Finset.mem_product.mp (hB hz)).1
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hfiberCard (x : α) :
      (B.filter (fun z => z.1 = x)).card = (T.filter (fun y => (x, y) ∈ B)).card := by
    apply Finset.card_bij (fun z hz => z.2)
    · intro z hz
      have hzB := (Finset.mem_filter.mp hz).1
      have hzx := (Finset.mem_filter.mp hz).2
      have hzT := (Finset.mem_product.mp (hB hzB)).2
      have hzEq : z = (x, z.2) := Prod.ext hzx rfl
      have hzB' : (x, z.2) ∈ B := hzEq ▸ hzB
      exact Finset.mem_filter.mpr ⟨hzT, hzB'⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      apply Prod.ext
      · exact (Finset.mem_filter.mp hz₁).2.trans (Finset.mem_filter.mp hz₂).2.symm
      · exact heq
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyT, hyB⟩
      exact ⟨(x, y), Finset.mem_filter.mpr ⟨hyB, rfl⟩, rfl⟩
  have hsumReal : (B.card : ℝ) =
      ∑ x ∈ S, ((T.filter (fun y => (x, y) ∈ B)).card : ℝ) := by
    calc
      (B.card : ℝ) = ((∑ x ∈ S, (B.filter (fun z => z.1 = x)).card : ℕ) : ℝ) := by
        rw [hsum]
      _ = ∑ x ∈ S, ((B.filter (fun z => z.1 = x)).card : ℝ) := by norm_cast
      _ = ∑ x ∈ S, ((T.filter (fun y => (x, y) ∈ B)).card : ℝ) := by
        apply Finset.sum_congr rfl
        intro x hx
        exact_mod_cast hfiberCard x
  calc
    (B.card : ℝ) = ∑ x ∈ S, ((T.filter (fun y => (x, y) ∈ B)).card : ℝ) := hsumReal
    _ ≤ ∑ x ∈ S, u * (T.card : ℝ) := Finset.sum_le_sum (by
      intro x hx
      exact hfiber x hx)
    _ = u * (S.card : ℝ) * (T.card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      norm_cast
      ring
private theorem dprofiles2_cardPairsBoundSnd {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β) (B : Finset (α × β))
    (hB : B ⊆ S ×ˢ T) (u : ℝ)
    (hfiber : ∀ y ∈ T, ((S.filter (fun x => (x, y) ∈ B)).card : ℝ) ≤
      u * (S.card : ℝ)) :
    (B.card : ℝ) ≤ u * (T.card : ℝ) * (S.card : ℝ) := by
  classical
  have hmaps : (B : Set (α × β)).MapsTo Prod.snd T := by
    intro z hz
    exact (Finset.mem_product.mp (hB hz)).2
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hfiberCard (y : β) :
      (B.filter (fun z => z.2 = y)).card = (S.filter (fun x => (x, y) ∈ B)).card := by
    apply Finset.card_bij (fun z hz => z.1)
    · intro z hz
      have hzB := (Finset.mem_filter.mp hz).1
      have hzy := (Finset.mem_filter.mp hz).2
      have hzS := (Finset.mem_product.mp (hB hzB)).1
      have hzEq : z = (z.1, y) := Prod.ext rfl hzy
      have hzB' : (z.1, y) ∈ B := hzEq ▸ hzB
      exact Finset.mem_filter.mpr ⟨hzS, hzB'⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      apply Prod.ext
      · exact heq
      · exact (Finset.mem_filter.mp hz₁).2.trans (Finset.mem_filter.mp hz₂).2.symm
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxS, hxB⟩
      exact ⟨(x, y), Finset.mem_filter.mpr ⟨hxB, rfl⟩, rfl⟩
  have hsumReal : (B.card : ℝ) =
      ∑ y ∈ T, ((S.filter (fun x => (x, y) ∈ B)).card : ℝ) := by
    calc
      (B.card : ℝ) = ((∑ y ∈ T, (B.filter (fun z => z.2 = y)).card : ℕ) : ℝ) := by
        rw [hsum]
      _ = ∑ y ∈ T, ((B.filter (fun z => z.2 = y)).card : ℝ) := by norm_cast
      _ = ∑ y ∈ T, ((S.filter (fun x => (x, y) ∈ B)).card : ℝ) := by
        apply Finset.sum_congr rfl
        intro y hy
        exact_mod_cast hfiberCard y
  calc
    (B.card : ℝ) = ∑ y ∈ T, ((S.filter (fun x => (x, y) ∈ B)).card : ℝ) := hsumReal
    _ ≤ ∑ y ∈ T, u * (S.card : ℝ) := Finset.sum_le_sum (by
      intro y hy
      exact hfiber y hy)
    _ = u * (T.card : ℝ) * (S.card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      norm_cast
      ring
def labelPt (i₀ : Fin d) (x y : Point d) : Fin d ⊕ Fin d → ℂ :=
  pairPt x (((y - x) i₀)⁻¹ • (y - x))
private def dprofiles2LabelClearTerm (i₀ : Fin d) (N : ℕ)
    (m : (Fin d ⊕ Fin d) →₀ ℕ) (c : ℂ) : PairPoly d :=
  MvPolynomial.C c *
    (m.prod fun i e => match i with
      | Sum.inl k => MvPolynomial.X (Sum.inl k) ^ e
      | Sum.inr k =>
          (MvPolynomial.X (Sum.inr k) - MvPolynomial.X (Sum.inl k)) ^ e) *
    (MvPolynomial.X (Sum.inr i₀) - MvPolynomial.X (Sum.inl i₀)) ^
      (N - m.sum fun i e => match i with
        | Sum.inl _ => 0
        | Sum.inr _ => e)
private def dprofiles2LabelClear (i₀ : Fin d) (N : ℕ) (G : PairPoly d) : PairPoly d :=
  ∑ m ∈ G.support, dprofiles2LabelClearTerm i₀ N m (G.coeff m)
private theorem dprofiles2LabelClearTerm_degree (i₀ : Fin d) (N : ℕ)
    (m : (Fin d ⊕ Fin d) →₀ ℕ) (c : ℂ)
    (htotal : m.sum (fun _ e => e) ≤ N) :
    (dprofiles2LabelClearTerm i₀ N m c).totalDegree ≤ 2 * N := by
  classical
  let δ : PairPoly d := MvPolynomial.X (Sum.inr i₀) - MvPolynomial.X (Sum.inl i₀)
  let base : PairPoly d := m.prod fun i e => match i with
    | Sum.inl k => MvPolynomial.X (Sum.inl k) ^ e
    | Sum.inr k => (MvPolynomial.X (Sum.inr k) - MvPolynomial.X (Sum.inl k)) ^ e
  have hfactorL (k : Fin d) (e : ℕ) :
      ((MvPolynomial.X (Sum.inl k) : PairPoly d) ^ e).totalDegree ≤ e := by simp
  have hfactorR (k : Fin d) (e : ℕ) :
      (((MvPolynomial.X (Sum.inr k) : PairPoly d) - MvPolynomial.X (Sum.inl k)) ^ e).totalDegree ≤ e := by
    have hbase :
        ((MvPolynomial.X (Sum.inr k) : PairPoly d) - MvPolynomial.X (Sum.inl k)).totalDegree ≤ 1 := by
      calc
        _ ≤ max (MvPolynomial.totalDegree (MvPolynomial.X (Sum.inr k) : PairPoly d))
            (MvPolynomial.totalDegree (MvPolynomial.X (Sum.inl k) : PairPoly d)) :=
          MvPolynomial.totalDegree_sub _ _
        _ ≤ 1 := by simp
    calc
      _ ≤ e * ((MvPolynomial.X (Sum.inr k) : PairPoly d) -
          MvPolynomial.X (Sum.inl k)).totalDegree := MvPolynomial.totalDegree_pow _ _
      _ ≤ e * 1 := Nat.mul_le_mul_left _ hbase
      _ = e := Nat.mul_one _
  have hbase : base.totalDegree ≤ m.sum (fun _ e => e) := by
    change ((∏ i ∈ m.support, (match i with
      | Sum.inl k => (MvPolynomial.X (Sum.inl k) : PairPoly d) ^ m i
      | Sum.inr k => ((MvPolynomial.X (Sum.inr k) : PairPoly d) -
          MvPolynomial.X (Sum.inl k)) ^ m i)).totalDegree) ≤ _
    calc
      _ ≤ ∑ i ∈ m.support,
          ((match i with
            | Sum.inl k => (MvPolynomial.X (Sum.inl k) : PairPoly d) ^ m i
            | Sum.inr k =>
                ((MvPolynomial.X (Sum.inr k) : PairPoly d) -
                  MvPolynomial.X (Sum.inl k)) ^ m i) : PairPoly d).totalDegree :=
        MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum (by
        intro i hi
        cases i with
        | inl k => simpa using hfactorL k (m (Sum.inl k))
        | inr k => simpa using hfactorR k (m (Sum.inr k)))
      _ = m.sum (fun _ e => e) := by rw [Finsupp.sum]
  have hδ : δ.totalDegree ≤ 1 := by
    dsimp [δ]
    calc
      _ ≤ max (MvPolynomial.totalDegree (MvPolynomial.X (Sum.inr i₀) : PairPoly d))
          (MvPolynomial.totalDegree (MvPolynomial.X (Sum.inl i₀) : PairPoly d)) :=
        MvPolynomial.totalDegree_sub _ _
      _ ≤ 1 := by simp
  have hδpow (q : ℕ) : (δ ^ q).totalDegree ≤ q := by
    calc
      _ ≤ q * δ.totalDegree := MvPolynomial.totalDegree_pow _ _
      _ ≤ q * 1 := Nat.mul_le_mul_left _ hδ
      _ = q := Nat.mul_one _
  have hq : N - m.sum (fun i e => match i with
      | Sum.inl _ => 0
      | Sum.inr _ => e) ≤ N := Nat.sub_le _ _
  change (MvPolynomial.C c * base * δ ^ (N - m.sum (fun i e => match i with
      | Sum.inl _ => 0
      | Sum.inr _ => e))).totalDegree ≤ 2 * N
  calc
    _ ≤ (MvPolynomial.C c).totalDegree + base.totalDegree +
        (δ ^ (N - m.sum (fun i e => match i with
          | Sum.inl _ => 0
          | Sum.inr _ => e))).totalDegree := by
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _)
    _ ≤ 0 + N + (N - m.sum (fun i e => match i with
          | Sum.inl _ => 0
          | Sum.inr _ => e)) := by
      exact Nat.add_le_add (Nat.add_le_add (by simp) (hbase.trans htotal))
        (hδpow _)
    _ ≤ 2 * N := by omega
private theorem dprofiles2LabelClear_degree (i₀ : Fin d) (N : ℕ) (G : PairPoly d)
    (hG : G.totalDegree ≤ N) : (dprofiles2LabelClear i₀ N G).totalDegree ≤ 2 * N := by
  classical
  unfold dprofiles2LabelClear
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m hm
  apply dprofiles2LabelClearTerm_degree
  exact (MvPolynomial.le_totalDegree hm).trans hG
set_option maxHeartbeats 700000 in
private theorem dprofiles2LabelClearTerm_eval (i₀ : Fin d) (N : ℕ)
    (m : (Fin d ⊕ Fin d) →₀ ℕ) (c : ℂ) (x y : Point d)
    (htotal : m.sum (fun _ e => e) ≤ N)
    (hδ : (y - x) i₀ ≠ 0) :
    MvPolynomial.eval (pairPt x y) (dprofiles2LabelClearTerm i₀ N m c) =
      ((y - x) i₀) ^ N *
        MvPolynomial.eval (labelPt i₀ x y) (MvPolynomial.monomial m c) := by
  classical
  let u : Point d := y - x
  let δ : ℂ := u i₀
  let base : PairPoly d := m.prod fun i e => match i with
    | Sum.inl k => MvPolynomial.X (Sum.inl k) ^ e
    | Sum.inr k => (MvPolynomial.X (Sum.inr k) - MvPolynomial.X (Sum.inl k)) ^ e
  have hδ' : δ ≠ 0 := by simpa [δ, u] using hδ
  have hsecond : m.sum (fun i e => match i with
      | Sum.inl _ => 0
      | Sum.inr _ => e) ≤ N := by
    calc
      _ ≤ m.sum (fun _ e => e) := by
        apply Finsupp.sum_le_sum
        intro i e
        cases i <;> simp
      _ ≤ N := htotal
  let labelCoord : Fin d ⊕ Fin d → ℂ := fun i => match i with
    | Sum.inl k => x k
    | Sum.inr k => δ⁻¹ * u k
  have hlabel (i : Fin d ⊕ Fin d) : labelPt i₀ x y i = labelCoord i := by
    cases i with
    | inl k => simp [labelPt, labelCoord, pairPt]
    | inr k => simp [labelPt, labelCoord, pairPt, u, δ, smul_eq_mul]
  have hfactor (i : Fin d ⊕ Fin d) (e : ℕ) :
      (match i with
        | Sum.inl k => x k ^ e
        | Sum.inr k => u k ^ e) =
      labelCoord i ^ e * δ ^ (match i with
        | Sum.inl _ => 0
        | Sum.inr _ => e) := by
    cases i with
    | inl k => change x k ^ e = x k ^ e * δ ^ 0; simp
    | inr k =>
      change u k ^ e = (δ⁻¹ * u k) ^ e * δ ^ e
      have hmul : (δ⁻¹ * u k) * δ = u k := by
        calc
          _ = δ⁻¹ * (u k * δ) := by ring
          _ = δ⁻¹ * (δ * u k) := by rw [mul_comm (u k) δ]
          _ = (δ⁻¹ * δ) * u k := by ring
          _ = u k := by simp [hδ']
      calc
        u k ^ e = ((δ⁻¹ * u k) * δ) ^ e := by rw [hmul]
        _ = (δ⁻¹ * u k) ^ e * δ ^ e := by rw [mul_pow]
  have hbaseEval : MvPolynomial.eval (pairPt x y) base =
      m.prod (fun i e => match i with
        | Sum.inl k => x k ^ e
        | Sum.inr k => u k ^ e) := by
    change MvPolynomial.eval (pairPt x y) (m.prod fun i e => match i with
      | Sum.inl k => MvPolynomial.X (Sum.inl k) ^ e
      | Sum.inr k => (MvPolynomial.X (Sum.inr k) - MvPolynomial.X (Sum.inl k)) ^ e) = _
    rw [Finsupp.prod, Finsupp.prod, MvPolynomial.eval_prod]
    apply Finset.prod_congr rfl
    intro i hi
    cases i <;> simp [pairPt, u]
  have hprod :
      m.prod (fun i e => match i with
        | Sum.inl k => x k ^ e
        | Sum.inr k => u k ^ e) =
      (m.prod fun i e => labelCoord i ^ e) *
        δ ^ m.sum (fun i e => match i with
          | Sum.inl _ => 0
          | Sum.inr _ => e) := by
    calc
      _ = m.prod (fun i e => labelCoord i ^ e *
          δ ^ (match i with
            | Sum.inl _ => 0
            | Sum.inr _ => e)) := by
        exact Finsupp.prod_congr (fun i hi => hfactor i (m i))
      _ = (m.prod fun i e => labelCoord i ^ e) *
          (m.prod fun i e => δ ^ (match i with
            | Sum.inl _ => 0
            | Sum.inr _ => e)) := by simp only [Finsupp.prod, Finset.prod_mul_distrib]
      _ = (m.prod fun i e => labelCoord i ^ e) *
          δ ^ m.sum (fun i e => match i with
            | Sum.inl _ => 0
            | Sum.inr _ => e) := by
        apply congrArg (fun z : ℂ => (m.prod fun i e => labelCoord i ^ e) * z)
        rw [Finsupp.prod, Finsupp.sum]
        exact Finset.prod_pow_eq_pow_sum m.support
          (fun i => match i with
            | Sum.inl _ => 0
            | Sum.inr _ => m i) δ
  have hpow : δ ^ m.sum (fun i e => match i with
      | Sum.inl _ => 0
      | Sum.inr _ => e) *
      δ ^ (N - m.sum (fun i e => match i with
        | Sum.inl _ => 0
        | Sum.inr _ => e)) = δ ^ N := by
    rw [← pow_add, Nat.add_sub_of_le hsecond]
  have hlabelProd : MvPolynomial.eval (labelPt i₀ x y)
      (MvPolynomial.monomial m c) = c * (m.prod fun i e => labelCoord i ^ e) := by
    rw [MvPolynomial.eval_monomial]
    congr 1
    exact Finsupp.prod_congr (fun i hi => by rw [hlabel i])
  have hδeval : MvPolynomial.eval (pairPt x y)
      (MvPolynomial.X (Sum.inr i₀) - MvPolynomial.X (Sum.inl i₀)) = δ := by
    simp [pairPt, u, δ]
  rw [dprofiles2LabelClearTerm, MvPolynomial.eval_mul, MvPolynomial.eval_mul,
    MvPolynomial.eval_C, hbaseEval, MvPolynomial.eval_pow, hδeval,
    hlabelProd, hprod]
  calc
    c * ((m.prod fun i e => labelCoord i ^ e) *
        δ ^ m.sum (fun i e => match i with
          | Sum.inl _ => 0
          | Sum.inr _ => e)) *
        δ ^ (N - m.sum (fun i e => match i with
          | Sum.inl _ => 0
          | Sum.inr _ => e)) =
      (c * (m.prod fun i e => labelCoord i ^ e)) *
        (δ ^ m.sum (fun i e => match i with
          | Sum.inl _ => 0
          | Sum.inr _ => e) *
          δ ^ (N - m.sum (fun i e => match i with
            | Sum.inl _ => 0
            | Sum.inr _ => e))) := by ring
    _ = _ := by rw [hpow]
    _ = _ := by
      rw [mul_comm (c * (m.prod fun i e => labelCoord i ^ e)) (δ ^ N)]
private theorem dprofiles2LabelClear_eval (i₀ : Fin d) (N : ℕ) (G : PairPoly d)
    (hG : G.totalDegree ≤ N) (x y : Point d) (hδ : (y - x) i₀ ≠ 0) :
    MvPolynomial.eval (pairPt x y) (dprofiles2LabelClear i₀ N G) =
      ((y - x) i₀) ^ N * MvPolynomial.eval (labelPt i₀ x y) G := by
  classical
  rw [dprofiles2LabelClear, MvPolynomial.eval_sum]
  calc
    _ = ∑ m ∈ G.support,
        ((y - x) i₀) ^ N *
          MvPolynomial.eval (labelPt i₀ x y) (MvPolynomial.monomial m (G.coeff m)) := by
      apply Finset.sum_congr rfl
      intro m hm
      exact dprofiles2LabelClearTerm_eval i₀ N m (G.coeff m) x y
        ((MvPolynomial.le_totalDegree hm).trans hG) hδ
    _ = ((y - x) i₀) ^ N *
        MvPolynomial.eval (labelPt i₀ x y)
          (∑ m ∈ G.support, MvPolynomial.monomial m (G.coeff m)) := by
      rw [MvPolynomial.eval_sum, Finset.mul_sum]
    _ = _ := by rw [← G.as_sum]
private theorem dprofiles2_exists_generic_coefficients {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → ι → ℂ) (hdiag : ∀ i ∈ s, v i i ≠ 0) :
    ∃ c : ι → ℂ, ∀ i ∈ s, (∑ j ∈ s, c j * v j i) ≠ 0 := by
  classical
  revert hdiag
  induction s using Finset.induction_on with
  | empty =>
      intro _
      exact ⟨0, by simp⟩
  | @insert a s ha ih =>
      intro hdiag
      have hdiagS : ∀ i ∈ s, v i i ≠ 0 := fun i hi => hdiag i (Finset.mem_insert_of_mem hi)
      obtain ⟨c, hc⟩ := ih hdiagS
      let oldSum : ι → ℂ := fun i => ∑ j ∈ s, c j * v j i
      let forbidden : Finset ℂ :=
        (s.image fun i => if hv : v a i = 0 then 0 else -oldSum i / v a i) ∪
          {-oldSum a / v a a}
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset forbidden
      let c' : ι → ℂ := Function.update c a t
      have hsum (i : ι) :
          (∑ j ∈ insert a s, c' j * v j i) = oldSum i + t * v a i := by
        rw [Finset.sum_insert ha]
        have htail : (∑ j ∈ s, c' j * v j i) = oldSum i := by
          apply Finset.sum_congr rfl
          intro j hj
          have hja : j ≠ a := fun h => ha (h ▸ hj)
          simp [c', oldSum, hja]
        calc
          _ = t * v a i + oldSum i := by
            rw [show c' a = t by simp [c'], htail]
          _ = oldSum i + t * v a i := by ring
      have hnew (i : ι) (hi : i ∈ s) : oldSum i + t * v a i ≠ 0 := by
        by_cases hv : v a i = 0
        · simpa [oldSum, hv] using hc i hi
        · intro hz
          have htval : t = -oldSum i / v a i := by
            calc
              t = (t * v a i) / v a i := by field_simp [hv]
              _ = -oldSum i / v a i := by
                congr 1
                linear_combination hz
          have hmem : t ∈ s.image
              (fun q => if hq : v a q = 0 then 0 else -oldSum q / v a q) := by
            apply Finset.mem_image.mpr
            refine ⟨i, hi, ?_⟩
            simpa [hv] using htval.symm
          exact ht (Finset.mem_union.mpr (Or.inl hmem))
      have hnewA : oldSum a + t * v a a ≠ 0 := by
        have hdiagA := hdiag a (Finset.mem_insert_self a s)
        intro hz
        have htval : t = -oldSum a / v a a := by
          calc
            t = (t * v a a) / v a a := by field_simp [hdiagA]
            _ = -oldSum a / v a a := by
              congr 1
              linear_combination hz
        have hmem : t ∈ ({-oldSum a / v a a} : Finset ℂ) := by simp [htval]
        exact ht (Finset.mem_union.mpr (Or.inr hmem))
      refine ⟨c', ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa [hsum] using hnewA
      · rw [hsum]
        exact hnew i hi
end
end TrackD
end DistinctDistances
end

-- DistinctDistances.TrackD.Profiles.ProfileMargins
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
theorem pieceGood_margin_mono (P : Finset (Pt d)) (X : Piece d)
    (θ η ξ K : ℝ) (hmargin : η ≤ ξ) (hX : PieceGood P θ η K X) :
    PieceGood P θ ξ K X := by
  refine { hX with noCapture := ?_ }
  intro j hj b hb hT g hg
  apply hX.noCapture j hj b (fun i => ?_) hT g hg
  obtain ⟨hbefore, hafter⟩ := hb i
  constructor
  · intro hi
    have h := hbefore hi
    linarith
  · intro hi
    have h := hafter hi
    linarith
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.RegularityMass
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
theorem regularity_exp_threshold (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    ∃ s₀ : ℝ, ∀ s ≥ s₀, Real.exp (-a * s) ≤ ε := by
  refine ⟨-Real.log ε / a, ?_⟩
  intro s hs
  have hm := (div_le_iff₀ ha).mp hs
  have he : -a * s ≤ Real.log ε := by linarith
  exact (Real.exp_le_exp.mpr he).trans_eq (Real.exp_log hε)
theorem regularity_scale_product (B s : ℝ) (t : Fin d → ℝ) (j : ℕ) :
    eScale B s t j * tailScale B s t j = B ^ d * Real.exp ((∑ i, t i) * s) := by
  unfold eScale tailScale
  simp only [Finset.prod_filter]
  rw [← Finset.prod_mul_distrib]
  have hprod :
      (∏ i : Fin d, (if i.val < j then cutScale B s t i else 1) *
        (if j ≤ i.val then cutScale B s t i else 1)) = ∏ i : Fin d, cutScale B s t i := by
    apply Finset.prod_congr rfl
    intro i hi
    by_cases h : i.val < j
    · simp [h, Nat.not_le.mpr h]
    · simp [h, Nat.le_of_not_gt h]
  rw [hprod]
  simp only [cutScale, testDeg, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, ← Finset.sum_mul]
theorem regularity_B_pow (hd : 0 < d) (P : Finset (Pt d)) : cfgB P ^ d = cfgN P := by
  unfold cfgB cfgN
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have he : (1 : ℝ) / (d : ℝ) * (d : ℝ) = 1 := by field_simp
  rw [he, Real.rpow_one]
theorem regularity_family_degree_mono (F G : AffineFamily.Family d) (hsub : F ⊆ G)
    (hpure : ∀ Z ∈ G, Z.IsIrreducible) : (AffineFamily.degree F : ℝ) ≤ AffineFamily.degree G := by
  have hQ : AffineFamily.degree F ≤ AffineFamily.degree G := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro Z hZ hnot
    exact (by norm_num : (0 : ℚ) ≤ 1).trans
      (AffineVariety.one_le_degree Z (hpure Z hZ).ne_top)
  exact_mod_cast hQ
theorem regularity_bad_mass (P : Finset (Pt d)) (X : Piece d) (j : ℕ)
    (bad : AffineFamily.Family d) (q a γ θ : ℝ) (hd : 0 < d) (hs : 0 ≤ X.width)
    (hB : 0 ≤ cfgB P) (hX : PieceGood P θ q 1 X)
    (hdeg : (AffineFamily.degree bad : ℝ) ≤
      eScale (cfgB P) X.width X.path.time j * Real.exp (-a * X.width))
    (hbad : ∀ Z ∈ bad, Z.IsIrreducible)
    (hsum : ∑ i, X.path.time i ≤ γ)
    (hmass : ∀ A : AffineFamily.Family d,
      (∀ Z ∈ A, X.path.IsCarrier j Z ∧ ∃ x ∈ X.pts, toC x ∈ Z) →
      ((X.pts.filter (fun x => ∃ Z ∈ A, toC x ∈ Z)).card : ℝ) ≤
        (∑ Z ∈ A, (Z.degree : ℝ)) * tailScale (cfgB P) X.width X.path.time j *
          Real.exp (θ * X.width)) :
    ((X.pts.filter (fun x => ∃ Z ∈ X.path.localCarriers j (toC x), Z ∈ bad)).card : ℝ) ≤
      X.pts.card * Real.exp ((γ + 2 * θ - a) * X.width) := by
  let A := bad ∩ pieceCarrierFamily X j
  have hA : ∀ Z ∈ A, X.path.IsCarrier j Z ∧ ∃ x ∈ X.pts, toC x ∈ Z := by
    intro Z hZ
    exact (mem_pieceCarrierFamily X j Z).mp (Finset.mem_inter.mp hZ).2
  have hEq : X.pts.filter (fun x => ∃ Z ∈ X.path.localCarriers j (toC x), Z ∈ bad) =
      X.pts.filter (fun x => ∃ Z ∈ A, toC x ∈ Z) := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, Z, ⟨hcarrier, hxZ⟩, hbadZ⟩
      exact ⟨hx, Z, Finset.mem_inter.mpr ⟨hbadZ,
        (mem_pieceCarrierFamily X j Z).mpr ⟨hcarrier, x, hx, hxZ⟩⟩, hxZ⟩
    · rintro ⟨hx, Z, hZA, hxZ⟩
      exact ⟨hx, Z, ⟨(hA Z hZA).1, hxZ⟩, (Finset.mem_inter.mp hZA).1⟩
  have hdegA := regularity_family_degree_mono A bad (Finset.inter_subset_left) hbad
  have hsumA : (∑ Z ∈ A, (Z.degree : ℝ)) = (AffineFamily.degree A : ℝ) := by
    simp [AffineFamily.degree]
  have htail : 0 ≤ tailScale (cfgB P) X.width X.path.time j := by
    unfold tailScale cutScale testDeg
    apply Finset.prod_nonneg
    intro i hi
    exact mul_nonneg hB (Real.exp_nonneg _)
  have hN : 0 ≤ cfgN P := by unfold cfgN; positivity
  rw [hEq]
  calc
    _ ≤ (∑ Z ∈ A, (Z.degree : ℝ)) * tailScale (cfgB P) X.width X.path.time j *
        Real.exp (θ * X.width) := hmass A hA
    _ ≤ (eScale (cfgB P) X.width X.path.time j * Real.exp (-a * X.width)) *
        tailScale (cfgB P) X.width X.path.time j * Real.exp (θ * X.width) := by
      rw [hsumA]
      gcongr
      exact hdegA.trans hdeg
    _ = cfgN P * Real.exp (((∑ i, X.path.time i) + θ - a) * X.width) := by
      rw [show (eScale (cfgB P) X.width X.path.time j * Real.exp (-a * X.width)) *
          tailScale (cfgB P) X.width X.path.time j * Real.exp (θ * X.width) =
          (eScale (cfgB P) X.width X.path.time j * tailScale (cfgB P) X.width X.path.time j) *
            (Real.exp (-a * X.width) * Real.exp (θ * X.width)) by ring]
      rw [regularity_scale_product, regularity_B_pow hd P, ← Real.exp_add, mul_assoc,
        ← Real.exp_add]
      congr 2
      ring
    _ ≤ cfgN P * Real.exp ((γ + θ - a) * X.width) := by
      gcongr
    _ = (cfgN P * Real.exp (-θ * X.width)) *
        Real.exp ((γ + 2 * θ - a) * X.width) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hX.size (Real.exp_nonneg _)
theorem regularity_cut_count (X : Piece d) (j : ℕ)
    (f : AffineVariety d → Poly d) (g : Poly d) (bad : AffineFamily.Family d)
    (ε δ : ℝ)
    (hzero : ∀ x ∈ X.pts,
      (∃ Z ∈ X.path.localCarriers j (toC x),
        f Z ∉ Z.ideal ∧ MvPolynomial.eval (toC x) (f Z) = 0) →
      MvPolynomial.eval (toC x) g = 0)
    (hproper : ∀ Z ∈ pieceCarrierFamily X j, Z ∉ bad → g ∉ Z.ideal)
    (hbad : ((X.pts.filter (fun x =>
      ∃ Z ∈ X.path.localCarriers j (toC x), Z ∈ bad)).card : ℝ) ≤ ε * X.pts.card)
    (hcap : ((X.path.captured j X.pts g).card : ℝ) ≤ δ * X.pts.card) :
    ((X.pts.filter (fun x => ∃ Z ∈ X.path.localCarriers j (toC x),
      f Z ∉ Z.ideal ∧ MvPolynomial.eval (toC x) (f Z) = 0)).card : ℝ) ≤
        (ε + δ) * X.pts.card := by
  let B := X.pts.filter (fun x => ∃ Z ∈ X.path.localCarriers j (toC x), Z ∈ bad)
  let C := X.pts.filter (fun x => ∃ Z ∈ X.path.localCarriers j (toC x),
    f Z ∉ Z.ideal ∧ MvPolynomial.eval (toC x) (f Z) = 0)
  have hsub : C ⊆ B ∪ X.path.captured j X.pts g := by
    intro x hx
    obtain ⟨hxX, hcut⟩ := Finset.mem_filter.mp hx
    by_cases hb : ∃ Z ∈ X.path.localCarriers j (toC x), Z ∈ bad
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxX, hb⟩)
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨hxX, hzero x hxX hcut, ?_⟩
      intro Z hZ
      exact hproper Z ((mem_pieceCarrierFamily X j Z).mpr
        ⟨hZ.1, x, hxX, hZ.2⟩) (fun h => hb ⟨Z, hZ, h⟩)
  have hcard : (C.card : ℝ) ≤ B.card + (X.path.captured j X.pts g).card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hb : (B.card : ℝ) ≤ ε * X.pts.card := hbad
  change (C.card : ℝ) ≤ _
  linarith
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.MDMarginAux
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
theorem md_testDeg_nonneg (B s b : ℝ) (hB : 0 ≤ B) : 0 ≤ testDeg B s b := by
  unfold testDeg
  exact mul_nonneg hB (Real.exp_nonneg _)
theorem md_testDeg_mono_of_nonneg (B s a b : ℝ) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (hab : a ≤ b) : testDeg B s a ≤ testDeg B s b := by
  unfold testDeg
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hs)) hB
theorem md_testDeg_shift (B s a b : ℝ) :
    testDeg B s b = testDeg B s a * Real.exp ((b - a) * s) := by
  unfold testDeg
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring
theorem md_floor_sub_one_le (a : ℝ) (_ha : 0 ≤ a) : (a - 1 : ℝ) ≤ (⌊a⌋₊ : ℝ) := by
  have hlt : a < ((⌊a⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one a
  linarith
theorem md_piece_components_defined (X : Piece d) (j L : ℕ)
    (hdeg : ∀ i : Fin d, i.val < j → (X.path.cut i).totalDegree ≤ L) :
    AffineFamily.ComponentsDefinedInDegree (pieceCarrierFamily X j) L := by
  refine ⟨{f | ∃ i : Fin d, i.val < j ∧ X.path.cut i = f}, ?_, ?_⟩
  · rintro f ⟨i, hi, rfl⟩
    exact hdeg i hi
  · intro Z hZ
    have hcar : X.path.IsCarrier j Z := (mem_pieceCarrierFamily X j Z).mp hZ |>.1
    exact hcar
theorem md_piece_from_lists (X : Piece d) (j L : ℕ) (hL : 1 ≤ L)
    (hdeg : ∀ i : Fin d, i.val < j → (X.path.cut i).totalDegree ≤ L) :
    TrackA.FromAffineLists (pieceCarrierFamily X j) L := by
  refine ⟨1, fun _ => pieceCarrierFamily X j, fun _ => L, ?_, ?_, ?_⟩
  · intro i
    exact ⟨hL, md_piece_components_defined X j L hdeg⟩
  · intro V
    constructor
    · intro hV
      exact ⟨0, hV⟩
    · rintro ⟨i, hi⟩
      have : i = 0 := Fin.eq_zero i
      subst this
      exact hi
  · simp
theorem md_ceil_lt_add_one (a : ℝ) (ha : 0 ≤ a) : (⌈a⌉₊ : ℝ) < a + 1 :=
  Nat.ceil_lt_add_one ha
theorem md_ceil_le_add_one (a : ℝ) (ha : 0 ≤ a) : (⌈a⌉₊ : ℝ) ≤ a + 1 :=
  le_of_lt (md_ceil_lt_add_one a ha)
theorem md_exp_ge (a C : ℝ) (ha : 0 < a) (hC : 0 < C) :
    ∃ s₀ : ℝ, ∀ s ≥ s₀, C ≤ Real.exp (a * s) := by
  obtain ⟨s₀, hs₀⟩ := regularity_exp_threshold a (1 / C) ha (by positivity)
  refine ⟨s₀, ?_⟩
  intro s hs
  have hle := hs₀ s hs
  have hpos : 0 < Real.exp (a * s) := Real.exp_pos _
  have hneg : Real.exp (-a * s) = (Real.exp (a * s))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [hneg] at hle
  have hCpos : 0 < (1 / C : ℝ) := by positivity
  have hinv : (Real.exp (a * s))⁻¹ ≤ (1 / C : ℝ) := hle
  have h1 : C ≤ Real.exp (a * s) := by
    rw [one_div] at hinv
    exact (inv_le_inv₀ hpos hC).mp hinv
  exact h1
theorem md_cfgB_nonneg (P : Finset (Pt d)) : 0 ≤ cfgB P := by
  unfold cfgB
  positivity
theorem md_eScale_nonneg (B s : ℝ) (t : Fin d → ℝ) (j : ℕ) (hB : 0 ≤ B) :
    0 ≤ eScale B s t j := by
  unfold eScale cutScale testDeg
  apply Finset.prod_nonneg
  intro i _
  exact mul_nonneg hB (Real.exp_nonneg _)
theorem md_piece_pure (P : Finset (Pt d)) (X : Piece d) (θ ξ K : ℝ)
    (hX : PieceGood P θ ξ K X) (j : ℕ) (hj : j ≤ d) :
    AffineFamily.IsPure (pieceCarrierFamily X j) (d - j) := by
  have hpool := poolCarrierFamily_pure P {X} θ ξ K
    (by intro Y hY; have : Y = X := Finset.mem_singleton.mp hY; subst this; exact hX)
    j hj
  have heq : poolCarrierFamily {X} j = pieceCarrierFamily X j := by
    simp [poolCarrierFamily]
  rw [heq] at hpool
  exact hpool
theorem md_const_le_large3 (C : ℝ) (hC : 0 ≤ C) :
    6 * C * (C + 1) ≤ 100 * (C + 2) ^ 2 + 100 := by
  nlinarith [sq_nonneg C, hC]
theorem md_const_2C1_le (C : ℝ) (hC : 0 ≤ C) :
    2 * (C + 1) ≤ 100 * (C + 2) ^ 2 + 100 := by
  nlinarith [sq_nonneg C, hC]
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.RegularityZero
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
theorem regularity_zero_carrier (π : CutPath d) (Z : AffineVariety d)
    (hZ : π.IsCarrier 0 Z) : Z.ideal = ⊥ := by
  have hs : π.system 0 = ⊥ := by simp [CutPath.system]
  change Z.ideal ∈ (π.system 0).minimalPrimes at hZ
  rw [hs, Ideal.minimalPrimes_eq_subsingleton_self] at hZ
  simpa using hZ
theorem regularity_pool_tolerance_mono (P : Finset (Pt d)) (pl : Finset (Piece d))
    (θ θ' η K ρ s : ℝ) (t : Fin d → ℝ) (hθ : θ ≤ θ') (hs : 0 ≤ s)
    (hpl : PoolGood P θ η K ρ pl s t) : PoolGood P θ' η K ρ pl s t := by
  refine { hpl with pieces := ?_, count := ?_ }
  · intro X hX
    exact dprofiles2_pieceGood_mono P X hθ (by simpa [hpl.width X hX] using hs)
      (hpl.pieces X hX)
  · exact hpl.count.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hθ hs))
theorem regularity_test_mono (B s a b : ℝ) (hB : 0 ≤ B) (hs : 0 ≤ s) (hab : a ≤ b) :
    testDeg B s a ≤ testDeg B s b := by
  unfold testDeg
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hs)) hB
theorem regularity_empty_kernel (y : Point d) : jacKer (∅ : Finset (Poly d)) y = ⊤ := by
  ext v
  simp only [jacKer, Submodule.mem_iInf, Submodule.mem_top, iff_true]
  intro f hf
  exact False.elim (Finset.notMem_empty f hf)
theorem regularity_jacobian_zero (P : Finset (Pt d)) (pl : Finset (Piece d))
    (θ η K T : ℝ) (hpl : ∀ X ∈ pl, PieceGood P θ η K X) (hT : 1 ≤ T) :
    (∀ y : Point d, MvPolynomial.eval y (1 : Poly d) ≠ 0 →
      Module.finrank ℂ (jacKer (∅ : Finset (Poly d)) y) + 0 ≤ d) ∧
    ∀ X ∈ pl, ∀ x ∈ X.pts, JacRegularAt pl 0 ∅ 1 (toC x) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    rw [regularity_empty_kernel]
    simp [Module.finrank_fintype_fun_eq_card]
  · intro X hX x hx
    obtain ⟨Z, hZ⟩ := local_carrier_exists X x hx ((hpl X hX).vanish x hx) 0
    obtain ⟨hZirr, hdim⟩ := prof_partition_pure X x hx ((hpl X hX).vanish x hx)
      ((hpl X hX).proper x hx) 0 (Nat.zero_le _) Z hZ
    have hZbot := regularity_zero_carrier X.path Z hZ.1
    have htangent : Z.tangentSpace (toC x) = ⊤ := by
      ext v
      simp only [AffineVariety.tangentSpace, Submodule.mem_iInf,
        Submodule.mem_top, iff_true]
      intro f
      have hfzero : f.val = 0 := Ideal.mem_bot.mp (hZbot ▸ f.property)
      rw [hfzero]
      simp [differential]
    have hpoolZ : PoolCarrier pl 0 Z := ⟨X, hX, hZ.1, x, hx, hZ.2⟩
    refine ⟨by simp, Z, ⟨hpoolZ, hZ.2⟩, ?_, ?_, ?_⟩
    · intro Z' hZ'
      obtain ⟨X', _, hcarrier, _⟩ := hZ'.1
      exact AffineVariety.ext ((regularity_zero_carrier X'.path Z' hcarrier).trans hZbot.symm)
    · refine ⟨hZ.2, ?_⟩
      rw [Z.localDimension_eq_dimension (toC x) hZirr hZ.2, hdim, htangent]
      simp [Module.finrank_fintype_fun_eq_card]
    · rw [htangent, regularity_empty_kernel]
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackE.CommonIsolation
noncomputable section
namespace DistinctDistances.SparseCones
open scoped Classical
noncomputable section
theorem common_zero_tangent_dimension {d : ℕ}
    (V : AffineVariety (d + d)) (hV : V.IsIrreducible)
    (p : Point (d + d)) (hp : p ∈ V) (hT : V.tangentSpace p = ⊥) :
    V.dimension = 0 := by
  classical
  have hle := DistinctDistances.TrackD.tangent_finrank_ge_dimension V hV p hp
  rw [hT] at hle
  have hfr0 : Module.finrank ℂ ↥(⊥ : Submodule ℂ (Point (d + d))) = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [hfr0] at hle
  exact Nat.le_zero.mp hle
theorem common_quadratic_section_isolated {d k : ℕ}
    (V : AffineVariety (d + d)) (hV : V.IsIrreducible)
    (E : Fin (2 * k) → Poly (d + d)) (hdegree : ∀ a, (E a).totalDegree ≤ 2)
    (p : Point (d + d)) (hp : p ∈ V)
    (hzero : ∀ a, MvPolynomial.eval p (E a) = 0)
    (hinj : Function.Injective
      ((LinearMap.pi (fun a => differential (E a) p)).domRestrict
        (V.tangentSpace p))) :
    pointIdeal p ∈ (V.ideal ⊔ Ideal.span (Set.range E)).minimalPrimes := by
  classical
  have hJle : V.ideal ⊔ Ideal.span (Set.range E) ≤ pointIdeal p := by
    apply sup_le
    · intro f hf
      have hpPoints : p ∈ V.points := hp
      have hvan : (MvPolynomial.aeval p) f = 0 :=
        (MvPolynomial.mem_zeroLocus_iff.mp hpPoints) f hf
      show f ∈ MvPolynomial.vanishingIdeal ℂ ({p} : Set (Point (d + d)))
      rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
      exact hvan
    · apply Ideal.span_le.mpr
      rintro f ⟨a, rfl⟩
      show E a ∈ MvPolynomial.vanishingIdeal ℂ ({p} : Set (Point (d + d)))
      rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
      simpa [MvPolynomial.aeval_eq_eval] using hzero a
  haveI : (pointIdeal p).IsPrime := (pointIdeal_isMaximal p).isPrime
  obtain ⟨P, hPmin, hPle⟩ := Ideal.exists_minimalPrimes_le hJle
  have hVP : V.ideal ≤ P := le_sup_left.trans hPmin.le
  have hEP : Ideal.span (Set.range E) ≤ P := le_sup_right.trans hPmin.le
  let W : AffineVariety (d + d) := ⟨P, hPmin.isPrime.isRadical⟩
  have hWideal : W.ideal = P := rfl
  have hWirr : W.IsIrreducible := hPmin.isPrime
  have hpW : p ∈ W := by
    show p ∈ W.points
    show p ∈ MvPolynomial.zeroLocus ℂ P
    rw [MvPolynomial.mem_zeroLocus_iff]
    intro f hf
    have hmem : f ∈ pointIdeal p := hPle hf
    have hvan := (MvPolynomial.mem_vanishingIdeal_singleton_iff p f).mp hmem
    simpa using hvan
  have hT : W.tangentSpace p = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hvV : v ∈ V.tangentSpace p := by
      simp only [AffineVariety.tangentSpace, Submodule.mem_iInf,
        LinearMap.mem_ker] at hv ⊢
      intro f
      have hfP : f.val ∈ P := hVP f.property
      have hmem := hv ⟨f.val, hfP⟩
      simpa only [LinearMap.mem_ker] using hmem
    have hEvan : ∀ a, differential (E a) p v = 0 := by
      intro a
      have hEaP : E a ∈ P := hEP (Ideal.subset_span ⟨a, rfl⟩)
      have hmem := (Submodule.mem_iInf _).mp hv ⟨E a, hEaP⟩
      simpa only [LinearMap.mem_ker] using hmem
    have hpi : (LinearMap.pi (fun a => differential (E a) p)) v = 0 := by
      funext a
      simp only [LinearMap.pi_apply, hEvan, Pi.zero_apply]
    have hdom : ((LinearMap.pi (fun a => differential (E a) p)).domRestrict
        (V.tangentSpace p)) ⟨v, hvV⟩ =
        ((LinearMap.pi (fun a => differential (E a) p)).domRestrict
          (V.tangentSpace p)) ⟨0, Submodule.zero_mem _⟩ := by
      simp only [LinearMap.domRestrict_apply, hpi, map_zero]
    have heq := hinj hdom
    exact congrArg Subtype.val heq
  have hdim : W.dimension = 0 := common_zero_tangent_dimension W hWirr p hpW hT
  haveI : P.IsPrime := hPmin.isPrime
  have hPdim : OAI.QuarticPowerFree.affineDimension P = 0 := by
    simpa [hWideal, AffineVariety.dimension] using hdim
  have hPmax : P.IsMaximal := OAI.QuarticPowerFree.zeroDim_isMaximal P hPdim
  have hPeq : P = pointIdeal p :=
    hPmax.eq_of_le (pointIdeal_isMaximal p).ne_top hPle
  rw [← hPeq]
  exact hPmin
end
end DistinctDistances.SparseCones
end
