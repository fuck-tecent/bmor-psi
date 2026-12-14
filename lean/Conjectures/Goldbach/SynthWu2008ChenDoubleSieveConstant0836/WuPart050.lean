import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart047

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryMainJointMean

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private theorem wu1598_joint_triangle_mean {A B S : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hS : 0 < S) :
    (∑ v ∈ Ioc 0 S, ∑ u ∈ Ioc 0 S,
      if u ≤ v then (u.gcd A : ℝ) * v.gcd B / (v : ℝ) ^ 2 else 0) ≤
      (fouvryTau 2 A : ℝ) * fouvryTau 2 B * (1 + Real.log S) := by
  have hrow (v : ℕ) (hv : v ∈ Ioc 0 S) :
      (∑ u ∈ Ioc 0 S,
        if u ≤ v then (u.gcd A : ℝ) * v.gcd B / (v : ℝ) ^ 2 else 0) ≤
      (fouvryTau 2 A : ℝ) * ((v.gcd B : ℝ) / v) := by
    have hv0 : (0 : ℝ) < v := by exact_mod_cast (mem_Ioc.mp hv).1
    have hfilter : (Ioc 0 S).filter (fun u => u ≤ v) = Ioc 0 v := by
      ext u
      simp only [mem_filter, mem_Ioc]
      have := (mem_Ioc.mp hv).2
      omega
    rw [← sum_filter, hfilter, ← sum_div, ← sum_mul]
    have hmean : (∑ u ∈ Ioc 0 v, (u.gcd A : ℝ)) ≤
        (v : ℝ) * fouvryTau 2 A := by
      exact_mod_cast (show (∑ u ∈ Ioc 0 v, u.gcd A) ≤ v * fouvryTau 2 A by
        simpa only [Nat.gcd_comm, fouvryTau_two] using sum_gcd_le hA.ne' v)
    calc
      _ ≤ ((v : ℝ) * fouvryTau 2 A) * v.gcd B / (v : ℝ) ^ 2 := by gcongr
      _ = _ := by field_simp
  calc
    _ ≤ ∑ v ∈ Ioc 0 S, (fouvryTau 2 A : ℝ) * ((v.gcd B : ℝ) / v) :=
      sum_le_sum hrow
    _ = (fouvryTau 2 A : ℝ) * ∑ v ∈ Ioc 0 S, (v.gcd B : ℝ) / v :=
      (mul_sum _ _ _).symm
    _ ≤ (fouvryTau 2 A : ℝ) *
        ((fouvryTau 2 B : ℝ) * (1 + Real.log S)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [Nat.floor_natCast, Nat.gcd_comm] using
        sum_gcd_div_le_tau_log (by exact_mod_cast hS : (1 : ℝ) ≤ S)
          (Ioc 0 S) (by simp) hB
    _ = _ := by ring

theorem mainJoint_angular_mean {A B S : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hS : 0 < S) :
    (∑ u ∈ Ioc 0 S, ∑ v ∈ Ioc 0 S,
      (u.gcd A : ℝ) * v.gcd B / ((max u v : ℕ) : ℝ) ^ 2) ≤
      2 * (fouvryTau 2 A : ℝ) * fouvryTau 2 B * (1 + Real.log S) := by
  calc
    _ ≤ ∑ u ∈ Ioc 0 S, ∑ v ∈ Ioc 0 S,
        ((if u ≤ v then (u.gcd A : ℝ) * v.gcd B / (v : ℝ) ^ 2 else 0) +
         (if v ≤ u then (v.gcd B : ℝ) * u.gcd A / (u : ℝ) ^ 2 else 0)) := by
      apply sum_le_sum
      intro u _
      apply sum_le_sum
      intro v _
      rcases le_total u v with huv | hvu
      · rw [max_eq_right huv, ite_eq_left huv]
        exact le_add_of_nonneg_right (by split_ifs <;> positivity)
      · rw [max_eq_left hvu, ite_eq_left hvu, mul_comm (v.gcd B : ℝ)]
        exact le_add_of_nonneg_left (by split_ifs <;> positivity)
    _ = (∑ v ∈ Ioc 0 S, ∑ u ∈ Ioc 0 S,
        if u ≤ v then (u.gcd A : ℝ) * v.gcd B / (v : ℝ) ^ 2 else 0) +
        (∑ u ∈ Ioc 0 S, ∑ v ∈ Ioc 0 S,
        if v ≤ u then (v.gcd B : ℝ) * u.gcd A / (u : ℝ) ^ 2 else 0) := by
      simp only [sum_add_distrib]
      rw [sum_comm]
    _ ≤ (fouvryTau 2 A : ℝ) * fouvryTau 2 B * (1 + Real.log S) +
        (fouvryTau 2 B : ℝ) * fouvryTau 2 A * (1 + Real.log S) := by
      exact add_le_add (wu1598_joint_triangle_mean hA hB hS) (wu1598_joint_triangle_mean hB hA hS)
    _ = _ := by ring

theorem mainJoint_mean_envelope {a U V : ℤ} (ha : a ≠ 0) (hU : U ≠ 0) (hV : V ≠ 0)
    {S : ℕ} (hS : 0 < S) {T : ℝ} (hT : 0 ≤ T)
    (henv : ∀ n : ℕ, 0 < n → n ≤ a.natAbs * (U.natAbs + V.natAbs) * S →
      (fouvryTau 2 n : ℝ) ≤ T)
    (P : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ P, (0 < p.1 ∧ p.1 ≤ S) ∧ (0 < p.2 ∧ p.2 ≤ S) ∧
      mainJointNumerator a U V p.1 p.2 ≠ 0) :
    (∑ p ∈ P, ((p.1 * p.2).gcd (mainJointNumerator a U V p.1 p.2).natAbs : ℝ) *
      fouvryTau 2 (mainJointNumerator a U V p.1 p.2).natAbs) ≤
      2 * (S : ℝ) ^ 2 * (fouvryTau 2 (a * U).natAbs : ℝ) *
        fouvryTau 2 (a * V).natAbs * T ^ 2 * (1 + Real.log S) := by
  let C := ((Ioc 0 S) ×ˢ (Ioc 0 S)).filter
    (fun p : ℕ × ℕ => p.1.Coprime p.2 ∧ mainJointNumerator a U V p.1 p.2 ≠ 0)
  let Q := C.sigma (fun p => Ioc 0 (S / max p.1 p.2))
  let F := fun z : (p : ℕ × ℕ) × ℕ =>
    ((((z.2 * z.1.1) * (z.2 * z.1.2)).gcd
      (mainJointNumerator a U V (z.2 * z.1.1) (z.2 * z.1.2)).natAbs : ℝ) *
      fouvryTau 2 (mainJointNumerator a U V (z.2 * z.1.1) (z.2 * z.1.2)).natAbs)
  let e := fun p : ℕ × ℕ =>
    (⟨(p.1 / p.1.gcd p.2, p.2 / p.1.gcd p.2), p.1.gcd p.2⟩ :
      (p : ℕ × ℕ) × ℕ)
  have hrecon (p : ℕ × ℕ) :
      (e p).2 * (e p).1.1 = p.1 ∧ (e p).2 * (e p).1.2 = p.2 :=
    ⟨Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)⟩
  have hinj : Set.InjOn e (↑P : Set (ℕ × ℕ)) := by
    intro p _ q _ he
    apply Prod.ext
    · calc
        p.1 = (e p).2 * (e p).1.1 := (hrecon p).1.symm
        _ = (e q).2 * (e q).1.1 := by rw [he]
        _ = q.1 := (hrecon q).1
    · calc
        p.2 = (e p).2 * (e p).1.2 := (hrecon p).2.symm
        _ = (e q).2 * (e q).1.2 := by rw [he]
        _ = q.2 := (hrecon q).2
  have hmem (p : ℕ × ℕ) (hp : p ∈ P) : e p ∈ Q := by
    obtain ⟨hs, ht, hn⟩ := hP p hp
    have hg : 0 < p.1.gcd p.2 := Nat.gcd_pos_of_pos_left _ hs.1
    have hu : 0 < p.1 / p.1.gcd p.2 :=
      Nat.div_pos (Nat.le_of_dvd hs.1 (Nat.gcd_dvd_left _ _)) hg
    have hv : 0 < p.2 / p.1.gcd p.2 :=
      Nat.div_pos (Nat.le_of_dvd ht.1 (Nat.gcd_dvd_right _ _)) hg
    have huS := (Nat.div_le_self p.1 (p.1.gcd p.2)).trans hs.2
    have hvS := (Nat.div_le_self p.2 (p.1.gcd p.2)).trans ht.2
    have hD : mainJointNumerator a U V (e p).1.1 (e p).1.2 ≠ 0 := by
      intro hz
      have hh := mainJointNumerator_scale a U V (e p).2 (e p).1.1 (e p).1.2
      rw [(hrecon p).1, (hrecon p).2, hz, mul_zero] at hh
      exact hn hh
    have hbound : (e p).2 * max (e p).1.1 (e p).1.2 ≤ S := by
      rcases le_total (e p).1.1 (e p).1.2 with h | h
      · rw [max_eq_right h, (hrecon p).2]
        exact ht.2
      · rw [max_eq_left h, (hrecon p).1]
        exact hs.2
    apply mem_sigma.mpr
    refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨hu, huS⟩,
      mem_Ioc.mpr ⟨hv, hvS⟩⟩,
        Nat.gcd_div_gcd_div_gcd_of_pos_left hs.1, hD⟩, ?_⟩
    exact mem_Ioc.mpr ⟨hg, (Nat.le_div_iff_mul_le (lt_of_lt_of_le hu (le_max_left _ _))).mpr
      (by simpa only [Nat.mul_comm] using hbound)⟩
  have hfirst :
      (∑ p ∈ P, ((p.1 * p.2).gcd (mainJointNumerator a U V p.1 p.2).natAbs : ℝ) *
        fouvryTau 2 (mainJointNumerator a U V p.1 p.2).natAbs) ≤ ∑ z ∈ Q, F z := by
    calc
      _ = ∑ p ∈ P, F (e p) := sum_congr rfl (fun p _ => by
        dsimp only [F]
        rw [(hrecon p).1, (hrecon p).2])
      _ = ∑ z ∈ P.image e, F z := (sum_image hinj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (by intro z hz; obtain ⟨p, hp, rfl⟩ := mem_image.mp hz; exact hmem p hp)
        (fun z _ _ => by dsimp only [F]; positivity)
  have hrad (p : ℕ × ℕ) (hp : p ∈ C) :
      (∑ g ∈ Ioc 0 (S / max p.1 p.2), F ⟨p, g⟩) ≤
        (S : ℝ) ^ 2 * T ^ 2 *
          ((p.1.gcd (a * U).natAbs : ℝ) * p.2.gcd (a * V).natAbs /
            ((max p.1 p.2 : ℕ) : ℝ) ^ 2) := by
    obtain ⟨hpbox, hcop, hn⟩ := mem_filter.mp hp
    obtain ⟨hs, ht⟩ := mem_product.mp hpbox
    have hmax : 0 < max p.1 p.2 := lt_of_lt_of_le (mem_Ioc.mp hs).1 (le_max_left _ _)
    have hscaled (g : ℕ) (hg : g ∈ Ioc 0 (S / max p.1 p.2)) :
        g * p.1 ≤ S ∧ g * p.2 ≤ S := by
      have hm : g * max p.1 p.2 ≤ S :=
        (Nat.le_div_iff_mul_le hmax).mp (mem_Ioc.mp hg).2
      exact ⟨(Nat.mul_le_mul_left g (le_max_left _ _)).trans hm,
        (Nat.mul_le_mul_left g (le_max_right _ _)).trans hm⟩
    have hh := mainJoint_radial_mean a U V hcop hn
      (mainJointNumerator_natAbs_le a U V (mem_Ioc.mp hs).2 (mem_Ioc.mp ht).2)
      (fun g hg => mainJointNumerator_natAbs_le a U V (hscaled g hg).1 (hscaled g hg).2)
      hT henv
    change (∑ g ∈ Ioc 0 (S / max p.1 p.2), F ⟨p, g⟩) ≤ _ at hh
    refine hh.trans ?_
    calc
      _ ≤ ((S : ℝ) / max p.1 p.2) ^ 2 * T ^ 2 *
          (p.1.gcd (a * U).natAbs : ℝ) * p.2.gcd (a * V).natAbs := by
        gcongr
        exact Nat.cast_div_le
      _ = _ := by ring
  calc
    _ ≤ ∑ z ∈ Q, F z := hfirst
    _ = ∑ p ∈ C, ∑ g ∈ Ioc 0 (S / max p.1 p.2), F ⟨p, g⟩ := sum_sigma _ _ _
    _ ≤ ∑ p ∈ C, (S : ℝ) ^ 2 * T ^ 2 *
        ((p.1.gcd (a * U).natAbs : ℝ) * p.2.gcd (a * V).natAbs /
          ((max p.1 p.2 : ℕ) : ℝ) ^ 2) := sum_le_sum hrad
    _ ≤ ∑ p ∈ (Ioc 0 S) ×ˢ (Ioc 0 S), (S : ℝ) ^ 2 * T ^ 2 *
        ((p.1.gcd (a * U).natAbs : ℝ) * p.2.gcd (a * V).natAbs /
          ((max p.1 p.2 : ℕ) : ℝ) ^ 2) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = (S : ℝ) ^ 2 * T ^ 2 * ∑ u ∈ Ioc 0 S, ∑ v ∈ Ioc 0 S,
        (u.gcd (a * U).natAbs : ℝ) * v.gcd (a * V).natAbs /
          ((max u v : ℕ) : ℝ) ^ 2 := by rw [sum_product]; simp only [mul_sum]
    _ ≤ (S : ℝ) ^ 2 * T ^ 2 *
        (2 * (fouvryTau 2 (a * U).natAbs : ℝ) * fouvryTau 2 (a * V).natAbs *
          (1 + Real.log S)) :=
      mul_le_mul_of_nonneg_left
        (mainJoint_angular_mean
          (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (mul_ne_zero ha hU)))
          (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (mul_ne_zero ha hV))) hS)
        (by positivity)
    _ = _ := by ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryMainJointSubpower

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem mainJoint_mean_subpower {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a U V : ℤ) (S : ℕ) (P : Finset (ℕ × ℕ)),
      a ≠ 0 → U ≠ 0 → V ≠ 0 →
      (∀ p ∈ P, (0 < p.1 ∧ p.1 ≤ S) ∧ (0 < p.2 ∧ p.2 ≤ S) ∧
        mainJointNumerator a U V p.1 p.2 ≠ 0) →
      (∑ p ∈ P, ((p.1 * p.2).gcd (mainJointNumerator a U V p.1 p.2).natAbs : ℝ) *
        fouvryTau 2 (mainJointNumerator a U V p.1 p.2).natAbs) ≤
        C * (S : ℝ) ^ 2 * (1 + Real.log S) *
          ((a.natAbs * (U.natAbs + V.natAbs) * S : ℕ) : ℝ) ^ δ := by
  obtain ⟨C₀, hC₀, hτ⟩ := fouvryTau_le_const_rpow (k := 2) (by omega)
    (show 0 < δ / 4 by positivity)
  refine ⟨2 * C₀ ^ 4, by positivity, fun a U V S P ha hU hV hP => ?_⟩
  obtain rfl | hS := eq_or_ne S 0
  · have hPe : P = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have := (hP p hp).1
      omega
    simp [hPe]
  have hSpos : 0 < S := Nat.pos_of_ne_zero hS
  let L := a.natAbs * (U.natAbs + V.natAbs) * S
  let T := C₀ * (L : ℝ) ^ (δ / 4)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have henv (n : ℕ) (hn : 0 < n) (hnL : n ≤ L) :
      (fouvryTau 2 n : ℝ) ≤ T := by
    exact (hτ n hn).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hnL)
        (by positivity : 0 ≤ δ / 4)) hC₀.le)
  have hAU : (a * U).natAbs ≤ L := by
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul_left a.natAbs (Nat.le_add_right U.natAbs V.natAbs)).trans
      (Nat.le_mul_of_pos_right _ hSpos)
  have hAV : (a * V).natAbs ≤ L := by
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul_left a.natAbs (Nat.le_add_left V.natAbs U.natAbs)).trans
      (Nat.le_mul_of_pos_right _ hSpos)
  have hτAU := henv (a * U).natAbs
    (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (mul_ne_zero ha hU))) hAU
  have hτAV := henv (a * V).natAbs
    (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (mul_ne_zero ha hV))) hAV
  have hlog : 0 ≤ 1 + Real.log (S : ℝ) := by
    have := Real.log_nonneg (by exact_mod_cast hSpos : (1 : ℝ) ≤ S)
    linarith
  have hpower : ((L : ℝ) ^ (δ / 4)) ^ 4 = (L : ℝ) ^ δ := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg L)]
    congr 1
    norm_num
  calc
    _ ≤ 2 * (S : ℝ) ^ 2 * (fouvryTau 2 (a * U).natAbs : ℝ) *
        fouvryTau 2 (a * V).natAbs * T ^ 2 * (1 + Real.log S) :=
      mainJoint_mean_envelope ha hU hV hSpos hT henv P hP
    _ ≤ 2 * (S : ℝ) ^ 2 * T * T * T ^ 2 * (1 + Real.log S) := by gcongr
    _ = 2 * (S : ℝ) ^ 2 * T ^ 4 * (1 + Real.log S) := by ring
    _ = _ := by
      dsimp only [T]
      rw [mul_pow, hpower]
      ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySecondaryResonanceReindex

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

abbrev WGramSecondaryBase := ℕ × (ℕ × ℕ × ℤ) × (ℕ × ℕ × ℤ)

def wGramSecondaryBase (L : WGramLabel) : WGramSecondaryBase :=
  (L.1.2, L.2)

def wGramSecondaryJoin (v : WGramSecondaryBase) (r : ℕ) : WGramLabel :=
  ((r, v.1), v.2)

theorem wGramSecondaryJoin_base (L : WGramLabel) :
    wGramSecondaryJoin (wGramSecondaryBase L) L.1.1 = L := rfl

def wGramSecondaryLabels (K : WExtractedKey) (a : ℤ)
    (V : Finset (WExtractedTuple × ℤ)) : Finset WGramLabel :=
  (wGramLabels V).filter (fun L => wGramNumerator K a L ≠ 0 ∧ wGramSecondaryResonant L)

def wGramSecondaryBases (G : Finset WGramLabel) : Finset WGramSecondaryBase :=
  G.image wGramSecondaryBase

def wGramSecondaryFiber (G : Finset WGramLabel) (v : WGramSecondaryBase) : Finset ℕ :=
  (G.filter (fun L => wGramSecondaryBase L = v)).image (fun L => L.1.1)

theorem mem_wGramSecondaryFiber {G : Finset WGramLabel}
    {v : WGramSecondaryBase} {r : ℕ} :
    r ∈ wGramSecondaryFiber G v ↔ wGramSecondaryJoin v r ∈ G := by
  constructor
  · intro hr
    obtain ⟨L, hL, rfl⟩ := mem_image.mp hr
    obtain ⟨hL, hv⟩ := mem_filter.mp hL
    rw [← hv, wGramSecondaryJoin_base]
    exact hL
  · intro hr
    exact mem_image.mpr ⟨wGramSecondaryJoin v r, mem_filter.mpr ⟨hr, rfl⟩, rfl⟩

theorem sum_wGramSecondaryFiber {A : Type*} [AddCommMonoid A]
    (G : Finset WGramLabel) (F : WGramLabel → A) :
    ∑ L ∈ G, F L =
      ∑ v ∈ wGramSecondaryBases G,
        ∑ r ∈ wGramSecondaryFiber G v, F (wGramSecondaryJoin v r) := by
  rw [show (∑ L ∈ G, F L) =
      ∑ v ∈ wGramSecondaryBases G,
        ∑ L ∈ G.filter (fun L => wGramSecondaryBase L = v), F L from
    (sum_fiberwise_of_maps_to
      (fun L hL => mem_image.mpr ⟨L, hL, rfl⟩) F).symm]
  apply sum_congr rfl
  intro v _
  rw [wGramSecondaryFiber, sum_image]
  · apply sum_congr rfl
    intro L hL
    rw [← (mem_filter.mp hL).2, wGramSecondaryJoin_base]
  · intro L hL L' hL' he
    have hv := (mem_filter.mp hL).2.trans (mem_filter.mp hL').2.symm
    change L.1.1 = L'.1.1 at he
    rw [← wGramSecondaryJoin_base L, ← wGramSecondaryJoin_base L', hv, he]

theorem wGramSecondaryJoin_weight (K : WExtractedKey) (β ζ : ℕ → ℝ)
    (v : WGramSecondaryBase) (r : ℕ) :
    wGramWeight K β ζ (wGramSecondaryJoin v r) =
      (ζ (wKSectionDeltaPrime K * v.2.1.2.1) * β (K.1.1 * v.2.1.1)) *
        (ζ (wKSectionDeltaPrime K * v.2.2.2.1) * β (K.1.1 * v.2.2.1)) := rfl

theorem sum_wGramSecondaryFiber_weight (G : Finset WGramLabel)
    (K : WExtractedKey) (β ζ : ℕ → ℝ) (F : WGramLabel → ℝ) :
    ∑ L ∈ G, |wGramWeight K β ζ L| * F L =
      ∑ v ∈ wGramSecondaryBases G,
        |wGramWeight K β ζ (wGramSecondaryJoin v 0)| *
          ∑ r ∈ wGramSecondaryFiber G v, F (wGramSecondaryJoin v r) := by
  rw [sum_wGramSecondaryFiber]
  apply sum_congr rfl
  intro v _
  simp only [wGramSecondaryJoin_weight, mul_sum]

theorem wGramLabels_r_mem_dyadic
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    {a : ℤ} {x η R S M Z : ℝ} {K : WExtractedKey} {b : ℕ}
    {j cap : Fin 5 → ℕ} {positive : Bool} {c : Finset (ℕ × ℕ)}
    {L : WGramLabel}
    (hL : L ∈ wGramLabels (wCoprimeFiber x N S
      (wGramPrefix N a x η R S M Z K b j cap positive) c)) :
    L.1.1 ∈ Ioc (2 ^ j 3 - 1) (2 ^ (j 3 + 1) - 1) := by
  obtain ⟨⟨t, u⟩, hp, rfl⟩ := mem_image.mp hL
  have ht := (mem_product.mp (mem_filter.mp hp).1).1
  have hb := (mem_filter.mp (mem_filter.mp ht).1).1
  have he := congrFun (mem_filter.mp hb).2.1 3
  have hpos := wAnalyticCoordinates_pos hN (fun _ hq => (mem_Ioc.mp hq).1)
    (mem_filter.mp hb).1 3
  have hdy := (Nat.log_eq_iff (Or.inr ⟨by decide, hpos.ne'⟩)).mp he
  change 2 ^ j 3 ≤ t.1.1.2.1 ∧ t.1.1.2.1 < 2 ^ (j 3 + 1) at hdy
  change t.1.1.2.1 ∈ Ioc (2 ^ j 3 - 1) (2 ^ (j 3 + 1) - 1)
  have hpow : 0 < 2 ^ j 3 := by positivity
  exact mem_Ioc.mpr (by omega)

theorem wGramSecondaryFiber_subset_dyadic
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    {a : ℤ} {x η R S M Z : ℝ} {K : WExtractedKey} {b : ℕ}
    {j cap : Fin 5 → ℕ} {positive : Bool} {c : Finset (ℕ × ℕ)}
    (v : WGramSecondaryBase) :
    wGramSecondaryFiber (wGramSecondaryLabels K a (wCoprimeFiber x N S
      (wGramPrefix N a x η R S M Z K b j cap positive) c)) v ⊆
        Ioc (2 ^ j 3 - 1) (2 ^ (j 3 + 1) - 1) := by
  intro r hr
  exact wGramLabels_r_mem_dyadic hN (mem_filter.mp (mem_wGramSecondaryFiber.mp hr)).1

theorem wGramSecondaryBases_data
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    {a : ℤ} {x η R S M Z : ℝ} {K : WExtractedKey} {b : ℕ}
    {j cap : Fin 5 → ℕ} {positive : Bool} {c : Finset (ℕ × ℕ)}
    {v : WGramSecondaryBase}
    (hv : v ∈ wGramSecondaryBases (wGramSecondaryLabels K a (wCoprimeFiber x N S
      (wGramPrefix N a x η R S M Z K b j cap positive) c))) :
    0 < v.1 ∧ 0 < v.2.1.2.1 ∧ 0 < v.2.2.2.1 ∧
      v.2.2.2.2 * v.2.1.2.1 = v.2.1.2.2 * v.2.2.2.1 ∧
      iv3CorrelationNumerator K.1.2.1 v.1 v.2.1.1 v.2.2.1
        v.2.1.2.1 v.2.2.2.1 a v.2.1.2.2 v.2.2.2.2 ≠ 0 := by
  obtain ⟨L, hL, rfl⟩ := mem_image.mp hv
  obtain ⟨hL, hl, hsec⟩ := mem_filter.mp hL
  obtain ⟨hf, hf', _⟩ := wGramLabels_eligible hN (fun _ hq => (mem_Ioc.mp hq).1)
    (wGramCoprimePrefix_subset N a x η R S M Z K b j cap positive c) hL
  have hcoords {r n m s : ℕ} (h : wKSectionFixedCanonical K r n m s) :
      0 < n ∧ 0 < s := by
    obtain ⟨_, _, _, _, _, _, hs, hn, _⟩ := h
    exact ⟨hn, hs⟩
  exact ⟨(hcoords hf).1, (hcoords hf).2, (hcoords hf').2, hsec, hl⟩

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySecondaryRatioBox

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def secondaryRatioQuadruples (H B : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((Ioc 0 H ×ˢ Ico B (2 * B)) ×ˢ (Ioc 0 H ×ˢ Ioc 0 (2 * B))).filter
    (fun p => p.2.1 * p.1.2 = p.1.1 * p.2.2)

theorem secondaryRatioQuadruples_card (H B : ℕ) :
    (secondaryRatioQuadruples H B).card =
      ∑ h ∈ Ioc 0 H, ∑ s ∈ Ico B (2 * B),
        (secondaryRatioPartners H (2 * B) h s).card := by
  simp only [secondaryRatioQuadruples, secondaryRatioPartners, card_eq_sum_ones,
    sum_filter, sum_product]

theorem secondaryRatioQuadruples_card_le {B : ℕ} (hB : 0 < B) (H : ℕ) :
    ((secondaryRatioQuadruples H B).card : ℝ) ≤
      4 * H * B * (1 + Real.log H) := by
  rw [secondaryRatioQuadruples_card]
  push_cast
  exact secondaryRatioPartners_dyadic_sum_le hB H

theorem secondary_frequency_natAbs_injective (i : ℕ) (positive : Bool) :
    Set.InjOn Int.natAbs (wGramResonanceScaleFrequencies i positive) := by
  intro h hh k hk he
  obtain ⟨m, _, rfl⟩ := mem_image.mp hh
  obtain ⟨n, _, rfl⟩ := mem_image.mp hk
  cases positive <;> simpa using he

theorem wGramPrefix_coordinate_mem_scale
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    {a : ℤ} {x η R S M Z : ℝ} {K : WExtractedKey} {b : ℕ}
    {j cap : Fin 5 → ℕ} {positive : Bool} {c : Finset (ℕ × ℕ)}
    {t : WExtractedTuple × ℤ}
    (ht : t ∈ wCoprimeFiber x N S
      (wGramPrefix N a x η R S M Z K b j cap positive) c) (i : Fin 5) :
    wAnalyticCoordinates t i ∈ wGramResonanceScaleInterval (j i) := by
  have hb := (mem_filter.mp (mem_filter.mp ht).1).1
  have he := congrFun (mem_filter.mp hb).2.1 i
  have hp := wAnalyticCoordinates_pos hN (fun _ hq => (mem_Ioc.mp hq).1)
    (mem_filter.mp hb).1 i
  exact mem_Ico.mpr ((Nat.log_eq_iff (Or.inr ⟨by decide, hp.ne'⟩)).mp he)

theorem wGramPrefix_frequency_mem_scale
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    {a : ℤ} {x η R S M Z : ℝ} {K : WExtractedKey} {b : ℕ}
    {j cap : Fin 5 → ℕ} {positive : Bool} {c : Finset (ℕ × ℕ)}
    {t : WExtractedTuple × ℤ}
    (ht : t ∈ wCoprimeFiber x N S
      (wGramPrefix N a x η R S M Z K b j cap positive) c) :
    t.2 ∈ wGramResonanceScaleFrequencies (j 0) positive := by
  have hn : t.2.natAbs ∈ wGramResonanceScaleInterval (j 0) :=
    wGramPrefix_coordinate_mem_scale hN ht 0
  have hs := (mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1).2.2
  apply mem_image.mpr
  refine ⟨t.2.natAbs, hn, ?_⟩
  cases positive
  · have hh : t.2 ≤ 0 := by simpa using hs
    simp only [Bool.false_eq_true, ↓reduceIte, Int.natCast_natAbs,
      abs_of_nonpos hh, neg_neg]
  · have hh : 0 < t.2 := by simpa using hs
    simp only [↓reduceIte, Int.natCast_natAbs, abs_of_pos hh]

theorem wGramSecondaryBases_scale_data
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    {F : ℕ} (hNF : ∀ n ∈ N, n ≤ F)
    {a : ℤ} {x η R S M Z : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hM : 0 < M) (hZ : 0 < Z) {K : WExtractedKey} {b : ℕ}
    {j cap : Fin 5 → ℕ} {positive : Bool} {c : Finset (ℕ × ℕ)}
    {v : WGramSecondaryBase}
    (hv : v ∈ wGramSecondaryBases (wGramSecondaryLabels K a (wCoprimeFiber x N S
      (wGramPrefix N a x η R S M Z K b j cap positive) c))) :
    v.1 ∈ wGramResonanceScaleInterval (j 2) ∧
    v.2.1.1 ∈ Ioc 0 (F / K.1.1) ∧ v.2.2.1 ∈ Ioc 0 (F / K.1.1) ∧
    v.2.1.2.1 ∈ wGramResonanceScaleInterval (j 4) ∧
    v.2.2.2.1 ∈ wGramResonanceScaleInterval (j 4) ∧
    v.2.1.2.2 ∈ wGramResonanceScaleFrequencies (j 0) positive ∧
    v.2.2.2.2 ∈ wGramResonanceScaleFrequencies (j 0) positive ∧
    v.2.2.2.2 * v.2.1.2.1 = v.2.1.2.2 * v.2.2.2.1 := by
  obtain ⟨L, hL, rfl⟩ := mem_image.mp hv
  obtain ⟨hL, _, hsec⟩ := mem_filter.mp hL
  have hV := wGramCoprimePrefix_subset N a x η R S M Z K b j cap positive c
  obtain ⟨hf, hf', _⟩ := wGramLabels_eligible hN (fun _ hq => (mem_Ioc.mp hq).1) hV hL
  obtain ⟨hsupp, hsupp', _⟩ := wGramLabels_fixedSupport hN hR hS hM hZ hV hL
  have hm₁ : L.2.1.1 ∈ Ioc 0 (F / K.1.1) := by
    refine mem_Ioc.mpr ⟨hf.2.2.2.2.2.2.2.2.1, ?_⟩
    apply (Nat.le_div_iff_mul_le hf.1).mpr
    simpa only [mul_comm] using hNF _ hsupp.2.2.2.1
  have hm₂ : L.2.2.1 ∈ Ioc 0 (F / K.1.1) :=
    (wGramLabels_second_beta_le_upper hN hNF hR hS hM hZ hV hL).2
  obtain ⟨⟨t, u⟩, hp, rfl⟩ := mem_image.mp hL
  obtain ⟨ht, hu⟩ := mem_product.mp (mem_filter.mp hp).1
  exact ⟨wGramPrefix_coordinate_mem_scale hN ht 2, hm₁, hm₂,
    wGramPrefix_coordinate_mem_scale hN ht 4, wGramPrefix_coordinate_mem_scale hN hu 4,
    wGramPrefix_frequency_mem_scale hN ht, wGramPrefix_frequency_mem_scale hN hu, hsec⟩

abbrev WGramSecondaryRatioCode := (ℕ × ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))

def wGramSecondaryRatioCode (v : WGramSecondaryBase) : WGramSecondaryRatioCode :=
  ((v.1, v.2.1.1, v.2.2.1),
    ((v.2.1.2.2.natAbs, v.2.1.2.1), (v.2.2.2.2.natAbs, v.2.2.2.1)))

def wGramSecondaryRatioBox (K : WExtractedKey) (F : ℕ) (j : Fin 5 → ℕ) :
    Finset WGramSecondaryRatioCode :=
  (wGramResonanceScaleInterval (j 2) ×ˢ (Ioc 0 (F / K.1.1) ×ˢ Ioc 0 (F / K.1.1))) ×ˢ
    secondaryRatioQuadruples (2 ^ (j 0 + 1)) (2 ^ j 4)

theorem wGramSecondaryRatioBox_card_le (K : WExtractedKey) (F : ℕ) (j : Fin 5 → ℕ) :
    ((wGramSecondaryRatioBox K F j).card : ℝ) ≤
      (2 ^ j 2 : ℕ) * (F / K.1.1 : ℕ) ^ 2 *
        (4 * (2 ^ (j 0 + 1) : ℕ) * (2 ^ j 4 : ℕ) *
          (1 + Real.log (2 ^ (j 0 + 1) : ℕ))) := by
  simp only [wGramSecondaryRatioBox, card_product, wGramResonanceScaleInterval_card,
    Nat.card_Ioc, Nat.sub_zero, Nat.cast_mul]
  have hq := secondaryRatioQuadruples_card_le (by positivity : 0 < 2 ^ j 4)
    (2 ^ (j 0 + 1))
  simpa only [sq, mul_assoc] using
    mul_le_mul_of_nonneg_left hq (by positivity :
      (0 : ℝ) ≤ (2 ^ j 2 : ℕ) * ((F / K.1.1 : ℕ) * (F / K.1.1 : ℕ)))

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySecondaryRatioCarrier

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private theorem wu1619_frequency_bounds {i : ℕ} {positive : Bool} {h : ℤ}
    (hh : h ∈ wGramResonanceScaleFrequencies i positive) :
    h.natAbs ∈ Ioc 0 (2 ^ (i + 1)) := by
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hh
  have hp : 0 < 2 ^ i := by positivity
  have hn' : n ∈ Ioc 0 (2 ^ (i + 1)) :=
    mem_Ioc.mpr ⟨hp.trans_le (mem_Ico.mp hn).1, (mem_Ico.mp hn).2.le⟩
  cases positive <;> simpa using hn'

theorem wGramSecondaryRatioCode_mem_box
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    {F : ℕ} (hNF : ∀ n ∈ N, n ≤ F)
    {a : ℤ} {x η R S M Z : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hM : 0 < M) (hZ : 0 < Z) {K : WExtractedKey} {b : ℕ}
    {j cap : Fin 5 → ℕ} {positive : Bool} {c : Finset (ℕ × ℕ)}
    {v : WGramSecondaryBase}
    (hv : v ∈ wGramSecondaryBases (wGramSecondaryLabels K a (wCoprimeFiber x N S
      (wGramPrefix N a x η R S M Z K b j cap positive) c))) :
    wGramSecondaryRatioCode v ∈ wGramSecondaryRatioBox K F j := by
  obtain ⟨hn, hm, hm', hs, hs', hh, hh', he⟩ :=
    wGramSecondaryBases_scale_data hN hNF hR hS hM hZ hv
  have heabs := congrArg Int.natAbs he
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at heabs
  refine mem_product.mpr ⟨mem_product.mpr ⟨hn, mem_product.mpr ⟨hm, hm'⟩⟩, ?_⟩
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨mem_product.mpr ⟨wu1619_frequency_bounds hh, ?_⟩,
    mem_product.mpr ⟨wu1619_frequency_bounds hh', ?_⟩⟩, heabs⟩
  · simpa only [wGramSecondaryRatioCode, wGramResonanceScaleInterval,
      pow_succ, Nat.mul_comm] using hs
  · have hp : 0 < 2 ^ j 4 := by positivity
    apply mem_Ioc.mpr
    exact ⟨hp.trans_le (mem_Ico.mp hs').1,
      (mem_Ico.mp hs').2.le.trans_eq (by rw [pow_succ, Nat.mul_comm])⟩

theorem wGramSecondaryRatioCode_injective
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    {F : ℕ} (hNF : ∀ n ∈ N, n ≤ F)
    {a : ℤ} {x η R S M Z : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hM : 0 < M) (hZ : 0 < Z) (K : WExtractedKey) (b : ℕ)
    (j cap : Fin 5 → ℕ) (positive : Bool) (c : Finset (ℕ × ℕ)) :
    Set.InjOn wGramSecondaryRatioCode
      (wGramSecondaryBases (wGramSecondaryLabels K a (wCoprimeFiber x N S
        (wGramPrefix N a x η R S M Z K b j cap positive) c))) := by
  intro v hv w hw he
  have hvd := wGramSecondaryBases_scale_data hN hNF hR hS hM hZ hv
  have hwd := wGramSecondaryBases_scale_data hN hNF hR hS hM hZ hw
  have hh := secondary_frequency_natAbs_injective (j 0) positive
    hvd.2.2.2.2.2.1 hwd.2.2.2.2.2.1 (congrArg (fun q => q.2.1.1) he)
  have hh' := secondary_frequency_natAbs_injective (j 0) positive
    hvd.2.2.2.2.2.2.1 hwd.2.2.2.2.2.2.1 (congrArg (fun q => q.2.2.1) he)
  apply Prod.ext
  · exact congrArg (fun q => q.1.1) he
  · apply Prod.ext
    · apply Prod.ext
      · exact congrArg (fun q => q.1.2.1) he
      · apply Prod.ext
        · exact congrArg (fun q => q.2.1.2) he
        · exact hh
    · apply Prod.ext
      · exact congrArg (fun q => q.1.2.2) he
      · apply Prod.ext
        · exact congrArg (fun q => q.2.2.2) he
        · exact hh'

theorem wGramSecondaryBases_card_le_ratio
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    {F : ℕ} (hNF : ∀ n ∈ N, n ≤ F)
    {a : ℤ} {x η R S M Z : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hM : 0 < M) (hZ : 0 < Z) (K : WExtractedKey) (b : ℕ)
    (j cap : Fin 5 → ℕ) (positive : Bool) (c : Finset (ℕ × ℕ)) :
    ((wGramSecondaryBases (wGramSecondaryLabels K a (wCoprimeFiber x N S
      (wGramPrefix N a x η R S M Z K b j cap positive) c))).card : ℝ) ≤
      (2 ^ j 2 : ℕ) * (F / K.1.1 : ℕ) ^ 2 *
        (4 * (2 ^ (j 0 + 1) : ℕ) * (2 ^ j 4 : ℕ) *
          (1 + Real.log (2 ^ (j 0 + 1) : ℕ))) := by
  apply le_trans _ (wGramSecondaryRatioBox_card_le K F j)
  exact_mod_cast card_le_card_of_injOn wGramSecondaryRatioCode
    (fun _ hv => wGramSecondaryRatioCode_mem_box hN hNF hR hS hM hZ hv)
    (wGramSecondaryRatioCode_injective hN hNF hR hS hM hZ K b j cap positive c)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySecondaryResonanceBound

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem wGramFouvryCost_nonneg {C : ℝ} (hC : 0 ≤ C)
    (ε : ℝ) (a : ℤ) (R S M Z : ℝ) (K : WExtractedKey)
    (j cap : Fin 5 → ℕ) (L : WGramLabel) :
    0 ≤ wGramFouvryCost ε C a R S M Z K j cap L := by
  unfold wGramFouvryCost
  positivity

def wGramSecondaryDyadicMean (ε C : ℝ) (a : ℤ) (R S : ℝ)
    (K : WExtractedKey) (j cap : Fin 5 → ℕ) (v : WGramSecondaryBase) : ℝ :=
  (C * (a.natAbs.divisors.card : ℝ) *
    ((K.D' : ℝ) + ((wKSectionGridUpper R S K j cap + 1 : ℕ) : ℝ) /
      (v.1 * 2 ^ j 3 * v.2.1.2.1 * v.2.2.2.1 : ℕ)) *
    (v.1 * (2 ^ (j 3 + 1) - 1) * v.2.1.2.1 * v.2.2.2.1 : ℕ) ^
      (1 / 2 + ε : ℝ)) *
  ((2 ^ (j 3 + 1) - 1 : ℕ) * Real.sqrt
    ((v.1 * v.2.2.2.1 * v.2.1.2.1 *
      (iv3SecondaryNumerator K.1.2.1 v.2.1.1 v.2.2.1 a
        v.2.1.2.2).natAbs.divisors.card : ℕ) : ℝ))

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySecondaryGcdBound

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def wGramSecondaryGcdDyadicMean (ε C : ℝ) (a : ℤ) (R S : ℝ)
    (K : WExtractedKey) (j cap : Fin 5 → ℕ) (v : WGramSecondaryBase) : ℝ :=
  wGramRCostEnvelope ε C a R S K j cap v.1 v.2.1.2.1 v.2.2.2.1
      (2 ^ j 3 - 1) (2 ^ (j 3 + 1) - 1) *
    ((2 ^ (j 3 + 1) - 1 : ℕ) * Real.sqrt
      ((v.1 * v.2.2.2.1 *
        (v.2.1.2.1.gcd (iv3SecondaryNumerator K.1.2.1 v.2.1.1 v.2.2.1 a
          v.2.1.2.2).natAbs *
          (iv3SecondaryNumerator K.1.2.1 v.2.1.1 v.2.2.1 a
            v.2.1.2.2).natAbs.divisors.card) : ℕ) : ℝ))

theorem wGramSecondaryGcdDyadicMean_nonneg {C : ℝ} (hC : 0 ≤ C)
    (ε : ℝ) (a : ℤ) (R S : ℝ) (K : WExtractedKey)
    (j cap : Fin 5 → ℕ) (v : WGramSecondaryBase) :
    0 ≤ wGramSecondaryGcdDyadicMean ε C a R S K j cap v :=
  mul_nonneg (wGramRCostEnvelope_nonneg hC ε a R S K j cap _ _ _ _ _) (by positivity)

theorem wGramSecondaryGcdDyadicMean_le_old {C : ℝ} (hC : 0 ≤ C)
    (ε : ℝ) (a : ℤ) (R S : ℝ) (K : WExtractedKey)
    (j cap : Fin 5 → ℕ) (v : WGramSecondaryBase) (hs : 0 < v.2.1.2.1) :
    wGramSecondaryGcdDyadicMean ε C a R S K j cap v ≤
      wGramSecondaryDyadicMean ε C a R S K j cap v := by
  have hlow : 2 ^ j 3 - 1 + 1 = 2 ^ j 3 := by
    have hp : 0 < 2 ^ j 3 := by positivity
    omega
  unfold wGramSecondaryGcdDyadicMean wGramRCostEnvelope wGramSecondaryDyadicMean
  rw [hlow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.sqrt_le_sqrt
  exact_mod_cast (show v.1 * v.2.2.2.1 *
      (v.2.1.2.1.gcd (iv3SecondaryNumerator K.1.2.1 v.2.1.1 v.2.2.1 a
        v.2.1.2.2).natAbs *
        (iv3SecondaryNumerator K.1.2.1 v.2.1.1 v.2.2.1 a
          v.2.1.2.2).natAbs.divisors.card) ≤
      v.1 * v.2.2.2.1 * v.2.1.2.1 *
        (iv3SecondaryNumerator K.1.2.1 v.2.1.1 v.2.2.1 a
          v.2.1.2.2).natAbs.divisors.card from by
    rw [mul_assoc (v.1 * v.2.2.2.1)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.gcd_le_left _ hs)))

theorem wGramSecondaryFiber_cost_le_gcdMean
    {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    {a : ℤ} {x η R S M Z : ℝ} {K : WExtractedKey} {b : ℕ}
    {j cap : Fin 5 → ℕ} {positive : Bool} {c : Finset (ℕ × ℕ)}
    {v : WGramSecondaryBase}
    (hv : v ∈ wGramSecondaryBases (wGramSecondaryLabels K a (wCoprimeFiber x N S
      (wGramPrefix N a x η R S M Z K b j cap positive) c))) :
    (∑ r ∈ wGramSecondaryFiber (wGramSecondaryLabels K a (wCoprimeFiber x N S
      (wGramPrefix N a x η R S M Z K b j cap positive) c)) v,
      wGramFouvryCost ε C a R S M Z K j cap (wGramSecondaryJoin v r)) ≤
        wGramSecondaryGcdDyadicMean ε C a R S K j cap v := by
  obtain ⟨hn, hs, hs', hsec, hl⟩ := wGramSecondaryBases_data hN hv
  calc
    _ ≤ ∑ r ∈ Ioc (2 ^ j 3 - 1) (2 ^ (j 3 + 1) - 1),
        wGramFouvryCost ε C a R S M Z K j cap (wGramSecondaryJoin v r) := by
      apply sum_le_sum_of_subset_of_nonneg (wGramSecondaryFiber_subset_dyadic hN v)
      intro r _ _
      exact wGramFouvryCost_nonneg hC ε a R S M Z K j cap _
    _ ≤ _ := wGramFouvryCost_secondary_sum_refined hε hC a R S M Z K j cap
      hn hs hs' hsec hl (2 ^ j 3 - 1) (2 ^ (j 3 + 1) - 1)

theorem wGramSecondaryLabels_weighted_cost_le_gcdMean
    {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    (a : ℤ) (x η R S M Z : ℝ) (K : WExtractedKey) (b : ℕ)
    (j cap : Fin 5 → ℕ) (positive : Bool) (c : Finset (ℕ × ℕ)) (β ζ : ℕ → ℝ) :
    (∑ L ∈ wGramSecondaryLabels K a (wCoprimeFiber x N S
      (wGramPrefix N a x η R S M Z K b j cap positive) c),
      |wGramWeight K β ζ L| * wGramFouvryCost ε C a R S M Z K j cap L) ≤
    ∑ v ∈ wGramSecondaryBases (wGramSecondaryLabels K a (wCoprimeFiber x N S
      (wGramPrefix N a x η R S M Z K b j cap positive) c)),
      |wGramWeight K β ζ (wGramSecondaryJoin v 0)| *
        wGramSecondaryGcdDyadicMean ε C a R S K j cap v := by
  rw [sum_wGramSecondaryFiber_weight]
  apply sum_le_sum
  intro v hv
  exact mul_le_mul_of_nonneg_left (wGramSecondaryFiber_cost_le_gcdMean hε hC hN hv)
    (abs_nonneg _)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySecondaryScaleBound

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def wGramSecondaryNumeratorMax (a : ℤ) (K : WExtractedKey) (F : ℕ)
    (j : Fin 5 → ℕ) : ℕ :=
  a.natAbs * K.1.2.1 * 2 ^ (j 0 + 1) * (F / K.1.1)

def wGramSecondaryBaseCountBound (K : WExtractedKey) (F : ℕ) (j : Fin 5 → ℕ) : ℝ :=
  (2 ^ j 2 : ℕ) * (F / K.1.1 : ℕ) ^ 2 *
    (4 * (2 ^ (j 0 + 1) : ℕ) * (2 ^ j 4 : ℕ) *
      (1 + Real.log (2 ^ (j 0 + 1) : ℕ)))

def wGramSecondaryScaleEnvelope (ε δ C Cτ : ℝ) (a : ℤ) (R S : ℝ)
    (K : WExtractedKey) (F : ℕ) (j cap : Fin 5 → ℕ) : ℝ :=
  (C * (a.natAbs.divisors.card : ℝ) *
    ((K.D' : ℝ) + ((wKSectionGridUpper R S K j cap + 1 : ℕ) : ℝ) /
      (2 ^ j 2 * 2 ^ j 3 * 2 ^ j 4 * 2 ^ j 4 : ℕ)) *
    (2 ^ (j 2 + 1) * (2 ^ (j 3 + 1) - 1) *
      2 ^ (j 4 + 1) * 2 ^ (j 4 + 1) : ℕ) ^ (1 / 2 + ε : ℝ)) *
    ((2 ^ (j 3 + 1) - 1 : ℕ) * Real.sqrt
      ((2 ^ (j 2 + 1) * 2 ^ (j 4 + 1) * 2 ^ (j 4 + 1) : ℕ) *
        (Cτ * (wGramSecondaryNumeratorMax a K F j : ℝ) ^ δ)))

theorem wGramSecondaryScaleEnvelope_nonneg {C : ℝ} (hC : 0 ≤ C)
    (ε δ Cτ : ℝ) (a : ℤ) (R S : ℝ) (K : WExtractedKey) (F : ℕ) (j cap : Fin 5 → ℕ) :
    0 ≤ wGramSecondaryScaleEnvelope ε δ C Cτ a R S K F j cap := by
  unfold wGramSecondaryScaleEnvelope
  positivity

theorem wGramSecondaryBases_numerator_le
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    {F : ℕ} (hNF : ∀ n ∈ N, n ≤ F)
    {a : ℤ} {x η R S M Z : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hM : 0 < M) (hZ : 0 < Z) {K : WExtractedKey} {b : ℕ}
    {j cap : Fin 5 → ℕ} {positive : Bool} {c : Finset (ℕ × ℕ)}
    {v : WGramSecondaryBase}
    (hv : v ∈ wGramSecondaryBases (wGramSecondaryLabels K a (wCoprimeFiber x N S
      (wGramPrefix N a x η R S M Z K b j cap positive) c))) :
    (iv3SecondaryNumerator K.1.2.1 v.2.1.1 v.2.2.1 a v.2.1.2.2).natAbs ≤
      wGramSecondaryNumeratorMax a K F j := by
  obtain ⟨_, hm, hm', _, _, hh, _⟩ :=
    wGramSecondaryBases_scale_data hN hNF hR hS hM hZ hv
  have hhbound : v.2.1.2.2.natAbs ≤ 2 ^ (j 0 + 1) := by
    obtain ⟨n, hn, he⟩ := mem_image.mp hh
    rw [← he]
    cases positive <;> simpa using (mem_Ico.mp hn).2.le
  have hdiff := Int.natAbs_coe_sub_coe_le_of_le (mem_Ioc.mp hm').2 (mem_Ioc.mp hm).2
  simp only [iv3SecondaryNumerator, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hhbound) hdiff

theorem wGramSecondaryBases_mean_le_scaleEnvelope {δ : ℝ} (hδ : 0 < δ) :
    ∃ Cτ : ℝ, 0 < Cτ ∧
    ∀ (ε C : ℝ) (N : Finset ℕ) (F : ℕ) (a : ℤ) (x η R S M Z : ℝ)
      (K : WExtractedKey) (b : ℕ) (j cap : Fin 5 → ℕ) (positive : Bool)
      (c : Finset (ℕ × ℕ)),
      0 ≤ ε → 0 ≤ C → (∀ n ∈ N, 0 < n) → (∀ n ∈ N, n ≤ F) →
      0 ≤ R → 0 ≤ S → 0 < M → 0 < Z →
      ∀ v ∈ wGramSecondaryBases (wGramSecondaryLabels K a (wCoprimeFiber x N S
        (wGramPrefix N a x η R S M Z K b j cap positive) c)),
        wGramSecondaryGcdDyadicMean ε C a R S K j cap v ≤
          wGramSecondaryScaleEnvelope ε δ C Cτ a R S K F j cap := by
  obtain ⟨Cτ, hCτ, hτ⟩ := fouvryTau_le_const_rpow (k := 2) (by decide) hδ
  refine ⟨Cτ, hCτ, ?_⟩
  intro ε C N F a x η R S M Z K b j cap positive c hε hC hN hNF hR hS hM hZ v hv
  obtain ⟨hn, _, _, hs, hs', _, _⟩ :=
    wGramSecondaryBases_scale_data hN hNF hR hS hM hZ hv
  obtain ⟨_, hspos, _, hsec, hl⟩ := wGramSecondaryBases_data hN hv
  let A := (iv3SecondaryNumerator K.1.2.1 v.2.1.1 v.2.2.1 a v.2.1.2.2).natAbs
  have hA : 0 < A :=
    Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (iv3SecondaryNumerator_ne_zero hsec hl))
  have hAmax : (A : ℝ) ≤ wGramSecondaryNumeratorMax a K F j := by
    exact_mod_cast wGramSecondaryBases_numerator_le hN hNF hR hS hM hZ hv
  have hτA : (A.divisors.card : ℝ) ≤ Cτ * (wGramSecondaryNumeratorMax a K F j : ℝ) ^ δ := by
    have htau : (A.divisors.card : ℝ) ≤ Cτ * (A : ℝ) ^ δ := by
      simpa only [fouvryTau_two] using hτ A hA
    exact htau.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hAmax hδ.le) hCτ.le)
  have hqlo :
      (2 ^ j 2 * 2 ^ j 3 * 2 ^ j 4 * 2 ^ j 4 : ℕ) ≤
      v.1 * 2 ^ j 3 * v.2.1.2.1 * v.2.2.2.1 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (mem_Ico.mp hn).1)
      (mem_Ico.mp hs).1) (mem_Ico.mp hs').1
  have hqhi :
      v.1 * (2 ^ (j 3 + 1) - 1) * v.2.1.2.1 * v.2.2.2.1 ≤
      2 ^ (j 2 + 1) * (2 ^ (j 3 + 1) - 1) * 2 ^ (j 4 + 1) * 2 ^ (j 4 + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (mem_Ico.mp hn).2.le)
      (mem_Ico.mp hs).2.le) (mem_Ico.mp hs').2.le
  have hsqrt : v.1 * v.2.2.2.1 * v.2.1.2.1 ≤
      2 ^ (j 2 + 1) * 2 ^ (j 4 + 1) * 2 ^ (j 4 + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul (mem_Ico.mp hn).2.le (mem_Ico.mp hs').2.le)
      (mem_Ico.mp hs).2.le
  apply (wGramSecondaryGcdDyadicMean_le_old hC ε a R S K j cap v hspos).trans
  unfold wGramSecondaryDyadicMean wGramSecondaryScaleEnvelope
  apply mul_le_mul
  · apply mul_le_mul
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add le_rfl
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hqlo)
    · exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hqhi) (by linarith)
    · positivity
    · positivity
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.sqrt_le_sqrt
    change ((v.1 * v.2.2.2.1 * v.2.1.2.1 * A.divisors.card : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast hsqrt) hτA (by positivity) (by positivity)
  · positivity
  · positivity

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryMainNonzero

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def iv3MainConstant (n₂ n₂' s s' : ℕ) (a h h' : ℤ) : ℤ :=
  a * n₂ * n₂' * (h' * s - h * s')

theorem iv3CorrelationNumerator_affine (d₁ n n₂ n₂' s s' : ℕ) (a h h' : ℤ) :
    iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h' =
      iv3MainConstant n₂ n₂' s s' a h h' +
        (a * d₁ * (h * n₂' * s' - h' * n₂ * s)) * n := by
  unfold iv3CorrelationNumerator iv3MainConstant
  ring

theorem iv3MainConstant_ne_zero
    {n₂ n₂' s s' : ℕ} {a h h' : ℤ}
    (ha : a ≠ 0) (hn₂ : 0 < n₂) (hn₂' : 0 < n₂')
    (hmain : h' * s ≠ h * s') :
    iv3MainConstant n₂ n₂' s s' a h h' ≠ 0 := by
  unfold iv3MainConstant
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha (by exact_mod_cast hn₂.ne'))
    (by exact_mod_cast hn₂'.ne')) (sub_ne_zero.mpr hmain)

theorem iv3_main_index_gcd (d₁ n n₂ n₂' s s' : ℕ) (a h h' : ℤ) :
    n.gcd (iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h').natAbs =
      n.gcd (iv3MainConstant n₂ n₂' s s' a h h').natAbs := by
  have he := Int.gcd_add_mul_right_right (n : ℤ)
    (iv3MainConstant n₂ n₂' s s' a h h')
    (a * d₁ * (h * n₂' * s' - h' * n₂ * s))
  rw [← iv3CorrelationNumerator_affine] at he
  simpa only [Int.gcd, Int.natAbs_natCast] using he

private theorem wu1600_main_gcd_mul_le (u v : ℕ) {A : ℕ} (hA : 0 < A) :
    (u * v).gcd A ≤ u.gcd A * v.gcd A :=
by
  simpa only [Nat.mul_comm] using gcd_mul_le_gcd_mul_gcd hA u v

theorem iv3_main_gcd_le
    {d₁ n n₂ n₂' r s s' : ℕ} {a h h' : ℤ}
    (hl : iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h' ≠ 0) :
    (n * r * s * s').gcd
        (iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h').natAbs ≤
      n.gcd (iv3MainConstant n₂ n₂' s s' a h h').natAbs *
        (s * s').gcd (iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h').natAbs *
        r.gcd (iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h').natAbs := by
  have hA := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hl)
  calc
    _ = (n * (s * s') * r).gcd
        (iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h').natAbs := by congr 1; ring
    _ ≤ ((n * (s * s')).gcd
        (iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h').natAbs) *
        r.gcd (iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h').natAbs :=
      wu1600_main_gcd_mul_le _ _ hA
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      simpa only [iv3_main_index_gcd] using wu1600_main_gcd_mul_le n (s * s') hA

theorem iv3_main_gcd_r_sum
    {d₁ n n₂ n₂' s s' : ℕ} {a h h' : ℤ}
    (hl : iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h' ≠ 0) (R : ℕ) :
    (∑ r ∈ Ioc 0 R, (n * r * s * s').gcd
      (iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h').natAbs) ≤
      R * (n.gcd (iv3MainConstant n₂ n₂' s s' a h h').natAbs *
        (s * s').gcd (iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h').natAbs *
        (iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h').natAbs.divisors.card) := by
  calc
    _ ≤ ∑ r ∈ Ioc 0 R,
        (n.gcd (iv3MainConstant n₂ n₂' s s' a h h').natAbs *
          (s * s').gcd (iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h').natAbs) *
        r.gcd (iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h').natAbs :=
      sum_le_sum (fun _ _ => iv3_main_gcd_le hl)
    _ = _ * ∑ r ∈ Ioc 0 R,
        r.gcd (iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h').natAbs :=
      (mul_sum _ _ _).symm
    _ ≤ _ * (R *
        (iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h').natAbs.divisors.card) := by
      apply Nat.mul_le_mul_left
      simpa only [Nat.gcd_comm] using sum_gcd_le (Int.natAbs_ne_zero.mpr hl) R
    _ = _ := by ring

theorem iv3_main_sqrt_gcd_r_sum
    {d₁ n n₂ n₂' s s' : ℕ} {a h h' : ℤ}
    (hl : iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h' ≠ 0) (R : ℕ) :
    (∑ r ∈ Ioc 0 R, Real.sqrt ((n * r * s * s').gcd
      (iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h').natAbs : ℝ)) ≤
      R * (Real.sqrt (n.gcd (iv3MainConstant n₂ n₂' s s' a h h').natAbs : ℝ) *
        Real.sqrt (((s * s').gcd
          (iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h').natAbs *
          (iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h').natAbs.divisors.card : ℕ) : ℝ)) := by
  let B := (iv3MainConstant n₂ n₂' s s' a h h').natAbs
  let A := (iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h').natAbs
  have hm : (∑ r ∈ Ioc 0 R, ((n * r * s * s').gcd A : ℝ)) ≤
      (R * (n.gcd B * (s * s').gcd A * A.divisors.card) : ℕ) := by
    exact_mod_cast iv3_main_gcd_r_sum hl R
  calc
    _ ≤ Real.sqrt (R : ℝ) *
        Real.sqrt (∑ r ∈ Ioc 0 R, ((n * r * s * s').gcd A : ℝ)) := by
      simpa using Real.sum_sqrt_mul_sqrt_le (f := fun _ : ℕ => (1 : ℝ))
        (g := fun r => ((n * r * s * s').gcd A : ℝ))
        (Ioc 0 R) (fun _ => by positivity) (fun _ => by positivity)
    _ ≤ Real.sqrt (R : ℝ) *
        Real.sqrt ((R * (n.gcd B * (s * s').gcd A * A.divisors.card) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg R)]
      have he : (R : ℝ) * ((R * (n.gcd B * (s * s').gcd A *
          A.divisors.card) : ℕ) : ℝ) =
          (R : ℝ) ^ 2 * (n.gcd B : ℝ) *
            (((s * s').gcd A * A.divisors.card : ℕ) : ℝ) := by push_cast; ring
      rw [he, Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (Nat.cast_nonneg R)]
      ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryMainNonzeroReindex

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

abbrev WGramMainBase := (ℕ × ℕ × ℤ) × (ℕ × ℕ × ℤ)

def wGramMainLabels (K : WExtractedKey) (a : ℤ)
    (V : Finset (WExtractedTuple × ℤ)) : Finset WGramLabel :=
  (wGramLabels V).filter
    (fun L => wGramNumerator K a L ≠ 0 ∧ ¬ wGramSecondaryResonant L)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryMainRestrictedArithmetic

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def mainRestrictedU (d n m m' : ℕ) (h : ℤ) : ℤ :=
  h * m' * ((d : ℤ) * n - m)

def mainRestrictedMax (a : ℤ) (d N M H S : ℕ) : ℕ :=
  2 * a.natAbs * H * M * (d * N + M) * S

theorem mainRestricted_numerator (d n m m' s s' : ℕ) (a h h' : ℤ) :
    iv3CorrelationNumerator d n m m' s s' a h h' =
      mainJointNumerator a (mainRestrictedU d n m m' h)
        (mainRestrictedU d n m' m h') s s' := by
  unfold iv3CorrelationNumerator mainJointNumerator mainRestrictedU
  ring

theorem mainRestrictedU_ne_zero {d n m m' : ℕ} {h : ℤ}
    (hh : h ≠ 0) (hm' : 0 < m') (hd : (d : ℤ) * n - m ≠ 0) :
    mainRestrictedU d n m m' h ≠ 0 :=
  mul_ne_zero (mul_ne_zero hh (by exact_mod_cast hm'.ne')) hd

theorem mainRestrictedU_abs_le {d n m m' N M H : ℕ} {h : ℤ}
    (hn : n ≤ N) (hm : m ≤ M) (hm' : m' ≤ M) (hh : h.natAbs ≤ H) :
    (mainRestrictedU d n m m' h).natAbs ≤ H * M * (d * N + M) := by
  have hd : ((d : ℤ) * n - m).natAbs ≤ d * N + M := by
    calc
      _ ≤ ((d : ℤ) * n).natAbs + (m : ℤ).natAbs := Int.natAbs_sub_le _ _
      _ = d * n + m := by simp only [Int.natAbs_mul, Int.natAbs_natCast]
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left d hn) hm
  simpa only [mainRestrictedU, Int.natAbs_mul, Int.natAbs_natCast] using
    Nat.mul_le_mul (Nat.mul_le_mul hh hm') hd

theorem mainRestricted_joint_scale_le {d n m m' N M H S : ℕ} {a h h' : ℤ}
    (hn : n ≤ N) (hm : m ≤ M) (hm' : m' ≤ M)
    (hh : h.natAbs ≤ H) (hh' : h'.natAbs ≤ H) :
    a.natAbs * ((mainRestrictedU d n m m' h).natAbs +
      (mainRestrictedU d n m' m h').natAbs) * S ≤ mainRestrictedMax a d N M H S := by
  calc
    _ ≤ a.natAbs * (H * M * (d * N + M) + H * M * (d * N + M)) * S :=
      Nat.mul_le_mul_right S (Nat.mul_le_mul_left _ (Nat.add_le_add
        (mainRestrictedU_abs_le hn hm hm' hh) (mainRestrictedU_abs_le hn hm' hm hh')))
    _ = _ := by unfold mainRestrictedMax; ring

theorem mainRestricted_constant_le {d m m' s s' N M H S : ℕ} {a h h' : ℤ}
    (hm : m ≤ M) (hm' : m' ≤ M) (hs : s ≤ S) (hs' : s' ≤ S)
    (hh : h.natAbs ≤ H) (hh' : h'.natAbs ≤ H) :
    (iv3MainConstant m m' s s' a h h').natAbs ≤ mainRestrictedMax a d N M H S := by
  have hd : (h' * s - h * s').natAbs ≤ H * S + H * S :=
    (Int.natAbs_sub_le _ _).trans (by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using
        Nat.add_le_add (Nat.mul_le_mul hh' hs) (Nat.mul_le_mul hh hs'))
  calc
    _ ≤ a.natAbs * M * M * (H * S + H * S) := by
      simpa only [iv3MainConstant, Int.natAbs_mul, Int.natAbs_natCast] using
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) hm') hd
    _ = 2 * a.natAbs * H * M * M * S := by ring
    _ ≤ _ := Nat.mul_le_mul_right S
      (Nat.mul_le_mul_left _ (Nat.le_add_left M (d * N)))

def mainRestrictedData (d : ℕ) (a : ℤ) (N M S : ℕ) (H : Finset ℤ)
    (v : WGramSecondaryBase) : Prop :=
  v.1 ∈ Ioc 0 N ∧
  v.2.1.1 ∈ Ioc 0 M ∧ v.2.2.1 ∈ Ioc 0 M ∧
  v.2.1.2.1 ∈ Ioc 0 S ∧ v.2.2.2.1 ∈ Ioc 0 S ∧
  v.2.1.2.2 ∈ H ∧ v.2.2.2.2 ∈ H ∧
  (d : ℤ) * v.1 - v.2.1.1 ≠ 0 ∧ (d : ℤ) * v.1 - v.2.2.1 ≠ 0 ∧
  v.2.2.2.2 * v.2.1.2.1 ≠ v.2.1.2.2 * v.2.2.2.1 ∧
  iv3CorrelationNumerator d v.1 v.2.1.1 v.2.2.1 v.2.1.2.1 v.2.2.2.1
    a v.2.1.2.2 v.2.2.2.2 ≠ 0

theorem mainRestricted_sum_fibers {α β : Type*} [DecidableEq α] [DecidableEq β]
    (G : Finset α) (π : α → β) (f : α → ℝ) :
    ∑ v ∈ G, f v = ∑ b ∈ G.image π, ∑ v ∈ G.filter (fun v => π v = b), f v :=
  (sum_fiberwise_of_maps_to (fun v hv => mem_image.mpr ⟨v, hv, rfl⟩) f).symm

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryMainJointAggregate

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private def wu1609_core (v : WGramSecondaryBase) : ℕ × (ℕ × ℤ) × (ℕ × ℤ) :=
  (v.1, (v.2.1.1, v.2.1.2.2), (v.2.2.1, v.2.2.2.2))

private def wu1609_pair (v : WGramSecondaryBase) : ℕ × ℕ :=
  (v.2.1.2.1, v.2.2.2.1)

private def wu1609_join (b : ℕ × (ℕ × ℤ) × (ℕ × ℤ)) (p : ℕ × ℕ) :
    WGramSecondaryBase :=
  (b.1, (b.2.1.1, p.1, b.2.1.2), (b.2.2.1, p.2, b.2.2.2))

private theorem wu1609_join_core (v : WGramSecondaryBase) : wu1609_join (wu1609_core v) (wu1609_pair v) = v := rfl

private def wu1609_indexGcd (a : ℤ) (v : WGramSecondaryBase) : ℝ :=
  (v.1.gcd (iv3MainConstant v.2.1.1 v.2.2.1 v.2.1.2.1 v.2.2.2.1
    a v.2.1.2.2 v.2.2.2.2).natAbs : ℝ)

private def wu1609_jointGcd (d : ℕ) (a : ℤ) (v : WGramSecondaryBase) : ℝ :=
  (((v.2.1.2.1 * v.2.2.2.1).gcd
    (iv3CorrelationNumerator d v.1 v.2.1.1 v.2.2.1 v.2.1.2.1 v.2.2.2.1
      a v.2.1.2.2 v.2.2.2.2).natAbs : ℝ) *
    fouvryTau 2 (iv3CorrelationNumerator d v.1 v.2.1.1 v.2.2.1
      v.2.1.2.1 v.2.2.2.1 a v.2.1.2.2 v.2.2.2.2).natAbs)

private theorem wu1609_index_sum_le
    {d N M S Hmax : ℕ} {a : ℤ} {H : Finset ℤ}
    {G : Finset WGramSecondaryBase} (ha : a ≠ 0)
    (hH : ∀ h ∈ H, h ≠ 0 ∧ h.natAbs ≤ Hmax)
    (hG : ∀ v ∈ G, mainRestrictedData d a N M S H v)
    {T : ℝ} (hT : 0 ≤ T)
    (hτ : ∀ k : ℕ, 0 < k → k ≤ mainRestrictedMax a d N M Hmax S →
      (fouvryTau 2 k : ℝ) ≤ T) :
    (∑ v ∈ G, wu1609_indexGcd a v) ≤
      (N : ℝ) * M ^ 2 * S ^ 2 * (H.card : ℝ) ^ 2 * T := by
  let E := (Ioc 0 M ×ˢ (Ioc 0 S ×ˢ H)) ×ˢ (Ioc 0 M ×ˢ (Ioc 0 S ×ˢ H))
  have hsub : G.image Prod.snd ⊆ E := by
    intro b hb
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
    obtain ⟨_, hm, hm', hs, hs', hh, hh', _⟩ := hG v hv
    exact mem_product.mpr ⟨mem_product.mpr ⟨hm, mem_product.mpr ⟨hs, hh⟩⟩,
      mem_product.mpr ⟨hm', mem_product.mpr ⟨hs', hh'⟩⟩⟩
  have hcard : ((G.image Prod.snd).card : ℝ) ≤
      (M : ℝ) ^ 2 * S ^ 2 * (H.card : ℝ) ^ 2 := by
    have hc : ((G.image Prod.snd).card : ℝ) ≤ E.card := by
      exact_mod_cast card_le_card hsub
    apply hc.trans_eq
    simp only [E, card_product, Nat.card_Ioc, Nat.sub_zero, Nat.cast_mul]
    ring
  have hf (b : WGramMainBase) (hb : b ∈ G.image Prod.snd) :
      (∑ v ∈ G.filter (fun v => v.2 = b), wu1609_indexGcd a v) ≤ N * T := by
    obtain ⟨w, hw, he⟩ := mem_image.mp hb
    obtain ⟨_, hm, hm', hs, hs', hh, hh', _, _, hmain, _⟩ := hG w hw
    have hB : iv3MainConstant b.1.1 b.2.1 b.1.2.1 b.2.2.1 a b.1.2.2 b.2.2.2 ≠ 0 := by
      rw [← he]
      exact iv3MainConstant_ne_zero ha (mem_Ioc.mp hm).1 (mem_Ioc.mp hm').1 hmain
    let B := (iv3MainConstant b.1.1 b.2.1 b.1.2.1 b.2.2.1 a b.1.2.2 b.2.2.2).natAbs
    have hBmax : B ≤ mainRestrictedMax a d N M Hmax S := by
      dsimp only [B]
      rw [← he]
      exact mainRestricted_constant_le (mem_Ioc.mp hm).2 (mem_Ioc.mp hm').2
        (mem_Ioc.mp hs).2 (mem_Ioc.mp hs').2 (hH _ hh).2 (hH _ hh').2
    let F := G.filter (fun v => v.2 = b)
    have hinj : Set.InjOn (fun v : WGramSecondaryBase => v.1) F := by
      intro v hv w hw hn
      exact Prod.ext hn ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm)
    have hsumeq : (∑ v ∈ F, wu1609_indexGcd a v) =
        ∑ n ∈ F.image Prod.fst, (n.gcd B : ℝ) := by
      rw [sum_image hinj]
      apply sum_congr rfl
      intro v hv
      change (v.1.gcd (iv3MainConstant v.2.1.1 v.2.2.1 v.2.1.2.1 v.2.2.2.1
        a v.2.1.2.2 v.2.2.2.2).natAbs : ℝ) = _
      rw [(mem_filter.mp hv).2]
    have hnsub : F.image Prod.fst ⊆ Ioc 0 N := by
      intro n hn
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hn
      exact (hG v (mem_filter.mp hv).1).1
    have hsum : (∑ n ∈ Ioc 0 N, (n.gcd B : ℝ)) ≤ N * (B.divisors.card : ℝ) := by
      exact_mod_cast (show (∑ n ∈ Ioc 0 N, n.gcd B) ≤ N * B.divisors.card by
        simpa only [Nat.gcd_comm] using sum_gcd_le (Int.natAbs_ne_zero.mpr hB) N)
    calc
      _ = ∑ n ∈ F.image Prod.fst, (n.gcd B : ℝ) := hsumeq
      _ ≤ ∑ n ∈ Ioc 0 N, (n.gcd B : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hnsub (fun _ _ _ => by positivity)
      _ ≤ N * (B.divisors.card : ℝ) := hsum
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa only [fouvryTau_two] using
          hτ B (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hB)) hBmax)
        (Nat.cast_nonneg N)
  calc
    _ = ∑ b ∈ G.image Prod.snd, ∑ v ∈ G.filter (fun v => v.2 = b), wu1609_indexGcd a v :=
      mainRestricted_sum_fibers G Prod.snd _
    _ ≤ ∑ _b ∈ G.image Prod.snd, (N : ℝ) * T := sum_le_sum hf
    _ = ((G.image Prod.snd).card : ℝ) * (N * T) := by simp
    _ ≤ ((M : ℝ) ^ 2 * S ^ 2 * (H.card : ℝ) ^ 2) * (N * T) :=
      mul_le_mul_of_nonneg_right hcard (mul_nonneg (Nat.cast_nonneg N) hT)
    _ = _ := by ring

private theorem wu1609_joint_sum_le
    {δ C : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hjoint : ∀ (a U V : ℤ) (S : ℕ) (P : Finset (ℕ × ℕ)),
      a ≠ 0 → U ≠ 0 → V ≠ 0 →
      (∀ p ∈ P, (0 < p.1 ∧ p.1 ≤ S) ∧ (0 < p.2 ∧ p.2 ≤ S) ∧
        mainJointNumerator a U V p.1 p.2 ≠ 0) →
      (∑ p ∈ P, ((p.1 * p.2).gcd (mainJointNumerator a U V p.1 p.2).natAbs : ℝ) *
        fouvryTau 2 (mainJointNumerator a U V p.1 p.2).natAbs) ≤
        C * (S : ℝ) ^ 2 * (1 + Real.log S) *
          ((a.natAbs * (U.natAbs + V.natAbs) * S : ℕ) : ℝ) ^ δ)
    {d N M S Hmax : ℕ} {a : ℤ} {H : Finset ℤ}
    {G : Finset WGramSecondaryBase} (ha : a ≠ 0) (hS : 0 < S)
    (hH : ∀ h ∈ H, h ≠ 0 ∧ h.natAbs ≤ Hmax)
    (hG : ∀ v ∈ G, mainRestrictedData d a N M S H v) :
    (∑ v ∈ G, wu1609_jointGcd d a v) ≤
      ((N : ℝ) * M ^ 2 * (H.card : ℝ) ^ 2) *
        (C * S ^ 2 * (1 + Real.log S) * (mainRestrictedMax a d N M Hmax S : ℝ) ^ δ) := by
  let E := Ioc 0 N ×ˢ ((Ioc 0 M ×ˢ H) ×ˢ (Ioc 0 M ×ˢ H))
  let B := C * S ^ 2 * (1 + Real.log S) * (mainRestrictedMax a d N M Hmax S : ℝ) ^ δ
  have hlog : 0 ≤ 1 + Real.log (S : ℝ) := by
    have := Real.log_nonneg (by exact_mod_cast hS : (1 : ℝ) ≤ S)
    linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsub : G.image wu1609_core ⊆ E := by
    intro b hb
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
    obtain ⟨hn, hm, hm', _, _, hh, hh', _⟩ := hG v hv
    exact mem_product.mpr ⟨hn, mem_product.mpr
      ⟨mem_product.mpr ⟨hm, hh⟩, mem_product.mpr ⟨hm', hh'⟩⟩⟩
  have hcard : ((G.image wu1609_core).card : ℝ) ≤ (N : ℝ) * M ^ 2 * (H.card : ℝ) ^ 2 := by
    have hc : ((G.image wu1609_core).card : ℝ) ≤ E.card := by exact_mod_cast card_le_card hsub
    apply hc.trans_eq
    simp only [E, card_product, Nat.card_Ioc, Nat.sub_zero, Nat.cast_mul]
    ring
  have hf (b : ℕ × (ℕ × ℤ) × (ℕ × ℤ)) (hb : b ∈ G.image wu1609_core) :
      (∑ v ∈ G.filter (fun v => wu1609_core v = b), wu1609_jointGcd d a v) ≤ B := by
    obtain ⟨w, hw, he⟩ := mem_image.mp hb
    obtain ⟨hn, hm, hm', _, _, hh, hh', hd, hd', _⟩ := hG w hw
    let U := mainRestrictedU d b.1 b.2.1.1 b.2.2.1 b.2.1.2
    let V := mainRestrictedU d b.1 b.2.2.1 b.2.1.1 b.2.2.2
    have hU : U ≠ 0 := by
      dsimp only [U]; rw [← he]
      exact mainRestrictedU_ne_zero (hH _ hh).1 (mem_Ioc.mp hm').1 hd
    have hV : V ≠ 0 := by
      dsimp only [V]; rw [← he]
      exact mainRestrictedU_ne_zero (hH _ hh').1 (mem_Ioc.mp hm).1 hd'
    have hmax : a.natAbs * (U.natAbs + V.natAbs) * S ≤ mainRestrictedMax a d N M Hmax S := by
      dsimp only [U, V]; rw [← he]
      exact mainRestricted_joint_scale_le (mem_Ioc.mp hn).2 (mem_Ioc.mp hm).2
        (mem_Ioc.mp hm').2 (hH _ hh).2 (hH _ hh').2
    let F := G.filter (fun v => wu1609_core v = b)
    let P := F.image wu1609_pair
    have hinj : Set.InjOn wu1609_pair F := by
      intro v hv w hw hp
      rw [← wu1609_join_core v, ← wu1609_join_core w, hp,
        (mem_filter.mp hv).2, (mem_filter.mp hw).2]
    have hP (p : ℕ × ℕ) (hp : p ∈ P) :
        (0 < p.1 ∧ p.1 ≤ S) ∧ (0 < p.2 ∧ p.2 ≤ S) ∧
          mainJointNumerator a U V p.1 p.2 ≠ 0 := by
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
      have hvd := hG v (mem_filter.mp hv).1
      refine ⟨mem_Ioc.mp hvd.2.2.2.1, mem_Ioc.mp hvd.2.2.2.2.1, ?_⟩
      dsimp only [U, V]
      rw [← (mem_filter.mp hv).2]
      exact (mainRestricted_numerator d v.1 v.2.1.1 v.2.2.1 v.2.1.2.1
        v.2.2.2.1 a v.2.1.2.2 v.2.2.2.2) ▸ hvd.2.2.2.2.2.2.2.2.2.2
    have hsumeq : (∑ v ∈ F, wu1609_jointGcd d a v) =
        ∑ p ∈ P, ((p.1 * p.2).gcd (mainJointNumerator a U V p.1 p.2).natAbs : ℝ) *
          fouvryTau 2 (mainJointNumerator a U V p.1 p.2).natAbs := by
      rw [show P = F.image wu1609_pair from rfl, sum_image hinj]
      apply sum_congr rfl
      intro v hv
      dsimp only [U, V]
      rw [← (mem_filter.mp hv).2]
      simp only [wu1609_jointGcd, wu1609_core, wu1609_pair, mainRestricted_numerator]
    calc
      _ = _ := hsumeq
      _ ≤ C * (S : ℝ) ^ 2 * (1 + Real.log S) *
          ((a.natAbs * (U.natAbs + V.natAbs) * S : ℕ) : ℝ) ^ δ :=
        hjoint a U V S P ha hU hV hP
      _ ≤ B := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hmax) hδ) (by positivity)
  calc
    _ = ∑ b ∈ G.image wu1609_core, ∑ v ∈ G.filter (fun v => wu1609_core v = b), wu1609_jointGcd d a v :=
      mainRestricted_sum_fibers G wu1609_core _
    _ ≤ ∑ _b ∈ G.image wu1609_core, B := sum_le_sum hf
    _ = ((G.image wu1609_core).card : ℝ) * B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hB

theorem mainRestricted_sqrt_gcd_sum {δ : ℝ} (hδ : 0 < δ) :
    ∃ Cτ Cjoint : ℝ, 0 < Cτ ∧ 0 < Cjoint ∧
    ∀ (d N M Hmax S R : ℕ) (a : ℤ) (H : Finset ℤ) (G : Finset WGramSecondaryBase),
      a ≠ 0 → 0 < S →
      (∀ h ∈ H, h ≠ 0 ∧ h.natAbs ≤ Hmax) →
      (∀ v ∈ G, mainRestrictedData d a N M S H v) →
      (∑ v ∈ G, ∑ r ∈ Ioc 0 R, Real.sqrt
        ((v.1 * r * v.2.1.2.1 * v.2.2.2.1).gcd
          (iv3CorrelationNumerator d v.1 v.2.1.1 v.2.2.1 v.2.1.2.1 v.2.2.2.1
            a v.2.1.2.2 v.2.2.2.2).natAbs : ℝ)) ≤
        R * (Real.sqrt ((N : ℝ) * M ^ 2 * S ^ 2 * (H.card : ℝ) ^ 2 *
            (Cτ * (mainRestrictedMax a d N M Hmax S : ℝ) ^ δ)) *
          Real.sqrt (((N : ℝ) * M ^ 2 * (H.card : ℝ) ^ 2) *
            (Cjoint * S ^ 2 * (1 + Real.log S) *
              (mainRestrictedMax a d N M Hmax S : ℝ) ^ δ))) := by
  obtain ⟨Cτ, hCτ, hτ⟩ := fouvryTau_le_const_rpow (k := 2) (by decide) hδ
  obtain ⟨Cjoint, hCjoint, hjoint⟩ := mainJoint_mean_subpower hδ
  refine ⟨Cτ, Cjoint, hCτ, hCjoint, ?_⟩
  intro d N M Hmax S R a H G ha hS hH hG
  have hi := wu1609_index_sum_le ha hH hG
    (show 0 ≤ Cτ * (mainRestrictedMax a d N M Hmax S : ℝ) ^ δ by positivity)
    (fun k hk hkmax => (hτ k hk).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast hkmax) hδ.le) hCτ.le))
  have hj := wu1609_joint_sum_le hδ.le hCjoint.le hjoint ha hS hH hG
  calc
    _ ≤ ∑ v ∈ G, (R : ℝ) *
        (Real.sqrt (wu1609_indexGcd a v) * Real.sqrt (wu1609_jointGcd d a v)) := by
      apply sum_le_sum
      intro v hv
      simpa only [wu1609_indexGcd, wu1609_jointGcd, Nat.cast_mul, fouvryTau_two] using
        iv3_main_sqrt_gcd_r_sum (hG v hv).2.2.2.2.2.2.2.2.2.2 R
    _ = R * ∑ v ∈ G, Real.sqrt (wu1609_indexGcd a v) * Real.sqrt (wu1609_jointGcd d a v) :=
      (mul_sum _ _ _).symm
    _ ≤ R * (Real.sqrt (∑ v ∈ G, wu1609_indexGcd a v) *
        Real.sqrt (∑ v ∈ G, wu1609_jointGcd d a v)) :=
      mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le G
        (fun _ => by dsimp [wu1609_indexGcd]; positivity)
        (fun _ => by dsimp [wu1609_jointGcd]; positivity)) (Nat.cast_nonneg R)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul (Real.sqrt_le_sqrt hi) (Real.sqrt_le_sqrt hj)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Nat.cast_nonneg R)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryGramResonanceScaleBound

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def wGramResonanceScaleProductMax (K : WExtractedKey) (F : ℕ)
    (j : Fin 5 → ℕ) : ℕ :=
  2 ^ (j 0 + 1) * (F / K.1.1) * 2 ^ (j 4 + 1)

def wGramResonanceScaleDivisorMax (K : WExtractedKey) (F : ℕ)
    (j : Fin 5 → ℕ) : ℕ :=
  K.1.2.1 * 2 ^ (j 2 + 1) + wGramResonanceScaleProductMax K F j

def wGramResonanceScaleEnvelope (K : WExtractedKey) (F : ℕ)
    (j : Fin 5 → ℕ) (ε : ℝ) : ℝ :=
  (wGramResonanceScaleProductMax K F j : ℝ) ^ (2 * ε) *
    (wGramResonanceScaleDivisorMax K F j : ℝ) ^ ε

theorem wGramResonanceScaleEnvelope_nonneg (K : WExtractedKey) (F : ℕ)
    (j : Fin 5 → ℕ) (ε : ℝ) :
    0 ≤ wGramResonanceScaleEnvelope K F j ε := by
  unfold wGramResonanceScaleEnvelope
  positivity

private theorem wu1621_frequency_natAbs_le
    {i : ℕ} {positive : Bool} {h : ℤ}
    (hh : h ∈ wGramResonanceScaleFrequencies i positive) :
    h.natAbs ≤ 2 ^ (i + 1) := by
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hh
  have hn' := (mem_Ico.mp hn).2.le
  cases positive <;> simpa using hn'

theorem wGramResonanceScaleBox_bounds
    {K : WExtractedKey} {F : ℕ} {j : Fin 5 → ℕ} {positive : Bool}
    {v : WGramResonanceBase} (hv : v ∈ wGramResonanceScaleBox K F j positive) :
    (wGramResonanceProduct v).natAbs ≤ wGramResonanceScaleProductMax K F j ∧
      K.1.2.1 * v.1.2 + (wGramResonanceProduct v).natAbs ≤
        wGramResonanceScaleDivisorMax K F j := by
  obtain ⟨hrn, hrest⟩ := mem_product.mp hv
  obtain ⟨hh, hns⟩ := mem_product.mp hrest
  obtain ⟨hn, hs⟩ := mem_product.mp hns
  have hn₁ := (mem_Ico.mp (mem_product.mp hrn).2).2.le
  have hA : (wGramResonanceProduct v).natAbs ≤
      wGramResonanceScaleProductMax K F j := by
    simp only [wGramResonanceProduct, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul (wu1621_frequency_natAbs_le hh) (mem_Ioc.mp hn).2)
      (mem_Ico.mp hs).2.le
  exact ⟨hA, Nat.add_le_add (Nat.mul_le_mul_left _ hn₁) hA⟩

theorem wGramResonanceScale_le_envelope
    {K : WExtractedKey} {F : ℕ} {j : Fin 5 → ℕ} {positive : Bool}
    {v : WGramResonanceBase} (hv : v ∈ wGramResonanceScaleBox K F j positive)
    {ε : ℝ} (hε : 0 ≤ ε) :
    wGramResonanceScale K ε v ≤ wGramResonanceScaleEnvelope K F j ε := by
  have hb := wGramResonanceScaleBox_bounds hv
  exact mul_le_mul
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hb.1)
      (mul_nonneg (by norm_num) hε))
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hb.2) hε)
    (by positivity) (by positivity)

theorem sum_wGramResonanceScale_le_box
    {K : WExtractedKey} {F : ℕ} {j : Fin 5 → ℕ} {positive : Bool}
    {G : Finset WGramResonanceBase} (hG : G ⊆ wGramResonanceScaleBox K F j positive)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (∑ v ∈ G, wGramResonanceScale K ε v) ≤
      (wGramResonanceScaleBoxCard K F j : ℝ) *
        wGramResonanceScaleEnvelope K F j ε := by
  have hc := (card_le_card hG).trans (wGramResonanceScaleBox_card_le K F j positive)
  calc
    _ ≤ ∑ _v ∈ G, wGramResonanceScaleEnvelope K F j ε :=
      sum_le_sum (fun _ hv => wGramResonanceScale_le_envelope (hG hv) hε)
    _ = (G.card : ℝ) * wGramResonanceScaleEnvelope K F j ε := by
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hc)
      (wGramResonanceScaleEnvelope_nonneg K F j ε)

theorem wGramResonanceBases_sum_le_scaleBox
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    {F : ℕ} (hNF : ∀ n ∈ N, n ≤ F)
    {a : ℤ} {x η R S M Z : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hM : 0 < M) (hZ : 0 < Z) (K : WExtractedKey) (b : ℕ)
    (j cap : Fin 5 → ℕ) (positive : Bool) (c : Finset (ℕ × ℕ))
    {ε : ℝ} (hε : 0 ≤ ε) :
    (∑ v ∈ wGramResonanceBases (wGramZeroLabels K a (wCoprimeFiber x N S
      (wGramPrefix N a x η R S M Z K b j cap positive) c)),
        wGramResonanceScale K ε v) ≤
      (wGramResonanceScaleBoxCard K F j : ℝ) *
        wGramResonanceScaleEnvelope K F j ε :=
  sum_wGramResonanceScale_le_box
    (wGramResonanceBases_subset_scaleBox hN hNF hR hS hM hZ K b j cap positive c) hε

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryGramResonanceScaleEnergy

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem wSeparatedCorrelationEnergy_resonance_scaleBox
    {ε κ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) :
    ∃ Czero Cnonzero : ℝ, 0 < Czero ∧ 0 < Cnonzero ∧
    ∀ (N : Finset ℕ) (F : ℕ) (a : ℤ) (x η R S M Z T εSupport : ℝ)
      (K : WExtractedKey) (b : ℕ) (j cap : Fin 5 → ℕ) (positive : Bool)
      (c : Finset (ℕ × ℕ)) (β ζ : ℕ → ℝ) (Bβ Bζ : ℝ),
      a ≠ 0 → 0 ≤ R → 0 ≤ S → 0 < M → 0 < Z →
      (∀ n ∈ N, T ≤ (n : ℝ)) → (∀ n ∈ N, n ≤ F) →
      1 < x → η < εSupport → x ^ εSupport ≤ T →
      0 ≤ Bβ → 0 ≤ Bζ →
      (∀ n ∈ N, |β n| ≤ Bβ) → (∀ s ∈ Ioc 0 ⌊S⌋₊, |ζ s| ≤ Bζ) →
      wSeparatedCorrelationEnergy x N S
        (wGramPrefix N a x η R S M Z K b j cap positive) c K β ζ a ≤
        (Bβ * Bζ) ^ 2 * (2 ^ j 1 : ℕ) * Czero *
          (wGramResonanceScaleBoxCard K F j : ℝ) *
            wGramResonanceScaleEnvelope K F j ε +
        ∑ L ∈ (wGramLabels (wCoprimeFiber x N S
            (wGramPrefix N a x η R S M Z K b j cap positive) c)).filter
              (fun L => wGramNumerator K a L ≠ 0),
          |wGramWeight K β ζ L| *
            wGramFouvryCost κ Cnonzero a R S M Z K j cap L := by
  obtain ⟨Czero, Cnonzero, hCzero, hCnonzero, henergy⟩ :=
    wSeparatedCorrelationEnergy_resonance_local hε hκ
  refine ⟨Czero, Cnonzero, hCzero, hCnonzero, ?_⟩
  intro N F a x η R S M Z T εSupport K b j cap positive c β ζ Bβ Bζ
    ha hR hS hM hZ hNT hNF hx hη hSupport hBβ hBζ hβ hζ
  have hN : ∀ n ∈ N, 0 < n := by
    intro n hn
    have hp := Real.rpow_pos_of_pos (lt_trans zero_lt_one hx) εSupport
    have hnreal := hp.trans_le (hSupport.trans (hNT n hn))
    exact_mod_cast hnreal
  have hs := wGramResonanceBases_sum_le_scaleBox (a := a) (x := x) (η := η)
    hN hNF hR hS hM hZ K b j cap positive c hε.le
  apply (henergy N a x η R S M Z T εSupport K b j cap positive c β ζ Bβ Bζ
    ha hR hS hM hZ hNT hx hη hSupport hBβ hBζ hβ hζ).trans
  apply add_le_add _ le_rfl
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hs
    (show 0 ≤ (Bβ * Bζ) ^ 2 * (2 ^ j 1 : ℕ) * Czero by positivity)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySecondaryGcdEnergy

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem wSeparatedCorrelationEnergy_secondary_gcdMean
    {ε κ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) :
    ∃ Czero Cnonzero : ℝ, 0 < Czero ∧ 0 < Cnonzero ∧
    ∀ (N : Finset ℕ) (F : ℕ) (a : ℤ) (x η R S M Z T εSupport : ℝ)
      (K : WExtractedKey) (b : ℕ) (j cap : Fin 5 → ℕ) (positive : Bool)
      (c : Finset (ℕ × ℕ)) (β ζ : ℕ → ℝ) (Bβ Bζ : ℝ),
      a ≠ 0 → 0 ≤ R → 0 ≤ S → 0 < M → 0 < Z →
      (∀ n ∈ N, T ≤ (n : ℝ)) → (∀ n ∈ N, n ≤ F) →
      1 < x → η < εSupport → x ^ εSupport ≤ T →
      0 ≤ Bβ → 0 ≤ Bζ →
      (∀ n ∈ N, |β n| ≤ Bβ) → (∀ s ∈ Ioc 0 ⌊S⌋₊, |ζ s| ≤ Bζ) →
      wSeparatedCorrelationEnergy x N S
        (wGramPrefix N a x η R S M Z K b j cap positive) c K β ζ a ≤
        (Bβ * Bζ) ^ 2 * (2 ^ j 1 : ℕ) * Czero *
          (wGramResonanceScaleBoxCard K F j : ℝ) *
            wGramResonanceScaleEnvelope K F j ε +
        ((∑ v ∈ wGramSecondaryBases (wGramSecondaryLabels K a (wCoprimeFiber x N S
            (wGramPrefix N a x η R S M Z K b j cap positive) c)),
          |wGramWeight K β ζ (wGramSecondaryJoin v 0)| *
            wGramSecondaryGcdDyadicMean κ Cnonzero a R S K j cap v) +
        ∑ L ∈ (wGramLabels (wCoprimeFiber x N S
            (wGramPrefix N a x η R S M Z K b j cap positive) c)).filter
              (fun L => wGramNumerator K a L ≠ 0 ∧ ¬ wGramSecondaryResonant L),
          |wGramWeight K β ζ L| *
            wGramFouvryCost κ Cnonzero a R S M Z K j cap L) := by
  obtain ⟨Czero, Cnonzero, hCzero, hCnonzero, henergy⟩ :=
    wSeparatedCorrelationEnergy_resonance_scaleBox hε hκ
  refine ⟨Czero, Cnonzero, hCzero, hCnonzero, ?_⟩
  intro N F a x η R S M Z T εSupport K b j cap positive c β ζ Bβ Bζ
    ha hR hS hM hZ hNT hNF hx hη hSupport hBβ hBζ hβ hζ
  have hN : ∀ n ∈ N, 0 < n := by
    intro n hn
    have hp := Real.rpow_pos_of_pos (lt_trans zero_lt_one hx) εSupport
    exact_mod_cast hp.trans_le (hSupport.trans (hNT n hn))
  have he := henergy N F a x η R S M Z T εSupport K b j cap positive c β ζ Bβ Bζ
    ha hR hS hM hZ hNT hNF hx hη hSupport hBβ hBζ hβ hζ
  rw [sum_wGram_nonzero_split_secondary] at he
  apply he.trans
  apply add_le_add le_rfl
  apply add_le_add _ le_rfl
  exact wGramSecondaryLabels_weighted_cost_le_gcdMean hκ.le hCnonzero.le hN
    a x η R S M Z K b j cap positive c β ζ

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySecondaryScaleEnergy

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem wGramSecondaryBases_weighted_sum_le_scale {δ : ℝ} (hδ : 0 < δ) :
    ∃ Cτ : ℝ, 0 < Cτ ∧
    ∀ (ε C : ℝ) (N : Finset ℕ) (F : ℕ) (a : ℤ) (x η R S M Z : ℝ)
      (K : WExtractedKey) (b : ℕ) (j cap : Fin 5 → ℕ) (positive : Bool)
      (c : Finset (ℕ × ℕ)) (β ζ : ℕ → ℝ) (Bβ Bζ : ℝ),
      0 ≤ ε → 0 ≤ C → (∀ n ∈ N, 0 < n) → (∀ n ∈ N, n ≤ F) →
      0 ≤ R → 0 ≤ S → 0 < M → 0 < Z →
      0 ≤ Bβ → 0 ≤ Bζ →
      (∀ n ∈ N, |β n| ≤ Bβ) → (∀ s ∈ Ioc 0 ⌊S⌋₊, |ζ s| ≤ Bζ) →
      (∑ v ∈ wGramSecondaryBases (wGramSecondaryLabels K a (wCoprimeFiber x N S
          (wGramPrefix N a x η R S M Z K b j cap positive) c)),
        |wGramWeight K β ζ (wGramSecondaryJoin v 0)| *
          wGramSecondaryGcdDyadicMean ε C a R S K j cap v) ≤
        wGramSecondaryBaseCountBound K F j *
          ((Bβ * Bζ) ^ 2 * wGramSecondaryScaleEnvelope ε δ C Cτ a R S K F j cap) := by
  obtain ⟨Cτ, hCτ, hmean⟩ := wGramSecondaryBases_mean_le_scaleEnvelope hδ
  refine ⟨Cτ, hCτ, ?_⟩
  intro ε C N F a x η R S M Z K b j cap positive c β ζ Bβ Bζ
    hε hC hN hNF hR hS hM hZ hBβ hBζ hβ hζ
  let G := wGramSecondaryBases (wGramSecondaryLabels K a (wCoprimeFiber x N S
    (wGramPrefix N a x η R S M Z K b j cap positive) c))
  let E := (Bβ * Bζ) ^ 2 * wGramSecondaryScaleEnvelope ε δ C Cτ a R S K F j cap
  have hE : 0 ≤ E := mul_nonneg (sq_nonneg _)
    (wGramSecondaryScaleEnvelope_nonneg hC ε δ Cτ a R S K F j cap)
  have hw (v : WGramSecondaryBase) (hv : v ∈ G) :
      |wGramWeight K β ζ (wGramSecondaryJoin v 0)| ≤ (Bβ * Bζ) ^ 2 := by
    obtain ⟨L, hL, he⟩ := mem_image.mp hv
    rw [← he]
    exact wGramWeight_abs_le_of_support (L := L) hN hR hS hM hZ
      (wGramCoprimePrefix_subset N a x η R S M Z K b j cap positive c)
      β ζ hBβ hBζ hβ hζ (mem_filter.mp hL).1
  calc
    _ ≤ ∑ _v ∈ G, E := by
      apply sum_le_sum
      intro v hv
      exact mul_le_mul (hw v hv)
        (hmean ε C N F a x η R S M Z K b j cap positive c hε hC hN hNF hR hS hM hZ v hv)
        (wGramSecondaryGcdDyadicMean_nonneg hC ε a R S K j cap v) (sq_nonneg _)
    _ = (G.card : ℝ) * E := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (wGramSecondaryBases_card_le_ratio hN hNF hR hS hM hZ K b j cap positive c) hE

theorem wSeparatedCorrelationEnergy_secondary_paid {ε κ δ : ℝ}
    (hε : 0 < ε) (hκ : 0 < κ) (hδ : 0 < δ) :
    ∃ Czero Cnonzero Cτ : ℝ, 0 < Czero ∧ 0 < Cnonzero ∧ 0 < Cτ ∧
    ∀ (N : Finset ℕ) (F : ℕ) (a : ℤ) (x η R S M Z T εSupport : ℝ)
      (K : WExtractedKey) (b : ℕ) (j cap : Fin 5 → ℕ) (positive : Bool)
      (c : Finset (ℕ × ℕ)) (β ζ : ℕ → ℝ) (Bβ Bζ : ℝ),
      a ≠ 0 → 0 ≤ R → 0 ≤ S → 0 < M → 0 < Z →
      (∀ n ∈ N, T ≤ (n : ℝ)) → (∀ n ∈ N, n ≤ F) →
      1 < x → η < εSupport → x ^ εSupport ≤ T →
      0 ≤ Bβ → 0 ≤ Bζ →
      (∀ n ∈ N, |β n| ≤ Bβ) → (∀ s ∈ Ioc 0 ⌊S⌋₊, |ζ s| ≤ Bζ) →
      wSeparatedCorrelationEnergy x N S
        (wGramPrefix N a x η R S M Z K b j cap positive) c K β ζ a ≤
        (Bβ * Bζ) ^ 2 * (2 ^ j 1 : ℕ) * Czero *
          (wGramResonanceScaleBoxCard K F j : ℝ) *
            wGramResonanceScaleEnvelope K F j ε +
        (wGramSecondaryBaseCountBound K F j *
          ((Bβ * Bζ) ^ 2 *
            wGramSecondaryScaleEnvelope κ δ Cnonzero Cτ a R S K F j cap) +
        ∑ L ∈ (wGramLabels (wCoprimeFiber x N S
            (wGramPrefix N a x η R S M Z K b j cap positive) c)).filter
              (fun L => wGramNumerator K a L ≠ 0 ∧ ¬ wGramSecondaryResonant L),
          |wGramWeight K β ζ L| *
            wGramFouvryCost κ Cnonzero a R S M Z K j cap L) := by
  obtain ⟨Czero, Cnonzero, hCzero, hCnonzero, henergy⟩ :=
    wSeparatedCorrelationEnergy_secondary_gcdMean hε hκ
  obtain ⟨Cτ, hCτ, hsecondary⟩ := wGramSecondaryBases_weighted_sum_le_scale hδ
  refine ⟨Czero, Cnonzero, Cτ, hCzero, hCnonzero, hCτ, ?_⟩
  intro N F a x η R S M Z T εSupport K b j cap positive c β ζ Bβ Bζ
    ha hR hS hM hZ hNT hNF hx hη hSupport hBβ hBζ hβ hζ
  have hN : ∀ n ∈ N, 0 < n := by
    intro n hn
    have hp := Real.rpow_pos_of_pos (lt_trans zero_lt_one hx) εSupport
    exact_mod_cast hp.trans_le (hSupport.trans (hNT n hn))
  apply (henergy N F a x η R S M Z T εSupport K b j cap positive c β ζ Bβ Bζ
    ha hR hS hM hZ hNT hNF hx hη hSupport hBβ hBζ hβ hζ).trans
  apply add_le_add le_rfl
  apply add_le_add _ le_rfl
  exact hsecondary κ Cnonzero N F a x η R S M Z K b j cap positive c β ζ Bβ Bζ
    hκ.le hCnonzero.le hN hNF hR hS hM hZ hBβ hBζ hβ hζ

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryMainJointCarrier

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem wGramMainJointCarrier_frequency_data (i : ℕ) (positive : Bool) :
    ∀ h ∈ wGramResonanceScaleFrequencies i positive,
      h ≠ 0 ∧ h.natAbs ≤ 2 ^ (i + 1) := by
  intro h hh
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hh
  have hnpos : 0 < n := (by positivity : 0 < 2 ^ i).trans_le (mem_Ico.mp hn).1
  have hnhi := (mem_Ico.mp hn).2.le
  cases positive <;> simpa using And.intro hnpos.ne' hnhi

theorem wGramMainJointCarrier_scale_data
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    {F : ℕ} (hNF : ∀ n ∈ N, n ≤ F)
    {a : ℤ} {x η R S M Z : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hM : 0 < M) (hZ : 0 < Z) {K : WExtractedKey} {b : ℕ}
    {j cap : Fin 5 → ℕ} {positive : Bool} {c : Finset (ℕ × ℕ)}
    {L : WGramLabel}
    (hL : L ∈ wGramLabels (wCoprimeFiber x N S
      (wGramPrefix N a x η R S M Z K b j cap positive) c)) :
    L.1.2 ∈ wGramResonanceScaleInterval (j 2) ∧
    L.2.1.1 ∈ Ioc 0 (F / K.1.1) ∧ L.2.2.1 ∈ Ioc 0 (F / K.1.1) ∧
    L.2.1.2.1 ∈ wGramResonanceScaleInterval (j 4) ∧
    L.2.2.2.1 ∈ wGramResonanceScaleInterval (j 4) ∧
    L.2.1.2.2 ∈ wGramResonanceScaleFrequencies (j 0) positive ∧
    L.2.2.2.2 ∈ wGramResonanceScaleFrequencies (j 0) positive := by
  have hV := wGramCoprimePrefix_subset N a x η R S M Z K b j cap positive c
  obtain ⟨hf, _, _⟩ := wGramLabels_eligible hN (fun _ hq => (mem_Ioc.mp hq).1) hV hL
  obtain ⟨hsupp, _, _⟩ := wGramLabels_fixedSupport hN hR hS hM hZ hV hL
  have hm₁ : L.2.1.1 ∈ Ioc 0 (F / K.1.1) := by
    refine mem_Ioc.mpr ⟨hf.2.2.2.2.2.2.2.2.1, ?_⟩
    apply (Nat.le_div_iff_mul_le hf.1).mpr
    simpa only [mul_comm] using hNF _ hsupp.2.2.2.1
  have hm₂ := (wGramLabels_second_beta_le_upper hN hNF hR hS hM hZ hV hL).2
  obtain ⟨⟨t, u⟩, hp, rfl⟩ := mem_image.mp hL
  obtain ⟨ht, hu⟩ := mem_product.mp (mem_filter.mp hp).1
  exact ⟨wGramPrefix_coordinate_mem_scale hN ht 2, hm₁, hm₂,
    wGramPrefix_coordinate_mem_scale hN ht 4, wGramPrefix_coordinate_mem_scale hN hu 4,
    wGramPrefix_frequency_mem_scale hN ht, wGramPrefix_frequency_mem_scale hN hu⟩

theorem wGramMainJointCarrier_data
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    {F : ℕ} (hNF : ∀ n ∈ N, n ≤ F)
    {a : ℤ} {x η R S M Z T : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hM : 0 < M) (hZ : 0 < Z)
    (hNT : ∀ n ∈ N, T ≤ (n : ℝ)) (hgap : x ^ η < T)
    {K : WExtractedKey} {b : ℕ} {j cap : Fin 5 → ℕ}
    {positive : Bool} {c : Finset (ℕ × ℕ)} {L : WGramLabel}
    (hL : L ∈ wGramMainLabels K a (wCoprimeFiber x N S
      (wGramPrefix N a x η R S M Z K b j cap positive) c)) :
    mainRestrictedData K.1.2.1 a (2 ^ (j 2 + 1)) (F / K.1.1) (2 ^ (j 4 + 1))
      (wGramResonanceScaleFrequencies (j 0) positive) (wGramSecondaryBase L) := by
  obtain ⟨hL, hl, hmain⟩ := mem_filter.mp hL
  obtain ⟨hn, hm, hm', hs, hs', hh, hh'⟩ :=
    wGramMainJointCarrier_scale_data hN hNF hR hS hM hZ hL
  have hV := wGramCoprimePrefix_subset N a x η R S M Z K b j cap positive c
  obtain ⟨hf, hf', _⟩ := wGramLabels_eligible hN (fun _ hq => (mem_Ioc.mp hq).1) hV hL
  obtain ⟨hsup, hsup', _⟩ := wGramLabels_fixedSupport hN hR hS hM hZ hV hL
  have hinterval {i n : ℕ} (hn : n ∈ wGramResonanceScaleInterval i) :
      n ∈ Ioc 0 (2 ^ (i + 1)) :=
    mem_Ioc.mpr ⟨(by positivity : 0 < 2 ^ i).trans_le (mem_Ico.mp hn).1,
      (mem_Ico.mp hn).2.le⟩
  exact ⟨hinterval hn, hm, hm', hinterval hs, hinterval hs', hh, hh',
    wKSectionFixedSupport_resonance_difference_ne_zero hNT hgap hf hsup,
    wKSectionFixedSupport_resonance_difference_ne_zero hNT hgap hf' hsup', hmain, hl⟩

def wGramMainJointMean (δ Cτ Cjoint : ℝ) (a : ℤ) (K : WExtractedKey)
    (F : ℕ) (j : Fin 5 → ℕ) : ℝ :=
  let N := 2 ^ (j 2 + 1)
  let M := F / K.1.1
  let S := 2 ^ (j 4 + 1)
  let L := mainRestrictedMax a K.1.2.1 N M (2 ^ (j 0 + 1)) S
  (2 ^ (j 3 + 1) - 1 : ℕ) *
    (Real.sqrt ((N : ℝ) * M ^ 2 * S ^ 2 * (2 ^ j 0 : ℕ) ^ 2 * (Cτ * (L : ℝ) ^ δ)) *
      Real.sqrt (((N : ℝ) * M ^ 2 * (2 ^ j 0 : ℕ) ^ 2) *
        (Cjoint * S ^ 2 * (1 + Real.log S) * (L : ℝ) ^ δ)))

theorem wGramMainJointMean_nonneg (δ Cτ Cjoint : ℝ) (a : ℤ) (K : WExtractedKey)
    (F : ℕ) (j : Fin 5 → ℕ) :
    0 ≤ wGramMainJointMean δ Cτ Cjoint a K F j := by
  unfold wGramMainJointMean
  positivity

set_option maxHeartbeats 800000 in

theorem wGramMainJointCarrier_sqrt_sum {δ : ℝ} (hδ : 0 < δ) :
    ∃ Cτ Cjoint : ℝ, 0 < Cτ ∧ 0 < Cjoint ∧
    ∀ (N : Finset ℕ) (F : ℕ) (a : ℤ) (x η R S M Z T : ℝ)
      (K : WExtractedKey) (b : ℕ) (j cap : Fin 5 → ℕ) (positive : Bool)
      (c : Finset (ℕ × ℕ)),
      a ≠ 0 → (∀ n ∈ N, 0 < n) → (∀ n ∈ N, n ≤ F) →
      0 ≤ R → 0 ≤ S → 0 < M → 0 < Z →
      (∀ n ∈ N, T ≤ (n : ℝ)) → x ^ η < T →
      (∑ L ∈ wGramMainLabels K a (wCoprimeFiber x N S
        (wGramPrefix N a x η R S M Z K b j cap positive) c),
        Real.sqrt ((wGramModulus L).gcd (wGramNumerator K a L).natAbs : ℝ)) ≤
          wGramMainJointMean δ Cτ Cjoint a K F j := by
  obtain ⟨Cτ, Cjoint, hCτ, hCjoint, hmean⟩ := mainRestricted_sqrt_gcd_sum hδ
  refine ⟨Cτ, Cjoint, hCτ, hCjoint, ?_⟩
  intro N F a x η R S M Z T K b j cap positive c ha hN hNF hR hS hM hZ hNT hgap
  let G := wGramMainLabels K a (wCoprimeFiber x N S
    (wGramPrefix N a x η R S M Z K b j cap positive) c)
  let H := wGramResonanceScaleFrequencies (j 0) positive
  have hdata (v : WGramSecondaryBase) (hv : v ∈ wGramSecondaryBases G) :
      mainRestrictedData K.1.2.1 a (2 ^ (j 2 + 1)) (F / K.1.1) (2 ^ (j 4 + 1)) H v := by
    obtain ⟨L, hL, rfl⟩ := mem_image.mp hv
    exact wGramMainJointCarrier_data hN hNF hR hS hM hZ hNT hgap hL
  have hrsub (v : WGramSecondaryBase) :
      wGramSecondaryFiber G v ⊆ Ioc 0 (2 ^ (j 3 + 1) - 1) := by
    intro r hr
    have hr' := mem_Ioc.mp (wGramLabels_r_mem_dyadic hN
      (mem_filter.mp (mem_wGramSecondaryFiber.mp hr)).1)
    exact mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) hr'.1, hr'.2⟩
  have hb := hmean K.1.2.1 (2 ^ (j 2 + 1)) (F / K.1.1) (2 ^ (j 0 + 1))
    (2 ^ (j 4 + 1)) (2 ^ (j 3 + 1) - 1) a H (wGramSecondaryBases G)
    ha (by positivity) (wGramMainJointCarrier_frequency_data (j 0) positive) hdata
  have hc : (H.card : ℝ) ≤ (2 ^ j 0 : ℕ) := by
    exact_mod_cast wGramResonanceScaleFrequencies_card_le (j 0) positive
  have hlog : 0 ≤ 1 + Real.log (2 ^ (j 4 + 1) : ℕ) := by
    have := Real.log_nonneg
      (by exact_mod_cast (show 1 ≤ (2 : ℕ) ^ (j 4 + 1) by
          have : 0 < (2 : ℕ) ^ (j 4 + 1) := by positivity
          omega) :
        (1 : ℝ) ≤ (2 ^ (j 4 + 1) : ℕ))
    linarith
  calc
    _ = ∑ v ∈ wGramSecondaryBases G, ∑ r ∈ wGramSecondaryFiber G v,
        Real.sqrt ((wGramModulus (wGramSecondaryJoin v r)).gcd
          (wGramNumerator K a (wGramSecondaryJoin v r)).natAbs : ℝ) :=
      sum_wGramSecondaryFiber G (fun L =>
        Real.sqrt ((wGramModulus L).gcd (wGramNumerator K a L).natAbs : ℝ))
    _ ≤ ∑ v ∈ wGramSecondaryBases G, ∑ r ∈ Ioc 0 (2 ^ (j 3 + 1) - 1),
        Real.sqrt ((wGramModulus (wGramSecondaryJoin v r)).gcd
          (wGramNumerator K a (wGramSecondaryJoin v r)).natAbs : ℝ) :=
      sum_le_sum (fun v _ => sum_le_sum_of_subset_of_nonneg (hrsub v)
        (fun _ _ _ => Real.sqrt_nonneg _))
    _ ≤ _ := by
      apply hb.trans
      dsimp only [wGramMainJointMean]
      have hc2 : (H.card : ℝ) ^ 2 ≤ ((2 ^ j 0 : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg H.card) hc 2
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply mul_le_mul _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      · apply Real.sqrt_le_sqrt
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hc2 (by positivity)) (by positivity)
      · apply Real.sqrt_le_sqrt
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hc2 (by positivity)) (by positivity)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectMainCost

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def wGramDirectMainCostFactor (κ C : ℝ) (a : ℤ) (R S : ℝ)
    (K : WExtractedKey) (j cap : Fin 5 → ℕ) : ℝ :=
  C * (a.natAbs.divisors.card : ℝ) *
    ((K.D' : ℝ) + ((wKSectionGridUpper R S K j cap + 1 : ℕ) : ℝ) /
      (2 ^ j 2 * 2 ^ j 3 * 2 ^ j 4 * 2 ^ j 4 : ℕ)) *
    (2 ^ (j 2 + 1) * (2 ^ (j 3 + 1) - 1) *
      2 ^ (j 4 + 1) * 2 ^ (j 4 + 1) : ℕ) ^ (1 / 2 + κ : ℝ)

theorem wGramDirectMainCostFactor_nonneg {C : ℝ} (hC : 0 ≤ C)
    (κ : ℝ) (a : ℤ) (R S : ℝ) (K : WExtractedKey) (j cap : Fin 5 → ℕ) :
    0 ≤ wGramDirectMainCostFactor κ C a R S K j cap := by
  unfold wGramDirectMainCostFactor
  positivity

theorem wGramDirectMain_cost_le
    {κ C : ℝ} (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    {F : ℕ} (hNF : ∀ n ∈ N, n ≤ F)
    {a : ℤ} {x η R S M Z : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hM : 0 < M) (hZ : 0 < Z) {K : WExtractedKey} {b : ℕ}
    {j cap : Fin 5 → ℕ} {positive : Bool} {c : Finset (ℕ × ℕ)}
    {L : WGramLabel}
    (hL : L ∈ wGramLabels (wCoprimeFiber x N S
      (wGramPrefix N a x η R S M Z K b j cap positive) c)) :
    wGramFouvryCost κ C a R S M Z K j cap L ≤
      wGramDirectMainCostFactor κ C a R S K j cap *
        Real.sqrt ((wGramModulus L).gcd (wGramNumerator K a L).natAbs : ℝ) := by
  obtain ⟨hn, _, _, hs, hs', _, _⟩ :=
    wGramMainJointCarrier_scale_data hN hNF hR hS hM hZ hL
  have hr := mem_Ioc.mp (wGramLabels_r_mem_dyadic hN hL)
  have hrlo : 2 ^ j 3 ≤ L.1.1 := by
    have : 0 < (2 : ℕ) ^ j 3 := by positivity
    omega
  have hqlo : (2 ^ j 2 * 2 ^ j 3 * 2 ^ j 4 * 2 ^ j 4 : ℕ) ≤
      wGramModulus L :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (mem_Ico.mp hn).1 hrlo)
      (mem_Ico.mp hs).1) (mem_Ico.mp hs').1
  have hqhi : wGramModulus L ≤
      2 ^ (j 2 + 1) * (2 ^ (j 3 + 1) - 1) * 2 ^ (j 4 + 1) * 2 ^ (j 4 + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (mem_Ico.mp hn).2.le hr.2)
      (mem_Ico.mp hs).2.le) (mem_Ico.mp hs').2.le
  have hspan : (wGramSpan R S M Z K j cap L : ℝ) ≤
      (wKSectionGridUpper R S K j cap + 1 : ℕ) := by
    exact_mod_cast Nat.add_le_add_right (Nat.sub_le _ _) 1
  have hd := div_le_div₀ (by positivity) hspan
    (show (0 : ℝ) < (2 ^ j 2 * 2 ^ j 3 * 2 ^ j 4 * 2 ^ j 4 : ℕ) by positivity)
    (show ((2 ^ j 2 * 2 ^ j 3 * 2 ^ j 4 * 2 ^ j 4 : ℕ) : ℝ) ≤
      wGramModulus L by exact_mod_cast hqlo)
  have he := Real.rpow_le_rpow (Nat.cast_nonneg (wGramModulus L))
    (show (wGramModulus L : ℝ) ≤
      (2 ^ (j 2 + 1) * (2 ^ (j 3 + 1) - 1) *
        2 ^ (j 4 + 1) * 2 ^ (j 4 + 1) : ℕ) by exact_mod_cast hqhi)
    (by linarith : 0 ≤ 1 / 2 + κ)
  unfold wGramFouvryCost wGramDirectMainCostFactor
  calc
    _ = (C * (a.natAbs.divisors.card : ℝ) *
        ((K.D' : ℝ) + (wGramSpan R S M Z K j cap L : ℝ) / (wGramModulus L : ℝ)) *
        (wGramModulus L : ℝ) ^ (1 / 2 + κ : ℝ)) *
        Real.sqrt ((wGramModulus L).gcd (wGramNumerator K a L).natAbs : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hd) (by positivity))
        he (by positivity) (by positivity)) (Real.sqrt_nonneg _)

theorem wGramDirectMain_weighted_cost_sum {δ : ℝ} (hδ : 0 < δ) :
    ∃ Cτ Cjoint : ℝ, 0 < Cτ ∧ 0 < Cjoint ∧
    ∀ (κ C : ℝ) (N : Finset ℕ) (F : ℕ) (a : ℤ) (x η R S M Z T : ℝ)
      (K : WExtractedKey) (b : ℕ) (j cap : Fin 5 → ℕ) (positive : Bool)
      (c : Finset (ℕ × ℕ)) (β ζ : ℕ → ℝ) (Bβ Bζ : ℝ),
      0 ≤ κ → 0 ≤ C → a ≠ 0 → (∀ n ∈ N, 0 < n) → (∀ n ∈ N, n ≤ F) →
      0 ≤ R → 0 ≤ S → 0 < M → 0 < Z →
      (∀ n ∈ N, T ≤ (n : ℝ)) → x ^ η < T →
      0 ≤ Bβ → 0 ≤ Bζ →
      (∀ n ∈ N, |β n| ≤ Bβ) → (∀ s ∈ Ioc 0 ⌊S⌋₊, |ζ s| ≤ Bζ) →
      (∑ L ∈ wGramMainLabels K a (wCoprimeFiber x N S
        (wGramPrefix N a x η R S M Z K b j cap positive) c),
        |wGramWeight K β ζ L| * wGramFouvryCost κ C a R S M Z K j cap L) ≤
          ((Bβ * Bζ) ^ 2 * wGramDirectMainCostFactor κ C a R S K j cap) *
            wGramMainJointMean δ Cτ Cjoint a K F j := by
  obtain ⟨Cτ, Cjoint, hCτ, hCjoint, hmean⟩ := wGramMainJointCarrier_sqrt_sum hδ
  refine ⟨Cτ, Cjoint, hCτ, hCjoint, ?_⟩
  intro κ C N F a x η R S M Z T K b j cap positive c β ζ Bβ Bζ
    hκ hC ha hN hNF hR hS hM hZ hNT hgap hBβ hBζ hβ hζ
  let G := wGramMainLabels K a (wCoprimeFiber x N S
    (wGramPrefix N a x η R S M Z K b j cap positive) c)
  let A := (Bβ * Bζ) ^ 2 * wGramDirectMainCostFactor κ C a R S K j cap
  have hA : 0 ≤ A := mul_nonneg (sq_nonneg _)
    (wGramDirectMainCostFactor_nonneg hC κ a R S K j cap)
  calc
    _ ≤ ∑ L ∈ G, A *
        Real.sqrt ((wGramModulus L).gcd (wGramNumerator K a L).natAbs : ℝ) := by
      apply sum_le_sum
      intro L hL
      have hlabel := (mem_filter.mp hL).1
      have hw := wGramWeight_abs_le_of_support hN hR hS hM hZ
        (wGramCoprimePrefix_subset N a x η R S M Z K b j cap positive c)
        β ζ hBβ hBζ hβ hζ hlabel
      have hc := wGramDirectMain_cost_le hκ hC hN hNF hR hS hM hZ hlabel
      simpa only [A, mul_assoc] using mul_le_mul hw hc
        (wGramFouvryCost_nonneg hC κ a R S M Z K j cap L) (sq_nonneg _)
    _ = A * ∑ L ∈ G,
        Real.sqrt ((wGramModulus L).gcd (wGramNumerator K a L).natAbs : ℝ) :=
      (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hmean N F a x η R S M Z T K b j cap positive c
        ha hN hNF hR hS hM hZ hNT hgap) hA

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectMainEnergy

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem wSeparatedCorrelationEnergy_direct_main_paid
    {ε κ δ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hδ : 0 < δ) :
    ∃ Czero Cnonzero Csecondary Cτ Cjoint : ℝ,
      0 < Czero ∧ 0 < Cnonzero ∧ 0 < Csecondary ∧ 0 < Cτ ∧ 0 < Cjoint ∧
    ∀ (N : Finset ℕ) (F : ℕ) (a : ℤ) (x η R S M Z T εSupport : ℝ)
      (K : WExtractedKey) (b : ℕ) (j cap : Fin 5 → ℕ) (positive : Bool)
      (c : Finset (ℕ × ℕ)) (β ζ : ℕ → ℝ) (Bβ Bζ : ℝ),
      a ≠ 0 → 0 ≤ R → 0 ≤ S → 0 < M → 0 < Z →
      (∀ n ∈ N, T ≤ (n : ℝ)) → (∀ n ∈ N, n ≤ F) →
      1 < x → η < εSupport → x ^ εSupport ≤ T →
      0 ≤ Bβ → 0 ≤ Bζ →
      (∀ n ∈ N, |β n| ≤ Bβ) → (∀ s ∈ Ioc 0 ⌊S⌋₊, |ζ s| ≤ Bζ) →
      wSeparatedCorrelationEnergy x N S
        (wGramPrefix N a x η R S M Z K b j cap positive) c K β ζ a ≤
        (Bβ * Bζ) ^ 2 * (2 ^ j 1 : ℕ) * Czero *
          (wGramResonanceScaleBoxCard K F j : ℝ) *
            wGramResonanceScaleEnvelope K F j ε +
        (wGramSecondaryBaseCountBound K F j *
          ((Bβ * Bζ) ^ 2 *
            wGramSecondaryScaleEnvelope κ δ Cnonzero Csecondary a R S K F j cap) +
        ((Bβ * Bζ) ^ 2 * wGramDirectMainCostFactor κ Cnonzero a R S K j cap) *
          wGramMainJointMean δ Cτ Cjoint a K F j) := by
  obtain ⟨Czero, Cnonzero, Csecondary, hCzero, hCnonzero, hCsecondary, henergy⟩ :=
    wSeparatedCorrelationEnergy_secondary_paid hε hκ hδ
  obtain ⟨Cτ, Cjoint, hCτ, hCjoint, hmain⟩ := wGramDirectMain_weighted_cost_sum hδ
  refine ⟨Czero, Cnonzero, Csecondary, Cτ, Cjoint,
    hCzero, hCnonzero, hCsecondary, hCτ, hCjoint, ?_⟩
  intro N F a x η R S M Z T εSupport K b j cap positive c β ζ Bβ Bζ
    ha hR hS hM hZ hNT hNF hx hη hSupport hBβ hBζ hβ hζ
  have hN : ∀ n ∈ N, 0 < n := by
    intro n hn
    have hp := Real.rpow_pos_of_pos (lt_trans zero_lt_one hx) εSupport
    exact_mod_cast hp.trans_le (hSupport.trans (hNT n hn))
  have hgap : x ^ η < T := (Real.rpow_lt_rpow_of_exponent_lt hx hη).trans_le hSupport
  apply (henergy N F a x η R S M Z T εSupport K b j cap positive c β ζ Bβ Bζ
    ha hR hS hM hZ hNT hNF hx hη hSupport hBβ hBζ hβ hζ).trans
  apply add_le_add le_rfl
  apply add_le_add le_rfl
  exact hmain κ Cnonzero N F a x η R S M Z T K b j cap positive c β ζ Bβ Bζ
    hκ.le hCnonzero.le ha hN hNF hR hS hM hZ hNT hgap hBβ hBζ hβ hζ

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectMainSubpowerEnergy

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def wGramDirectMainSubpowerFactor (κ δ C Ca : ℝ) (a : ℤ) (R S : ℝ)
    (K : WExtractedKey) (j cap : Fin 5 → ℕ) : ℝ :=
  C * (Ca * (a.natAbs : ℝ) ^ δ) *
    ((K.D' : ℝ) + ((wKSectionGridUpper R S K j cap + 1 : ℕ) : ℝ) /
      (2 ^ j 2 * 2 ^ j 3 * 2 ^ j 4 * 2 ^ j 4 : ℕ)) *
    (2 ^ (j 2 + 1) * (2 ^ (j 3 + 1) - 1) *
      2 ^ (j 4 + 1) * 2 ^ (j 4 + 1) : ℕ) ^ (1 / 2 + κ : ℝ)

theorem wGramDirectMainCostFactor_le_subpower {δ : ℝ} (hδ : 0 < δ) :
    ∃ Ca : ℝ, 0 < Ca ∧ ∀ (κ C : ℝ) (a : ℤ) (R S : ℝ)
      (K : WExtractedKey) (j cap : Fin 5 → ℕ), 0 ≤ C → a ≠ 0 →
      wGramDirectMainCostFactor κ C a R S K j cap ≤
        wGramDirectMainSubpowerFactor κ δ C Ca a R S K j cap := by
  obtain ⟨Ca, hCa, htau⟩ := fouvryTau_le_const_rpow (k := 2) (by decide) hδ
  refine ⟨Ca, hCa, ?_⟩
  intro κ C a R S K j cap hC ha
  have ht : (a.natAbs.divisors.card : ℝ) ≤ Ca * (a.natAbs : ℝ) ^ δ := by
    simpa only [fouvryTau_two] using htau a.natAbs
      (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ha))
  unfold wGramDirectMainCostFactor wGramDirectMainSubpowerFactor
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hC) (by positivity))
    (by positivity)

theorem wSeparatedCorrelationEnergy_direct_main_subpower
    {ε κ δ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hδ : 0 < δ) :
    ∃ Czero Cnonzero Csecondary Cτ Cjoint Ca : ℝ,
      0 < Czero ∧ 0 < Cnonzero ∧ 0 < Csecondary ∧ 0 < Cτ ∧ 0 < Cjoint ∧ 0 < Ca ∧
    ∀ (N : Finset ℕ) (F : ℕ) (a : ℤ) (x η R S M Z T εSupport : ℝ)
      (K : WExtractedKey) (b : ℕ) (j cap : Fin 5 → ℕ) (positive : Bool)
      (c : Finset (ℕ × ℕ)) (β ζ : ℕ → ℝ) (Bβ Bζ : ℝ),
      a ≠ 0 → 0 ≤ R → 0 ≤ S → 0 < M → 0 < Z →
      (∀ n ∈ N, T ≤ (n : ℝ)) → (∀ n ∈ N, n ≤ F) →
      1 < x → η < εSupport → x ^ εSupport ≤ T →
      0 ≤ Bβ → 0 ≤ Bζ →
      (∀ n ∈ N, |β n| ≤ Bβ) → (∀ s ∈ Ioc 0 ⌊S⌋₊, |ζ s| ≤ Bζ) →
      wSeparatedCorrelationEnergy x N S
        (wGramPrefix N a x η R S M Z K b j cap positive) c K β ζ a ≤
        (Bβ * Bζ) ^ 2 * (2 ^ j 1 : ℕ) * Czero *
          (wGramResonanceScaleBoxCard K F j : ℝ) *
            wGramResonanceScaleEnvelope K F j ε +
        (wGramSecondaryBaseCountBound K F j *
          ((Bβ * Bζ) ^ 2 *
            wGramSecondaryScaleEnvelope κ δ Cnonzero Csecondary a R S K F j cap) +
        ((Bβ * Bζ) ^ 2 * wGramDirectMainSubpowerFactor κ δ Cnonzero Ca a R S K j cap) *
          wGramMainJointMean δ Cτ Cjoint a K F j) := by
  obtain ⟨Czero, Cnonzero, Csecondary, Cτ, Cjoint,
    hCzero, hCnonzero, hCsecondary, hCτ, hCjoint, henergy⟩ :=
      wSeparatedCorrelationEnergy_direct_main_paid hε hκ hδ
  obtain ⟨Ca, hCa, hfactor⟩ := wGramDirectMainCostFactor_le_subpower hδ
  refine ⟨Czero, Cnonzero, Csecondary, Cτ, Cjoint, Ca,
    hCzero, hCnonzero, hCsecondary, hCτ, hCjoint, hCa, ?_⟩
  intro N F a x η R S M Z T εSupport K b j cap positive c β ζ Bβ Bζ
    ha hR hS hM hZ hNT hNF hx hη hSupport hBβ hBζ hβ hζ
  apply (henergy N F a x η R S M Z T εSupport K b j cap positive c β ζ Bβ Bζ
    ha hR hS hM hZ hNT hNF hx hη hSupport hBβ hBζ hβ hζ).trans
  apply add_le_add le_rfl
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (hfactor κ Cnonzero a R S K j cap hCnonzero.le ha) (sq_nonneg _))
    (wGramMainJointMean_nonneg δ Cτ Cjoint a K F j)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectCoefficientsSupport

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem direct_coefficient_support
    {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    {a : ℤ} {P : WOriginalTuple → Prop} {R S ξ : ℝ} {b : ℕ}
    {K : WExtractedKey} {t : WExtractedTuple × ℤ}
    (ht : t ∈ wExtractedKeyFiber H N Q a P R S ξ b K) :
    K.2 * (wCorrelationOuter t).2.1 ∈ Ioc 0 ⌊R⌋₊ ∧
    K.1.2.2.1 * K.1.2.2.2.1 * (wCorrelationOuter t).1 ∈ Q ∧
    K.1.1 * K.1.2.1 * (wCorrelationOuter t).2.2 ∈ N ∧
    (K.1.2.2.1 * K.1.2.2.2.2 / K.2) * t.1.1.2.2 ∈ Ioc 0 ⌊S⌋₊ ∧
    K.1.1 * (wGCDTuple (wExtractedOriginal t.1)).n₂ ∈ N := by
  have hz := (mem_wExtractedFrequencies_iff.mp
    (mem_filter.mp (mem_wExtractedKeyFiber_iff.mp ht).1).1).1
  have hv := (wExtractedOriginal_valid hN hQ hz).1
  obtain ⟨hD, hD', hr, hs, hRb, hSb, hq, hn₁, hn₂, _⟩ :=
    mem_wFactorExtractionTuples_iff.mp hz
  have hk := (wExtractedKeyFiber_spec ht).1
  have hd := congrArg (fun v : ℕ × ℕ × ℕ × ℕ × ℕ => v.1) hk
  have hd₁ := congrArg (fun v : ℕ × ℕ × ℕ × ℕ × ℕ => v.2.1) hk
  have hδ := congrArg (fun v : ℕ × ℕ × ℕ × ℕ × ℕ => v.2.2.1) hk
  have hδ₁ := congrArg (fun v : ℕ × ℕ × ℕ × ℕ × ℕ => v.2.2.2.1) hk
  change (wGCDTuple (wExtractedOriginal t.1)).d = K.1.1 at hd
  change (wGCDTuple (wExtractedOriginal t.1)).d₁ = K.1.2.1 at hd₁
  change (wGCDTuple (wExtractedOriginal t.1)).δ = K.1.2.2.1 at hδ
  change (wGCDTuple (wExtractedOriginal t.1)).δ₁ = K.1.2.2.2.1 at hδ₁
  have eqQ := hv.q_eq
  have eqN₁ := hv.N₁_eq
  have eqN₂ := hv.N₂_eq
  rw [hd, hd₁] at eqN₁
  rw [hd] at eqN₂
  rw [hδ, hδ₁] at eqQ
  dsimp only [wCorrelationOuter]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← (wExtractedKeyFiber_spec ht).2.1]
    exact mem_Ioc.mpr ⟨Nat.mul_pos (mem_Ioc.mp hD).1 (mem_Ioc.mp hr).1, hRb⟩
  · rw [← eqQ]
    exact (mem_filter.mp hq).1
  · rw [← eqN₁]
    exact hn₁
  · rw [← (wExtractedKeyFiber_spec ht).2.2.2.2]
    exact mem_Ioc.mpr ⟨Nat.mul_pos (mem_Ioc.mp hD').1 (mem_Ioc.mp hs).1, hSb⟩
  · rw [← eqN₂]
    exact hn₂

theorem direct_outer_n_le
    {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    {a : ℤ} {P : WOriginalTuple → Prop} {R S ξ T : ℝ} {b : ℕ}
    {K : WExtractedKey} {t : WExtractedTuple × ℤ}
    (ht : t ∈ wExtractedKeyFiber H N Q a P R S ξ b K)
    (hNT : ∀ n ∈ N, (n : ℝ) ≤ 2 * T) :
    0 < (wCorrelationOuter t).2.2 ∧ ((wCorrelationOuter t).2.2 : ℝ) ≤ 2 * T := by
  have hz := (mem_wExtractedFrequencies_iff.mp
    (mem_filter.mp (mem_wExtractedKeyFiber_iff.mp ht).1).1).1
  have hv := (wExtractedOriginal_valid hN hQ hz).1
  have hm := mem_wFactorExtractionTuples_iff.mp hz
  have hnmem : (wExtractedOriginal t.1).2.1 ∈ N := hm.2.2.2.2.2.2.2.1
  have hd : (wGCDTuple (wExtractedOriginal t.1)).n₁ ∣
      (wExtractedOriginal t.1).2.1 := by
    rw [hv.N₁_eq]
    exact dvd_mul_left _ _
  refine ⟨hv.n₁_pos, ?_⟩
  exact (show ((wCorrelationOuter t).2.2 : ℝ) ≤ (wExtractedOriginal t.1).2.1 by
    exact_mod_cast Nat.le_of_dvd (hN _ hnmem) hd).trans (hNT _ hnmem)

theorem direct_actual_weights (k j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ), 1 ≤ X →
      ∀ (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ) (a : ℤ)
        (P : WOriginalTuple → Prop) (R S ξ : ℝ) (b : ℕ) (K : WExtractedKey)
        (β γ ζ : ℕ → ℝ),
      (∀ n ∈ N, 0 < n) → (∀ q ∈ Q, 0 < q) →
      (∀ n ∈ N, (n : ℝ) ≤ X) → (∀ q ∈ Q, (q : ℝ) ≤ X) →
      0 ≤ R → 0 ≤ S → R ≤ X → S ≤ X →
      (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ n, |γ n| ≤ (fouvryTau j n : ℝ)) →
      (∀ n, |ζ n| ≤ (fouvryTau j n : ℝ)) →
      ∀ t ∈ wExtractedKeyFiber H N Q a P R S ξ b K,
        |wCorrelationInnerWeight K (betaClean β a) ζ t| ≤ (C * X ^ δ) ^ 2 ∧
        |wCorrelationOuterWeight K (betaClean β a)
          (factorConvolution γ (betaLowOmega ζ ξ)) γ (wCorrelationOuter t)| ≤
            (C * X ^ δ) ^ 3 := by
  obtain ⟨C, hC, henv⟩ := direct_fixedOrder_envelopes k j hδ
  refine ⟨C, hC, ?_⟩
  intro X hX H N Q a P R S ξ b K β γ ζ hN hQ hNX hQX hR hS hRX hSX hβ hγ hζ t ht
  obtain ⟨hb, hg, hz, hc⟩ := henv X hX N β γ ζ a ξ hNX hβ hγ hζ
  obtain ⟨hr, hq, hn, hs, hn'⟩ := direct_coefficient_support hN hQ ht
  have hrf : ((K.2 * (wCorrelationOuter t).2.1 : ℕ) : ℝ) ≤ X :=
    (show ((K.2 * (wCorrelationOuter t).2.1 : ℕ) : ℝ) ≤ ⌊R⌋₊ by
      exact_mod_cast (mem_Ioc.mp hr).2).trans ((Nat.floor_le hR).trans hRX)
  have hsf : (((K.1.2.2.1 * K.1.2.2.2.2 / K.2) * t.1.1.2.2 : ℕ) : ℝ) ≤ X :=
    (show (((K.1.2.2.1 * K.1.2.2.2.2 / K.2) * t.1.1.2.2 : ℕ) : ℝ) ≤ ⌊S⌋₊ by
      exact_mod_cast (mem_Ioc.mp hs).2).trans ((Nat.floor_le hS).trans hSX)
  have hE : 0 ≤ C * X ^ δ := by positivity
  constructor
  · dsimp only [wCorrelationInnerWeight]
    rw [abs_mul, pow_two]
    exact mul_le_mul (hz _ hsf) (hb _ hn') (abs_nonneg _) hE
  · dsimp only [wCorrelationOuterWeight]
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (C * X ^ δ) * (C * X ^ δ) * (C * X ^ δ) :=
        mul_le_mul (mul_le_mul (hg _ hrf) (hc _ (hQX _ hq)) (abs_nonneg _) hE)
          (hb _ hn) (abs_nonneg _) (mul_nonneg hE hE)
      _ = _ := by ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectOuterMass

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem direct_outer_image_card
    {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    {a : ℤ} {x η R S T : ℝ} {b : ℕ} {K : WExtractedKey}
    {j : Fin 5 → ℕ} {positive : Bool} {U : Finset (WExtractedTuple × ℤ)}
    (hU : U ⊆ wAnalyticDyadicBlock
      (wExtractedKeyFiber H N Q a (c2FiveSmallMask x η)
        R S (highOmegaCutoff x) b K) j positive)
    (hT : 0 ≤ T) (hNT : ∀ n ∈ N, (n : ℝ) ≤ 2 * T)
    (c : Finset (ℕ × ℕ)) :
    (((wCoprimeFiber x N S U c).image wCorrelationOuter).card : ℝ) ≤
      8 * (2 : ℝ) ^ j 1 * (2 : ℝ) ^ j 3 * T := by
  let O := (Ioc 0 (2 * 2 ^ j 1)) ×ˢ
    ((Ioc 0 (2 * 2 ^ j 3)) ×ˢ (Ioc 0 ⌊2 * T⌋₊))
  have hsub : (wCoprimeFiber x N S U c).image wCorrelationOuter ⊆ O := by
    intro o ho
    obtain ⟨t, ht, rfl⟩ := mem_image.mp ho
    have hblock := hU (mem_filter.mp ht).1
    have hkey := (mem_filter.mp hblock).1
    have hk := wAnalyticDyadicBlock_bounds hN hQ hblock 1
    have hr := wAnalyticDyadicBlock_bounds hN hQ hblock 3
    have hp := wExtractedKeyFiber_positive hN hQ hkey
    have hn := direct_outer_n_le hN hQ hkey hNT
    have hk' : (wCorrelationOuter t).1 ≤ 2 * 2 ^ j 1 := by
      exact_mod_cast hk.2.le
    have hr' : (wCorrelationOuter t).2.1 ≤ 2 * 2 ^ j 3 := by
      exact_mod_cast hr.2.le
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨hp.2.2.2.2.1, hk'⟩,
      mem_product.mpr ⟨mem_Ioc.mpr ⟨hp.2.2.2.2.2.2.1, hr'⟩,
        mem_Ioc.mpr ⟨hn.1, Nat.le_floor hn.2⟩⟩⟩
  have hcard : (((wCoprimeFiber x N S U c).image wCorrelationOuter).card : ℝ) ≤
      (O.card : ℝ) := by exact_mod_cast card_le_card hsub
  have hO : (O.card : ℝ) =
      (2 * (2 : ℝ) ^ j 1) * ((2 * (2 : ℝ) ^ j 3) * (⌊2 * T⌋₊ : ℝ)) := by
    simp [O, card_product, Nat.card_Ioc, Nat.cast_mul, Nat.cast_pow]
  rw [hO] at hcard
  calc
    _ ≤ _ := hcard
    _ ≤ (2 * (2 : ℝ) ^ j 1) * ((2 * (2 : ℝ) ^ j 3) * (2 * T)) := by
      gcongr
      exact Nat.floor_le (by positivity)
    _ = _ := by ring

theorem direct_outerMass_fixedOrder (k m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ), 1 ≤ X →
      ∀ (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ) (a : ℤ)
        (x η R S T : ℝ) (b : ℕ) (K : WExtractedKey)
        (j : Fin 5 → ℕ) (positive : Bool) (U : Finset (WExtractedTuple × ℤ))
        (c : Finset (ℕ × ℕ)) (β γ ζ : ℕ → ℝ),
      (∀ n ∈ N, 0 < n) → (∀ q ∈ Q, 0 < q) →
      (∀ n ∈ N, (n : ℝ) ≤ X) → (∀ q ∈ Q, (q : ℝ) ≤ X) →
      0 ≤ R → 0 ≤ S → R ≤ X → S ≤ X →
      0 ≤ T → (∀ n ∈ N, (n : ℝ) ≤ 2 * T) →
      (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ n, |γ n| ≤ (fouvryTau m n : ℝ)) →
      (∀ n, |ζ n| ≤ (fouvryTau m n : ℝ)) →
      U ⊆ wAnalyticDyadicBlock
        (wExtractedKeyFiber H N Q a (c2FiveSmallMask x η)
          R S (highOmegaCutoff x) b K) j positive →
      wCorrelationOuterMass x N S U c K (betaClean β a)
        (factorConvolution γ (betaLowOmega ζ (highOmegaCutoff x))) γ ≤
          (C * X ^ δ) ^ 6 * (8 * (2 : ℝ) ^ j 1 * (2 : ℝ) ^ j 3 * T) := by
  obtain ⟨C, hC, hw⟩ := direct_actual_weights k m hδ
  refine ⟨C, hC, ?_⟩
  intro X hX H N Q a x η R S T b K j positive U c β γ ζ
    hN hQ hNX hQX hR hS hRX hSX hT hNT hβ hγ hζ hU
  have hweight : ∀ o ∈ (wCoprimeFiber x N S U c).image wCorrelationOuter,
      wCorrelationOuterWeight K (betaClean β a)
        (factorConvolution γ (betaLowOmega ζ (highOmegaCutoff x))) γ o ^ 2 ≤
          (C * X ^ δ) ^ 6 := by
    intro o ho
    obtain ⟨t, ht, rfl⟩ := mem_image.mp ho
    have hkey := (mem_filter.mp (hU (mem_filter.mp ht).1)).1
    have hb := (hw X hX H N Q a (c2FiveSmallMask x η) R S (highOmegaCutoff x)
      b K β γ ζ hN hQ hNX hQX hR hS hRX hSX hβ hγ hζ t hkey).2
    calc
      _ = |wCorrelationOuterWeight K (betaClean β a)
          (factorConvolution γ (betaLowOmega ζ (highOmegaCutoff x))) γ
            (wCorrelationOuter t)| ^ 2 := (sq_abs _).symm
      _ ≤ ((C * X ^ δ) ^ 3) ^ 2 := by gcongr
      _ = _ := by ring
  have hm : wCorrelationOuterMass x N S U c K (betaClean β a)
      (factorConvolution γ (betaLowOmega ζ (highOmegaCutoff x))) γ ≤
        (((wCoprimeFiber x N S U c).image wCorrelationOuter).card : ℝ) *
          (C * X ^ δ) ^ 6 := by
    simpa only [wCorrelationOuterMass, nsmul_eq_mul] using
      sum_le_card_nsmul _ _ _ hweight
  calc
    _ ≤ _ := hm
    _ ≤ (8 * (2 : ℝ) ^ j 1 * (2 : ℝ) ^ j 3 * T) * (C * X ^ δ) ^ 6 :=
      mul_le_mul_of_nonneg_right (direct_outer_image_card hN hQ hU hT hNT c)
        (by positivity)
    _ = _ := mul_comm _ _

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectAlphaMass

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem direct_alpha_mass_subpower (i : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x M : ℝ), 1 ≤ x → 1 ≤ M → 2*M ≤ x →
      ∀ (U : Finset ℕ) (α : ℕ → ℝ),
      (∀ n ∈ U, M ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*M) →
      (∀ n ∈ U, |α n| ≤ (fouvryTau i n : ℝ)) →
      (∑ n ∈ U, α n^2) ≤ C*M*x^δ := by
  obtain ⟨B, hB, hb⟩ := direct_tau_subpower i (show 0 < δ/2 by positivity)
  refine ⟨2*B^2, by positivity, ?_⟩
  intro x M hx hM hMx U α hU hα
  have hx0 : 0 < x := by linarith
  have he : 0 ≤ B*x^(δ/2) := by positivity
  have hc := betaPayment_card_dyadic_le hM U hU
  calc
    _ ≤ ∑ _n ∈ U, (B*x^(δ/2))^2 := by
      apply sum_le_sum
      intro n hn
      have h := (hα n hn).trans (hb x hx n ((hU n hn).2.trans hMx))
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (α n)) h 2
    _ = (U.card : ℝ)*(B*x^(δ/2))^2 := by simp
    _ ≤ (2*M)*(B*x^(δ/2))^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = (2*B^2)*M*x^δ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hx0.le]
      norm_num
      ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end
