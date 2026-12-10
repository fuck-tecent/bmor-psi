import Conjectures.Goldbach.KcTargetThm12Existence.SliceGeometry
import Conjectures.Goldbach.KcTargetThm12Existence.SliceStructure
import Conjectures.Goldbach.KcTargetThm12Existence.SliceRectangle
import Conjectures.Goldbach.KcTargetThm12Existence.SliceSize

namespace KcChangedInterval

open Finset
open scoped BigOperators

/-- Integer tuple form of the changed-largest-interval count, after obtaining
a coprime rational approximation to `α`. The finset indexes distinct triples
`(s,e',x)`, with chosen frame coordinates `j,u` for each triple. -/
theorem card_changed_interval_of_approximation {I : Type*}
    (V : Finset I) (s ep x j u : I → ℤ) (Y α C : ℝ) (e pe p' : ℕ) (b b' q c : ℤ)
    (hY : 1 ≤ Y) (hlarge : 4096 ≤ Y ^ (1 / 80 : ℝ)) (hC : 0 < C)
    (he : 0 < e) (hee : (e : ℝ) ≤ 4 * Y) (hpp : (p' : ℝ) ≤ 4 * Y)
    (hpe : pe.Prime) (hp' : p'.Prime)
    (hpeLarge : Y ^ (3 / 4 : ℝ) < (pe : ℝ)) (hp'Large : Y ^ (3 / 4 : ℝ) < (p' : ℝ))
    (hped : pe ∣ e) (hp'd : (p' : ℤ) ∣ b') (hpeb : ¬(pe : ℤ) ∣ b')
    (hp'e : ¬(p' : ℤ) ∣ (e : ℤ)) (hrect : RectangleBound I (e * p') C)
    (hq : 0 < q) (hqlo : Y ^ (49 / 100 : ℝ) ≤ (q : ℝ))
    (hqhi : (q : ℝ) ≤ 2 * Y ^ (51 / 100 : ℝ))
    (hqc : IsCoprime q c) (hpec : ¬(pe : ℤ) ∣ c)
    (happrox : |(q : ℝ) * α - (c : ℝ)| ≤ 3 * Y ^ (-49 / 100 : ℝ))
    (γ₁ γ₂ : ZMod p') (hγ : γ₁ ≠ 0 ∨ γ₂ ≠ 0)
    (hframe : ∀ a ∈ V, γ₁ * (j a : ZMod p') + γ₂ * (u a : ZMod p') = 0)
    (hinj : Set.InjOn (fun a => (s a, ep a, x a)) (V : Set I))
    (hs : ∀ a ∈ V, 1 ≤ s a ∧ (s a : ℝ) ≤ 4 * Y / (e : ℝ))
    (hep : ∀ a ∈ V, 1 ≤ ep a ∧ (ep a : ℝ) ≤ 2 * e)
    (hbe : ∀ a ∈ V, |(b : ℝ) - (ep a : ℝ) * (s a : ℝ)| ≤ 3 * Y)
    (hv : ∀ a ∈ V, 1 / 16 ≤ (x a : ℝ) + ((b : ℝ) - (ep a : ℝ) * (s a : ℝ)) * α ∧
      (x a : ℝ) + ((b : ℝ) - (ep a : ℝ) * (s a : ℝ)) * α ≤ 16)
    (hz : ∀ a ∈ V, |(j a : ℝ) + (u a : ℝ) * (α / (e : ℝ))| ≤ 16)
    (hu : ∀ a ∈ V, |(u a : ℝ)| ≤ 144 * (e : ℝ) * Y)
    (hcop : ∀ a ∈ V, IsCoprime (x a) ((e : ℤ) * (b - ep a * s a)))
    (hdet : ∀ a ∈ V, j a * (e : ℤ) * (b - ep a * s a) - u a * x a =
      ep a * (b' - (e : ℤ) * s a)) :
    (V.card : ℝ) ≤ (1280 * C + 160) * Y ^ (1 - 1 / 200 : ℝ) := by
  classical
  obtain hEmpty | ⟨a₀, ha₀⟩ := V.eq_empty_or_nonempty
  · rw [hEmpty, card_empty, Nat.cast_zero]
    positivity
  have hY' : 0 < Y := zero_lt_one.trans_le hY
  have he' : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have heLo : Y ^ (3 / 4 : ℝ) ≤ (e : ℝ) :=
    hpeLarge.le.trans (by exact_mod_cast Nat.le_of_dvd he hped)
  let Q := e * p'
  have hQ' : (0 : ℕ) < Q := Nat.mul_pos he hp'.pos
  have hQcast : (Q : ℝ) = (e : ℝ) * (p' : ℝ) := Nat.cast_mul _ _
  have hQlo : Y ^ (3 / 2 : ℝ) ≤ (Q : ℝ) := by
    rw [hQcast, show (3 / 2 : ℝ) = 3 / 4 + 3 / 4 by norm_num, Real.rpow_add hY']
    exact mul_le_mul heLo hp'Large.le (by positivity) he'.le
  have hQhi : (Q : ℝ) ≤ 16 * Y ^ (2 : ℝ) := by
    rw [hQcast]
    calc
      _ ≤ (4 * Y) * (4 * Y) := mul_le_mul hee hpp (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  obtain ⟨hwidth, hpel, hvertical⟩ :=
    comparison_widths hY hlarge he' hee hpeLarge hp'Large hQcast hQhi
  have hwidthₑ := hwidth.trans hpeLarge
  have hwidthₚ := hwidth.trans hp'Large
  have hsSmall (a : I) (ha : a ∈ V) : (s a : ℝ) ≤ 4 * Y ^ (1 / 4 : ℝ) := by
    calc
      _ ≤ 4 * Y / (e : ℝ) := (hs a ha).2
      _ ≤ 4 * Y / Y ^ (3 / 4 : ℝ) := div_le_div_of_nonneg_left (by positivity) (by positivity) heLo
      _ = _ := by
        rw [show 4 * Y / Y ^ (3 / 4 : ℝ) = 4 * (Y ^ (1 : ℝ) / Y ^ (3 / 4 : ℝ)) by
          rw [Real.rpow_one, mul_div_assoc], ← Real.rpow_sub hY']
        congr 1
        norm_num
  have hsep (a : I) (ha : a ∈ V) : (s a : ℝ) ≤ 88 * Y ^ (51 / 100 : ℝ) :=
    (hsSmall a ha).trans (mul_le_mul (by norm_num)
      (Real.rpow_le_rpow_of_exponent_le hY (by norm_num)) (by positivity) (by norm_num))
  have hsNoDiv (m : ℕ) (hm : 88 * Y ^ (51 / 100 : ℝ) < (m : ℝ))
      (a : I) (ha : a ∈ V) : ¬ (m : ℤ) ∣ s a := by
    intro hd
    have h₁ : (m : ℝ) ≤ (s a : ℝ) := by exact_mod_cast Int.le_of_dvd (by have := (hs a ha).1; omega) hd
    exact not_le_of_gt ((hsep a ha).trans_lt hm) h₁
  have hp'q : ¬ (p' : ℤ) ∣ q := by
    intro hd
    have hl : (p' : ℝ) ≤ (q : ℝ) := by exact_mod_cast Int.le_of_dvd hq hd
    have h2 : 2 * Y ^ (51 / 100 : ℝ) ≤ 88 * Y ^ (51 / 100 : ℝ) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact not_le_of_gt (hqhi.trans_lt (h2.trans_lt hwidthₚ)) hl
  let ξ (a : I) := q * x a + c * (b - ep a * s a)
  let υ (a : I) := q * (e : ℤ) * j a + c * u a
  have hξυ (a : I) (ha : a ∈ V) :
      |(ξ a : ℝ)| ≤ 44 * Y ^ (51 / 100 : ℝ) ∧ |(υ a : ℝ)| ≤ 464 * e * Y ^ (51 / 100 : ℝ) := by
    have hτv : |(x a : ℝ) + ((b : ℝ) - (ep a : ℝ) * (s a : ℝ)) * α| ≤ 16 := by
      rw [abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 16).trans (hv a ha).1)]
      exact (hv a ha).2
    simpa only [ξ, υ, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast] using
      approximation_heights hY' he' hq' hqhi happrox hτv (hz a ha) (hbe a ha) (hu a ha)
  have hυdiam (a : I) (ha : a ∈ V) (a' : I) (ha' : a' ∈ V) :
      |((υ a - υ a' : ℤ) : ℝ)| ≤ (Q : ℝ) ^ (87 / 100 : ℝ) := by
    have h₁ := abs_le.mp (hξυ a ha).2
    have h₂ := abs_le.mp (hξυ a' ha').2
    refine le_trans ?_ hvertical
    rw [Int.cast_sub, abs_le]
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]
  let key (a : I) := (s a, ξ a)
  let keys := V.image key
  let fiber (k : ℤ × ℤ) := V.filter fun a => key a = k
  let base (k : ℤ × ℤ) : I := if hk : k ∈ keys then Classical.choose (mem_image.mp hk) else a₀
  have hbase (k : ℤ × ℤ) (hk : k ∈ keys) : base k ∈ V ∧ key (base k) = k := by
    simpa only [base, dite_eq_left hk] using Classical.choose_spec (mem_image.mp hk)
  have hbase_eq (k : ℤ × ℤ) :
      q * x (base k) - c * s (base k) * ep (base k) = ξ (base k) - c * b := by
    unfold ξ
    ring
  let T (k : ℤ × ℤ) := Slice.ofGcdBase b b' e (s (base k)) q c (ξ (base k))
    (ep (base k)) (x (base k)) (hbase_eq k)
  have hTs (k : ℤ × ℤ) (hk : k ∈ keys) : (T k).s = k.1 :=
    congrArg Prod.fst (hbase k hk).2
  have hTξ (k : ℤ × ℤ) (hk : k ∈ keys) : (T k).ξ = k.2 :=
    congrArg Prod.snd (hbase k hk).2
  have hslopes (k : ℤ × ℤ) : 0 < (T k).κ ∧ 0 < (T k).eStep ∧ IsCoprime (T k).eStep (T k).xStep :=
    Slice.ofGcdBase_slopes _ _ _ _ _ _ _ _ _ (hbase_eq k) hq
  have hsa (k : ℤ × ℤ) (hk : k ∈ keys) (a : I) (ha : a ∈ fiber k) : s a = (T k).s :=
    (congrArg Prod.fst (mem_filter.mp ha).2).trans (hTs k hk).symm
  let n (k : ℤ × ℤ) (a : I) := (ep a - (T k).eBase) / (T k).eStep
  have hparam (k : ℤ × ℤ) (hk : k ∈ keys) (a : I) (ha : a ∈ fiber k) :
      (T k).ePrime (n k a) = ep a ∧ (T k).x (n k a) = x a := by
    have hξa : ξ a = (T k).ξ :=
      (congrArg Prod.snd (mem_filter.mp ha).2).trans (hTξ k hk).symm
    apply (T k).parameterize (hslopes k).1.ne' hq.ne' (hslopes k).2.2
    change q * x a - c * (T k).s * ep a = (T k).ξ - c * b
    rw [← hsa k hk a ha, ← hξa]
    dsimp only [ξ]
    ring
  have hninj (k : ℤ × ℤ) (hk : k ∈ keys) : Set.InjOn (n k) (fiber k : Set I) := by
    intro a ha a' ha' hn
    apply hinj (mem_filter.mp ha).1 (mem_filter.mp ha').1
    exact Prod.ext ((hsa k hk a ha).trans (hsa k hk a' ha').symm)
      (Prod.ext (((hparam k hk a ha).1.symm.trans (congrArg (T k).ePrime hn)).trans (hparam k hk a' ha').1)
        (((hparam k hk a ha).2.symm.trans (congrArg (T k).x hn)).trans (hparam k hk a' ha').2))
  let positions (k : ℤ × ℤ) := (fiber k).image (n k)
  have hpos (k : ℤ × ℤ) (hk : k ∈ keys) : (positions k).Nonempty :=
    ⟨n k (base k), mem_image_of_mem _ (mem_filter.mpr (hbase k hk))⟩
  let lo (k : ℤ × ℤ) := if hk : (positions k).Nonempty then (positions k).min' hk else 0
  let hi (k : ℤ × ℤ) := if hk : (positions k).Nonempty then (positions k).max' hk else 0
  let interval (k : ℤ × ℤ) := Icc (lo k) (hi k)
  have hlow (k : ℤ × ℤ) (hk : k ∈ keys) : lo k ∈ positions k := by
    unfold lo
    rw [dite_eq_left (hpos k hk)]
    exact min'_mem _ _
  have hhigh (k : ℤ × ℤ) (hk : k ∈ keys) : hi k ∈ positions k := by
    unfold hi
    rw [dite_eq_left (hpos k hk)]
    exact max'_mem _ _
  have hnint (k : ℤ × ℤ) (hk : k ∈ keys) (a : I) (ha : a ∈ fiber k) :
      n k a ∈ interval k := by
    have hn : n k a ∈ positions k := mem_image_of_mem _ ha
    unfold interval lo hi
    rw [dite_eq_left (hpos k hk), dite_eq_left (hpos k hk)]
    exact mem_Icc.mpr ⟨min'_le _ _ hn, le_max' _ _ hn⟩
  let τ (k : ℤ × ℤ) (t : ℤ) :=
    ((T k).x t : ℝ) + ((b : ℝ) - ((T k).ePrime t : ℝ) * (k.1 : ℝ)) * α
  have hAt (k : ℤ × ℤ) (hk : k ∈ keys) (t : ℤ) (ht : t ∈ positions k) :
      (1 ≤ ((T k).ePrime t : ℝ) ∧ ((T k).ePrime t : ℝ) ≤ 2 * e) ∧
      (1 / 16 ≤ τ k t ∧ τ k t ≤ 16) := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
    have haV := (mem_filter.mp ha).1
    obtain ⟨hep', hx'⟩ := hparam k hk a ha
    have hsa' : s a = k.1 := (hsa k hk a ha).trans (hTs k hk)
    refine ⟨?_, ?_⟩
    · rw [hep']
      exact ⟨by exact_mod_cast (hep a haV).1, (hep a haV).2⟩
    · simpa only [τ, hep', hx', ← hsa'] using hv a haV
  have hAllowed (k : ℤ × ℤ) (hk : k ∈ keys) (t : ℤ) (ht : t ∈ interval k) :
      (1 ≤ ((T k).ePrime t : ℝ) ∧ ((T k).ePrime t : ℝ) ≤ 2 * e) ∧
      (1 / 16 ≤ τ k t ∧ τ k t ≤ 16) := by
    have h₁ := hAt k hk (lo k) (hlow k hk)
    have h₂ := hAt k hk (hi k) (hhigh k hk)
    refine ⟨?_, ?_⟩
    · have h₁' := h₁.1
      have h₂' := h₂.1
      simp only [Slice.ePrime, Int.cast_add, Int.cast_mul] at h₁' h₂' ⊢
      exact affine_between ht _ _ _ _ h₁' h₂'
    · have hτeq (r : ℤ) : τ k r =
          ((T k).xBase : ℝ) + ((b : ℝ) - ((T k).eBase : ℝ) * (k.1 : ℝ)) * α +
            (((T k).xStep : ℝ) - ((T k).eStep : ℝ) * (k.1 : ℝ) * α) * (r : ℝ) := by
        simp only [τ, Slice.x, Slice.ePrime, Int.cast_add, Int.cast_mul]
        ring
      rw [hτeq] at h₁ h₂ ⊢
      exact affine_between ht _ _ _ _ h₁.2 h₂.2
  let encode (a : Σ _k : ℤ × ℤ, ℤ) := (a.1.1, (T a.1).ePrime a.2, (T a.1).x a.2)
  let candidates := (keys.sigma interval).image encode
  have hencodeξ (k : ℤ × ℤ) (hk : k ∈ keys) (t : ℤ) :
      q * (T k).x t + c * (b - (T k).ePrime t * k.1) = k.2 := by
    have h := (T k).affine_identity t
    rw [hTs k hk, hTξ k hk] at h
    change q * (T k).x t - c * k.1 * (T k).ePrime t = k.2 - c * b at h
    linear_combination h
  have hencode : Set.InjOn encode (↑(keys.sigma interval) : Set (Σ _k : ℤ × ℤ, ℤ)) := by
    intro a ha a' ha' heq
    obtain ⟨k, t⟩ := a
    obtain ⟨k', t'⟩ := a'
    have hk := (mem_sigma.mp ha).1
    have hk' := (mem_sigma.mp ha').1
    have hs' : k.1 = k'.1 := congrArg (fun a : ℤ × ℤ × ℤ => a.1) heq
    have hep' : (T k).ePrime t = (T k').ePrime t' := congrArg (fun a : ℤ × ℤ × ℤ => a.2.1) heq
    have hx' : (T k).x t = (T k').x t' := congrArg (fun a : ℤ × ℤ × ℤ => a.2.2) heq
    have hξ' : k.2 = k'.2 := by
      rw [← hencodeξ k hk t, ← hencodeξ k' hk' t', hs', hep', hx']
    have hkEq := Prod.ext hs' hξ'
    subst k'
    have htEq : t = t' := mul_left_cancel₀ (hslopes k).2.1.ne'
      (add_left_cancel hep')
    subst t'
    rfl
  have hCandidates : (candidates.card : ℝ) ≤ 128 * Y := by
    apply card_candidate_triples candidates Y e hY'.le he' (fun s' ep' => ((b : ℝ) - ep' * s') * α)
    · intro a ha
      obtain ⟨⟨k, t⟩, hk, rfl⟩ := mem_image.mp ha
      have hkb := hbase k (mem_sigma.mp hk).1
      have h : s (base k) = k.1 := congrArg Prod.fst hkb.2
      simpa only [encode, ← h] using
        (show 1 ≤ (s (base k) : ℝ) ∧ (s (base k) : ℝ) ≤ 4 * Y / (e : ℝ) from
          ⟨by exact_mod_cast (hs _ hkb.1).1, (hs _ hkb.1).2⟩)
    · intro a ha
      obtain ⟨⟨k, t⟩, hk, rfl⟩ := mem_image.mp ha
      exact (hAllowed k (mem_sigma.mp hk).1 t (mem_sigma.mp hk).2).1
    · intro a ha
      obtain ⟨⟨k, t⟩, hk, rfl⟩ := mem_image.mp ha
      exact (hAllowed k (mem_sigma.mp hk).1 t (mem_sigma.mp hk).2).2
  have hsumLen : (∑ k ∈ keys, ((interval k).card : ℝ)) ≤ 128 * Y :=
    sum_interval_card_le_of_injection keys interval candidates Y encode
      (fun a ha => mem_image_of_mem encode ha) hencode hCandidates
  let Exceptional (k : ℤ × ℤ) : Prop := (pe : ℤ) ∣ k.2 - c * b ∨ (p' : ℤ) ∣ k.2
  let good := keys.filter fun k => ¬ Exceptional k
  let bad := keys.filter Exceptional
  have hkeyBounds := card_slice_keys hY keys (c * b) pe p'
    (fun k hk => by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hk
      exact ⟨by exact_mod_cast (hs a ha).1, hsSmall a ha⟩)
    (fun k hk => by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hk
      exact (hξυ a ha).1) hwidthₑ hwidthₚ
  have hgood : (good.card : ℝ) ≤ 512 * Y ^ (76 / 100 : ℝ) :=
    (show (good.card : ℝ) ≤ (keys.card : ℝ) by exact_mod_cast card_le_card (filter_subset _ _)).trans
      hkeyBounds.1
  have hbad : (bad.card : ℝ) ≤ 8 * Y ^ (1 / 4 : ℝ) := hkeyBounds.2
  have hGoodLen : (∑ k ∈ good, ((interval k).card : ℝ)) ≤ 128 * Y :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)).trans hsumLen
  have hcountGood (k : ℤ × ℤ) (hkg : k ∈ good) :
      ((fiber k).card : ℝ) ≤ C * (Q : ℝ) ^ (1 / 4000 : ℝ) *
        (1 + ((interval k).card : ℝ) / (Q : ℝ) ^ (1 / 250 : ℝ)) := by
    obtain ⟨hk, hnon⟩ := mem_filter.mp hkg
    have hnon' := not_or.mp hnon
    have hbV := (hbase k hk).1
    have hpeds : (pe : ℤ) ∣ (T k).e := by change (pe : ℤ) ∣ (e : ℤ); exact_mod_cast hped
    have hpexs : ¬ (pe : ℤ) ∣ (T k).ξ - (T k).c * (T k).b := by
      change ¬ (pe : ℤ) ∣ (T k).ξ - c * b
      simpa only [hTξ k hk] using hnon'.1
    have hp'xs : ¬ (p' : ℤ) ∣ (T k).ξ := by simpa only [hTξ k hk] using hnon'.2
    have hφ (a : I) (ha : a ∈ fiber k) :
        IsCoprime ((T k).x (n k a)) ((T k).e * ((T k).b - (T k).ePrime (n k a) * (T k).s)) := by
      rw [(hparam k hk a ha).1, (hparam k hk a ha).2, ← hsa k hk a ha]
      exact hcop a (mem_filter.mp ha).1
    have hδ (a : I) (ha : a ∈ fiber k) :
        (T k).vertical (j a) (u a) * ((T k).b - (T k).ePrime (n k a) * (T k).s) -
          (T k).ξ * u a = (T k).q * (T k).ePrime (n k a) * ((T k).b' - (T k).e * (T k).s) := by
      apply (T k).determinant_scaled
      rw [(hparam k hk a ha).1, (hparam k hk a ha).2, ← hsa k hk a ha]
      exact hdet a (mem_filter.mp ha).1
    exact card_slice_of_congruences (T k) (fiber k) (n k) j u (lo k) (hi k) Q pe p' C
      hQ' hC.le hrect (Int.natCast_mul _ _) hpe hp' hpel hpeds hp'd hpec
      (hsNoDiv pe hwidthₑ (base k) hbV) hpeb hpexs hp'q hp'e
      (hsNoDiv p' hwidthₚ (base k) hbV) hp'xs hq.ne' γ₁ γ₂ hγ
      (fun a ha => hframe a (mem_filter.mp ha).1)
      (hninj k hk) (hnint k hk) hφ hδ
      (fun a ha a' ha' => hυdiam a (mem_filter.mp ha).1 a' (mem_filter.mp ha').1)
  have hcountBad (k : ℤ × ℤ) (hkb : k ∈ bad) :
      ((fiber k).card : ℝ) ≤ 20 * Y ^ (51 / 100 : ℝ) := by
    have hk := (mem_filter.mp hkb).1
    have hbV := (hbase k hk).1
    have hκ' : 0 < ((T k).κ : ℝ) := by exact_mod_cast (hslopes k).1
    have hκs : ((T k).κ : ℝ) ≤ (s (base k) : ℝ) := by
      exact_mod_cast Slice.ofGcdBase_kappa_le _ _ _ _ _ _ _ _ _ (hbase_eq k) hqc
        (by have := (hs _ hbV).1; omega)
    have hstep_eq : ((T k).eStep : ℝ) = (q : ℝ) / ((T k).κ : ℝ) := by
      apply (eq_div_iff hκ'.ne').2
      exact_mod_cast ((mul_comm (T k).eStep (T k).κ).trans (T k).eStep_spec)
    have hinterval := slice_interval_card_le (lo k) (hi k) Y (e : ℝ) q ((T k).κ : ℝ)
      (s (base k) : ℝ) ((T k).eBase : ℝ) hq' hκ' he' hκs (hs _ hbV).2 (fun t ht => by
        have h := (hAllowed k hk t ht).1
        simp only [Slice.ePrime, Int.cast_add, Int.cast_mul, hstep_eq] at h
        exact ⟨zero_le_one.trans h.1, h.2⟩)
    have hCard : ((fiber k).card : ℝ) ≤ ((interval k).card : ℝ) := by
      exact_mod_cast card_le_card_of_injOn (n k) (hnint k hk) (hninj k hk)
    exact hCard.trans (hinterval.trans (exceptional_interval_numeric hY hqlo))
  have hsum : (V.card : ℝ) = ∑ k ∈ keys, ((fiber k).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise (fun a ha => mem_image_of_mem key ha)
  rw [hsum, ← sum_filter_add_sum_filter_not keys Exceptional, add_comm]
  exact sum_changed_interval_counts good bad (fun k => (fiber k).card)
    (fun k => (interval k).card) hY hC.le hQlo hQhi hgood hbad hGoodLen hcountGood hcountBad


/-- Data for the changed-largest-interval case in the integer frame of C.7.
The multiplicity of the map to triples is handled separately by (C.23). -/
structure ChangedIntervalData (I : Type*) where
  points : Finset I
  s : I → ℤ
  ep : I → ℤ
  x : I → ℤ
  j : I → ℤ
  u : I → ℤ
  Y : ℝ
  α : ℝ
  e : ℕ
  pe : ℕ
  p' : ℕ
  b : ℤ
  b' : ℤ
  γ₁ : ZMod p'
  γ₂ : ZMod p'
  he : 0 < e
  hee : (e : ℝ) ≤ 4 * Y
  hpp : (p' : ℝ) ≤ 4 * Y
  hpe : pe.Prime
  hp' : p'.Prime
  hpeLarge : Y ^ (3 / 4 : ℝ) < (pe : ℝ)
  hp'Large : Y ^ (3 / 4 : ℝ) < (p' : ℝ)
  hped : pe ∣ e
  hp'd : (p' : ℤ) ∣ b'
  hpeb : ¬ (pe : ℤ) ∣ b'
  hp'e : ¬ (p' : ℤ) ∣ (e : ℤ)
  hsq : Squarefree (e * p')
  hstrong : ∀ q : ℤ, 1 ≤ q → (q : ℝ) ≤ Y ^ (49 / 100 : ℝ) →
    Y ^ (-51 / 100 : ℝ) < |(q : ℝ) * α - (round ((q : ℝ) * α) : ℝ)|
  hγ : γ₁ ≠ 0 ∨ γ₂ ≠ 0
  hframe : ∀ a ∈ points, γ₁ * (j a : ZMod p') + γ₂ * (u a : ZMod p') = 0
  hinj : Set.InjOn (fun a => (s a, ep a, x a)) (points : Set I)
  hs : ∀ a ∈ points, 1 ≤ s a ∧ (s a : ℝ) ≤ 4 * Y / (e : ℝ)
  hep : ∀ a ∈ points, 1 ≤ ep a ∧ (ep a : ℝ) ≤ 2 * e
  hbe : ∀ a ∈ points, |(b : ℝ) - (ep a : ℝ) * (s a : ℝ)| ≤ 3 * Y
  hv : ∀ a ∈ points, 1 / 16 ≤ (x a : ℝ) + ((b : ℝ) - (ep a : ℝ) * (s a : ℝ)) * α ∧
    (x a : ℝ) + ((b : ℝ) - (ep a : ℝ) * (s a : ℝ)) * α ≤ 16
  hz : ∀ a ∈ points, |(j a : ℝ) + (u a : ℝ) * (α / (e : ℝ))| ≤ 16
  hu : ∀ a ∈ points, |(u a : ℝ)| ≤ 144 * (e : ℝ) * Y
  hcop : ∀ a ∈ points, IsCoprime (x a) ((e : ℤ) * (b - ep a * s a))
  hdet : ∀ a ∈ points, j a * (e : ℤ) * (b - ep a * s a) - u a * x a =
    ep a * (b' - (e : ℤ) * s a)

/-- C.7 for a finite family of distinct triples in the integer frame. -/
theorem exists_changed_interval_bound (I : Type*) :
    ∃ Y₀ K : ℝ, 1 ≤ Y₀ ∧ 0 < K ∧ ∀ D : ChangedIntervalData I, Y₀ ≤ D.Y →
      (D.points.card : ℝ) ≤ K * D.Y ^ (1 - 1 / 200 : ℝ) := by
  obtain ⟨Q₀, hQ₀, C, hC, hrect⟩ := exists_rectangleBound I
  let Y₀ := max (Q₀ : ℝ) ((4096 : ℝ) ^ (80 : ℝ))
  have hY₀ : 1 ≤ Y₀ := (show (1 : ℝ) ≤ (Q₀ : ℝ) by exact_mod_cast hQ₀).trans (le_max_left _ _)
  refine ⟨Y₀, 1280 * C + 160, hY₀, by positivity, ?_⟩
  intro D hD
  have hY : 1 ≤ D.Y := hY₀.trans hD
  have hY' : 0 < D.Y := zero_lt_one.trans_le hY
  have hlarge : 4096 ≤ D.Y ^ (1 / 80 : ℝ) := by
    calc
      _ = ((4096 : ℝ) ^ (80 : ℝ)) ^ (1 / 80 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4096),
          show (80 * (1 / 80) : ℝ) = 1 by norm_num, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hD) (by norm_num)
  have h_Q₀ : Q₀ ≤ D.e * D.p' := by
    have heLo : D.Y ^ (3 / 4 : ℝ) ≤ (D.e : ℝ) :=
      D.hpeLarge.le.trans (by exact_mod_cast Nat.le_of_dvd D.he D.hped)
    have hle : (Q₀ : ℝ) ≤ ((D.e * D.p' : ℕ) : ℝ) := calc
      _ ≤ D.Y := (le_max_left _ _).trans hD
      _ ≤ D.Y ^ (3 / 2 : ℝ) :=
        (Real.rpow_one D.Y).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hY (by norm_num))
      _ = D.Y ^ (3 / 4 : ℝ) * D.Y ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hY']
        congr 1
        norm_num
      _ ≤ _ := by
        rw [Nat.cast_mul]
        exact mul_le_mul heLo D.hp'Large.le (by positivity) (Nat.cast_nonneg _)
    exact_mod_cast hle
  obtain ⟨q, c, hq, hqc, hpec, hqlo, hqhi, happrox⟩ :=
    KCSevenMinor.strong_rational_approximation D.Y D.α hY (D.pe : ℤ)
      (by exact_mod_cast D.hpe.one_lt) D.hstrong
  exact card_changed_interval_of_approximation D.points D.s D.ep D.x D.j D.u D.Y D.α C
    D.e D.pe D.p' D.b D.b' q c hY hlarge hC D.he D.hee D.hpp D.hpe D.hp' D.hpeLarge D.hp'Large
    D.hped D.hp'd D.hpeb D.hp'e (hrect _ h_Q₀ D.hsq) hq hqlo.le hqhi
    (Int.isCoprime_iff_gcd_eq_one.mpr hqc) hpec happrox D.γ₁ D.γ₂ D.hγ D.hframe
    D.hinj D.hs D.hep D.hbe D.hv D.hz D.hu D.hcop D.hdet


end KcChangedInterval
