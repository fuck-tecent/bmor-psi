import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer006
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer008
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer009
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

section Src095

open scoped BigOperators

namespace Singmaster

theorem exact_mass_bound {b l t B : ℕ} {S : Finset ℕ} (hl : 0 < l) (hlb : l ≤ b)
    (ht : b.choose l = t)
    (h : ∀ p ∈ t.primeFactors, b % p ^ t.factorization p ∈ S ∨ p ^ t.factorization p ≤ B) :
    t ≤ b ^ S.card * B.factorial := by
  classical
  let Q (p : ℕ) := p ^ t.factorization p
  let R (p : ℕ) := b % Q p
  let U := t.primeFactors.filter (fun p => R p ∈ S)
  let V := t.primeFactors.filter (fun p => R p ∉ S)
  have ht0 : t ≠ 0 := ht ▸ Nat.choose_ne_zero hlb
  have hu : ∀ p ∈ U, R p ∈ S := fun _ hp => (Finset.mem_filter.mp hp).2
  have hv : ∀ p ∈ V, p ∈ t.primeFactors ∧ Q p ≤ B := by
    intro p hp
    obtain ⟨hp', hR⟩ := Finset.mem_filter.mp hp
    exact ⟨hp', (h p hp').resolve_left hR⟩
  have hU : (∏ p ∈ U, Q p) ≤ b ^ S.card := by
    rw [← Finset.prod_fiberwise_of_maps_to hu Q, ← Finset.prod_const]
    apply Finset.prod_le_prod
    intro j hj
    let W := U.filter (fun p => R p = j)
    change (∏ p ∈ W, Q p) ≤ b
    by_cases hW : W.Nonempty
    · obtain ⟨p,hp⟩ := hW
      have hp' := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      have hjl : j < l := by
        rw [← (Finset.mem_filter.mp hp).2]
        exact (exact_prime_power_residue hl hlb ht hp').1
      have hd : (∏ p ∈ W, Q p) ∣ b - j :=
        grouped_exact_prime_powers_dvd hl hlb ht
          (fun _ hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
          (fun _ hx => (Finset.mem_filter.mp hx).2)
      exact (Nat.le_of_dvd (by omega) hd).trans (Nat.sub_le _ _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hW, Finset.prod_empty]
      omega
  have hV : (∏ p ∈ V, Q p) ≤ B.factorial := by
    let f (p : ℕ) := Q p - 1
    have hpos : ∀ p ∈ V, 0 < Q p := fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (hv p hp).1).pos _
    have hQ : ∀ p ∈ V, f p + 1 = Q p := fun p hp => by
      have := hpos p hp
      dsimp [f]
      omega
    have hsub : V.image f ⊆ Finset.range B := by
      intro j hj
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
      apply Finset.mem_range.mpr
      have := hQ p hp
      have := (hv p hp).2
      omega
    have hinj : Set.InjOn f ↑V := by
      intro p hp q hq he
      have hp' := Nat.prime_of_mem_primeFactors (hv p hp).1
      have hq' := Nat.prime_of_mem_primeFactors (hv q hq).1
      have hpe : 0 < t.factorization p := by
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hv p hp).1)
      have heq : Q p = Q q := by rw [← hQ p hp, ← hQ q hq, he]
      have hd : p ∣ Q p := by simpa [Q] using (pow_dvd_pow p (show 1 ≤ t.factorization p by omega))
      rw [heq] at hd
      exact (Nat.prime_dvd_prime_iff_eq hp' hq').mp (hp'.dvd_of_dvd_pow hd)
    rw [Nat.factorial_eq_prod_range_add_one]
    calc
      (∏ p ∈ V, Q p) = ∏ p ∈ V, (f p + 1) := Finset.prod_congr rfl hQ |>.symm
      _ = ∏ j ∈ V.image f, (j + 1) := (Finset.prod_image hinj).symm
      _ ≤ ∏ j ∈ Finset.range B, (j + 1) :=
        Nat.le_of_dvd (by positivity) (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  have hsplit : (∏ p ∈ U, Q p) * (∏ p ∈ V, Q p) = t := by
    dsimp [U,V]
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact (Nat.prod_primeFactors_pow_factorization ht0).symm
  exact hsplit ▸ Nat.mul_le_mul hU hV

end Singmaster

end Src095

section Src096

namespace Singmaster

def inside (t d : ℕ) : Set (ℕ × ℕ) :=
  {x ∈ half t | x.1 ≤ x.2 ^ d}

def outside (t m : ℕ) : Set (ℕ × ℕ) :=
  {x ∈ half t | m + 2 ≤ x.2 ∧ x.2 ^ (m+2) < x.1}

def Conflict (m t : ℕ) (u v : ℕ × ℕ) : Prop :=
  u ∈ half t ∧ v ∈ half t ∧ m + 2 ≤ u.2 ∧ u.2 < v.2 ∧ v.2 ^ (m * v.2) ≤ t

def Outer : Prop :=
  ¬ ∃ (t : ℕ → ℕ) (u v : ℕ → ℕ × ℕ), ∀ m, Conflict m (t m) (u m) (v m)

def Interior : Prop :=
  ∀ d : ℕ, ∃ t₀ : ℕ, ∀ t ≥ t₀, (inside t d).ncard ≤ 2

theorem outer_iff_cutoff : Outer ↔ ∃ m, ∀ t u v, ¬ Conflict m t u v := by
  constructor
  · intro ho
    by_contra! h
    choose t u v hs using h
    exact ho ⟨t,u,v,hs⟩
  · rintro ⟨m,hm⟩ ⟨t,u,v,h⟩
    exact hm (t m) (u m) (v m) (h m)

theorem power_le_choose {a k m : ℕ} (hk : 2 ≤ k) (ha : k ^ (m+2) < a) :
    k ^ (m * k) ≤ a.choose k := by
  have hp : 0 < k := by omega
  have hk' : k ≤ k ^ (m+1) := by
    simpa using Nat.pow_le_pow_right hp (show 1 ≤ m+1 by omega)
  have h2 := Nat.mul_le_mul_left (k^(m+1)) hk
  have hsub : k^(m+1) ≤ a+1-k := by
    rw [show m+2 = (m+1)+1 by omega, Nat.pow_succ] at ha
    omega
  apply Nat.le_of_mul_le_mul_left (c := k ^ k) _ (Nat.pow_pos hp)
  calc
    k ^ k * k ^ (m * k) = (k ^ (m + 1)) ^ k := by
      rw [← Nat.pow_add, ← Nat.pow_mul, Nat.add_mul, Nat.one_mul, Nat.add_comm k]
    _ ≤ (a+1-k)^k := Nat.pow_le_pow_left hsub k
    _ ≤ a.descFactorial k := Nat.pow_sub_le_descFactorial a k
    _ = k.factorial * a.choose k := Nat.descFactorial_eq_factorial_mul_choose a k
    _ ≤ k ^ k * a.choose k := Nat.mul_le_mul_right _ (Nat.factorial_le_pow k)

theorem outside_unique {m : ℕ} (hm : ∀ t u v, ¬ Conflict m t u v) (t : ℕ) :
    (outside t m).ncard ≤ 1 := by
  have hf := (half_finite_bound t).1.subset
    (show outside t m ⊆ half t from fun _ hx => hx.1)
  apply (Set.ncard_le_one hf).2
  intro u hu v hv
  have absurdPair : ∀ x ∈ outside t m, ∀ y ∈ outside t m, x.2 < y.2 → False := by
    rintro x ⟨hx,hx',_⟩ y ⟨hy,hy',hy''⟩ h
    have ht := power_le_choose (show 2 ≤ y.2 by omega) hy''
    exact hm t x y ⟨hx,hy,hx',h,ht.trans_eq hy.2.2⟩
  rcases lt_trichotomy u.2 v.2 with h | h | h
  · exact (absurdPair u hu v hv h).elim
  · exact column_inj t hu.1 hv.1 h
  · exact (absurdPair v hv u hu h).elim

theorem half_from_regions {m t : ℕ} (hout : (outside t m).ncard ≤ 1)
    (hin : (inside t (m+2)).ncard ≤ 2) : (half t).ncard ≤ m+5 := by
  let low := {x ∈ half t | x.2 < m+2}
  obtain ⟨hlf,hl⟩ := bounded_columns (t := t) (m := m+2)
    (s := low) (fun _ hx => hx.1) (fun _ hx => hx.2)
  have hif := (half_finite_bound t).1.subset
    (show inside t (m+2) ⊆ half t from fun _ hx => hx.1)
  have hof := (half_finite_bound t).1.subset
    (show outside t m ⊆ half t from fun _ hx => hx.1)
  have hcov : half t ⊆ low ∪ inside t (m+2) ∪ outside t m := by
    intro x hx
    by_cases h : x.2 < m+2
    · exact Or.inl (Or.inl ⟨hx,h⟩)
    rcases le_or_gt x.1 (x.2 ^ (m+2)) with hh | hh
    · exact Or.inl (Or.inr ⟨hx,hh⟩)
    · exact Or.inr ⟨hx,le_of_not_gt h,hh⟩
  have h1 := Set.ncard_le_ncard hcov ((hlf.union hif).union hof)
  have h2 := Set.ncard_union_le low (inside t (m+2))
  have h3 := Set.ncard_union_le (low ∪ inside t (m+2)) (outside t m)
  omega

theorem of_regions (ho : Outer) (hi : Interior) : Statement := by
  obtain ⟨m,hm⟩ := outer_iff_cutoff.mp ho
  obtain ⟨t₀,ht₀⟩ := hi (m+2)
  refine ⟨2 * (m+5+t₀), ?_⟩
  intro t _
  obtain ⟨hf,hb⟩ := solutions_finite_bound t
  refine ⟨hf,?_⟩
  by_cases ht : t₀ ≤ t
  · have h := half_from_regions (outside_unique hm t) (ht₀ t ht)
    omega
  · have h := (half_finite_bound t).2
    omega

end Singmaster

end Src096

section Src097

namespace Singmaster

theorem row_power_lower {b l t m : ℕ} (hl : 0 < l)
    (hbt : b.choose l = t) (hp : l ^ (m*l) ≤ t) : l^m ≤ b := by
  apply (Nat.pow_le_pow_iff_left hl.ne').mp
  rw [← Nat.pow_mul]
  exact hp.trans (hbt.symm.trans_le (Nat.choose_le_pow _ _))

theorem row_power_upper {b l t : ℕ} (hb : 2*l ≤ b)
    (hbt : b.choose l = t) : b^l ≤ (2*l)^l*t := by
  calc
    _ ≤ (2*(b+1-l))^l := Nat.pow_le_pow_left (by omega) _
    _ = 2^l * (b+1-l)^l := Nat.mul_pow _ _ _
    _ ≤ 2^l * b.descFactorial l :=
      Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
    _ = 2^l * (l.factorial * t) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, hbt]
    _ ≤ 2^l * (l^l * t) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.factorial_le_pow _))
    _ = _ := by rw [Nat.mul_pow, Nat.mul_assoc]

theorem conflict_row_large {m t a b k l : ℕ}
    (h : Conflict m t (a,k) (b,l)) (hm : 4 ≤ m) : 4*l^2 ≤ b := by
  obtain ⟨_,⟨_,_,ht⟩,hk,hkl,hp⟩ := h
  change m+2 ≤ k at hk
  change k < l at hkl
  change b.choose l = t at ht
  change l^(m*l) ≤ t at hp
  have hl : 2 ≤ l := by omega
  have h4 : 4 ≤ l^2 := Nat.pow_le_pow_left hl 2
  calc
    _ ≤ l^2*l^2 := Nat.mul_le_mul_right _ h4
    _ = l^4 := (Nat.pow_add l 2 2).symm
    _ ≤ l^m := Nat.pow_le_pow_right (by omega) hm
    _ ≤ b := row_power_lower (by omega) ht hp

theorem power_loss_impossible {b l t m e : ℕ}
    (hb : 2*l ≤ b) (hbt : b.choose l = t) (hp : l ^ (m*l) ≤ t)
    (hl : 6 ≤ l) (he : e ≤ l) (hm : 3*(2+2*e) < m)
    (hloss : t ≤ b^(l/2+1)*(e*l).factorial) : False := by
  let s := l/2+1
  let r := l-s
  have hr : 0 < r := by dsimp [r,s]; omega
  have h3 : l ≤ 3*r := by dsimp [r,s]; omega
  have hr' : s + r = l := by dsimp [r,s]; omega
  have hp' : b^r ≤ (2*l)^l * (e*l).factorial := by
    apply Nat.le_of_mul_le_mul_left (c := b^s) _ (Nat.pow_pos (by omega : 0 < b))
    calc
      _ = b^l := by rw [←Nat.pow_add,hr']
      _ ≤ (2*l)^l * t := row_power_upper hb hbt
      _ ≤ (2*l)^l * (b^s * (e*l).factorial) := Nat.mul_le_mul_left _ hloss
      _ = _ := by ring
  have h2l : 2*l ≤ l^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have hel : e*l ≤ l^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ he
  have hle : l^(m*r) ≤ l^((2+2*e)*l) := by
    calc
      _ = (l^m)^r := Nat.pow_mul _ _ _
      _ ≤ b^r := Nat.pow_le_pow_left (row_power_lower (by omega) hbt hp) _
      _ ≤ (2*l)^l * (e*l).factorial := hp'
      _ ≤ (l^2)^l * (l^2)^(e*l) := Nat.mul_le_mul
        (Nat.pow_le_pow_left h2l _)
        ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hel _))
      _ = _ := by
        rw [←Nat.pow_add,←Nat.pow_mul]
        congr 1
        ring
  have hlt : (2+2*e)*l < m*r := by
    calc
      _ ≤ (2+2*e)*(3*r) := Nat.mul_le_mul_left _ h3
      _ = 3*(2+2*e)*r := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right hm hr
  exact (Nat.pow_lt_pow_right (show 1 < l by omega) hlt).not_ge hle

end Singmaster

end Src097

section Src098

namespace Singmaster

theorem large_residue_match {a b k l c d C q i j : ℕ}
    (hkl : k < l) (ha : c*a ≤ d*b + C*l) (hb : d*b ≤ c*a + C*l)
    (hi : i < k) (hj : j < l) (hq : (C+c+d)*l < q)
    (hqi : q ∣ a-i) (hqj : q ∣ b-j) : c*(a-i) = d*(b-j) := by
  have h₁ := Nat.mul_le_mul_left c (show i ≤ l by omega)
  have h₂ := Nat.mul_le_mul_left d hj.le
  have h₃ : q ∣ c*(a-i) := dvd_mul_of_dvd_right hqi _
  have h₄ : q ∣ d*(b-j) := dvd_mul_of_dvd_right hqj _
  rw [Nat.add_mul, Nat.add_mul] at hq
  rcases lt_trichotomy (c*(a-i)) (d*(b-j)) with h | h | h
  · have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub h₄ h₃)
    rw [Nat.mul_sub,Nat.mul_sub] at hle
    omega
  · exact h
  · have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub h₃ h₄)
    rw [Nat.mul_sub,Nat.mul_sub] at hle
    omega

theorem near_direction_bound {a b k l t c d C : ℕ}
    (hu : (a,k) ∈ half t) (hv : (b,l) ∈ half t)
    (hkl : k < l) (hbig : 4*l^2 ≤ b) (hc : 0 < c) (hd : 0 < d)
    (ha : c*a ≤ d*b + C*l) (hb : d*b ≤ c*a + C*l) :
    t ≤ b^(l/2+1) * ((C+c+d)*l).factorial := by
  classical
  let S := (Finset.range l).filter (fun j => ∃ i < k, c*(a-i) = d*(b-j))
  have hS : S.card ≤ l/2+1 := by
    apply matched_card_le hu hv hkl hbig hc hd
    intro j hj
    exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2⟩
  obtain ⟨hk,hak,hat⟩ := hu
  obtain ⟨hl,hbl,hbt⟩ := hv
  change 1 ≤ k at hk
  change 2*k ≤ a at hak
  change a.choose k = t at hat
  change 1 ≤ l at hl
  change 2*l ≤ b at hbl
  change b.choose l = t at hbt
  refine le_trans (exact_mass_bound (S := S) hl (by omega) hbt ?_)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hS))
  intro p hp
  rcases le_or_gt (p^t.factorization p) ((C+c+d)*l) with h | h
  · exact Or.inr h
  obtain ⟨hi,hqi⟩ := exact_prime_power_residue hk (by omega) hat hp
  obtain ⟨hj,hqj⟩ := exact_prime_power_residue hl (by omega) hbt hp
  exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,
    _,hi,large_residue_match hkl ha hb hi hj h hqi hqj⟩)

theorem rational_separation {m t a b k l c d C : ℕ}
    (h : Conflict m t (a,k) (b,l)) (hc : 0 < c) (hd : 0 < d)
    (hm : 3*(2+2*(C+c+d)) < m) :
    d*b + C*l < c*a ∨ c*a + C*l < d*b := by
  have hbig := conflict_row_large h (by omega)
  obtain ⟨hu,hv,hk,hkl,hp⟩ := h
  change m+2 ≤ k at hk
  change k < l at hkl
  change l^(m*l) ≤ t at hp
  have hbl : 2*l ≤ b := hv.2.1
  by_contra! hn
  have hbound := near_direction_bound hu hv hkl hbig hc hd hn.1 hn.2
  exact power_loss_impossible hbl hv.2.2 hp (by omega) (by omega) hm hbound

theorem direction_separation {m t a b k l C : ℕ} {c d : ℤ}
    (h : Conflict m t (a,k) (b,l)) (hc : c ≠ 0 ∨ d ≠ 0)
    (hm : 3*(2+2*(C+c.natAbs+d.natAbs)) < m) :
    C*l < (c*(a:ℤ)+d*(b:ℤ)).natAbs := by
  by_contra! hsmall
  have h₁ := Int.natAbs_sub_le (c*(a:ℤ)+d*(b:ℤ)) (d*(b:ℤ))
  have h₂ := Int.natAbs_sub_le (c*(a:ℤ)+d*(b:ℤ)) (c*(a:ℤ))
  rw [add_sub_cancel_right,Int.natAbs_mul,Int.natAbs_natCast,
    Int.natAbs_mul d,Int.natAbs_natCast] at h₁
  rw [add_sub_cancel_left,Int.natAbs_mul,Int.natAbs_natCast,
    Int.natAbs_mul c,Int.natAbs_natCast] at h₂
  have hbig := conflict_row_large h (by omega)
  have hkl : k < l := h.2.2.2.1
  have hk : m+2 ≤ k := h.2.2.1
  have hsep := separated_rows h.1 h.2.1 hkl hbig
  have hC : C*l < b := by
    have hlt := Nat.mul_lt_mul_of_pos_right (show C < l by omega) (show 0 < l by omega)
    rw [Nat.pow_two] at hbig
    omega
  by_cases hc' : c = 0
  · have hd := Int.natAbs_pos.mpr (hc.resolve_left (not_not.mpr hc'))
    have hle := Nat.mul_le_mul_right b hd
    rw [Nat.one_mul] at hle
    simp only [hc',Int.natAbs_zero,zero_mul] at h₂ hsmall
    omega
  by_cases hd' : d = 0
  · have hle := Nat.mul_le_mul_right a (Int.natAbs_pos.mpr hc')
    rw [Nat.one_mul] at hle
    simp only [hd',Int.natAbs_zero,zero_mul] at h₁ hsmall
    omega
  have hsep' := rational_separation h (Int.natAbs_pos.mpr hc') (Int.natAbs_pos.mpr hd') hm
  omega

theorem shifted_direction_nonzero {m t a b k l D u v i j : ℕ} {c d : ℤ}
    (h : Conflict m t (a,k) (b,l)) (hc : c ≠ 0 ∨ d ≠ 0)
    (hu : u ≤ D*l) (hv : v ≤ D*l) (hi : i ≤ D*l) (hj : j ≤ D*l)
    (hm : 3*(2+2*((c.natAbs+d.natAbs)*(2*D)+c.natAbs+d.natAbs)) < m) :
    c*((a:ℤ)+u)+d*((b:ℤ)+v) ≠ c*(i:ℤ)+d*(j:ℤ) := by
  intro he
  have hsep := direction_separation h hc hm
  have heq : c*(a:ℤ)+d*(b:ℤ) = c*((i:ℤ)-u)+d*((j:ℤ)-v) := by
    rw [mul_add, mul_add] at he
    rw [mul_sub, mul_sub]
    omega
  apply hsep.not_ge
  rw [heq]
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_mul, Int.natAbs_mul, Nat.add_mul, Nat.add_mul,
    Nat.mul_assoc c.natAbs, Nat.mul_assoc d.natAbs, Nat.mul_assoc 2]
  have h₁ := Int.natAbs_sub_le (i:ℤ) u
  have h₂ := Int.natAbs_sub_le (j:ℤ) v
  simp only [Int.natAbs_natCast] at h₁ h₂
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))

theorem bounded_direction_nonzero {m t a b k l D A u v i j : ℕ} {c d : ℤ}
    (h : Conflict m t (a,k) (b,l)) (hc : c ≠ 0 ∨ d ≠ 0)
    (hc' : c.natAbs ≤ A) (hd' : d.natAbs ≤ A)
    (hu : u ≤ D*l) (hv : v ≤ D*l) (hi : i ≤ D*l) (hj : j ≤ D*l)
    (hm : 3*(2+2*((A+A)*(2*D)+A+A)) < m) :
    c*((a:ℤ)+u)+d*((b:ℤ)+v) ≠ c*(i:ℤ)+d*(j:ℤ) := by
  have hprod := Nat.mul_le_mul_right (2*D) (Nat.add_le_add hc' hd')
  exact shifted_direction_nonzero h hc hu hv hi hj (by omega)

end Singmaster

end Src098

section Src099

open MvPolynomial
open scoped Classical
namespace Singmaster

def normalBox (A : ℕ) : Finset ℤ :=
  (Finset.range (2*A+1)).image (fun i : ℕ => (i:ℤ) - (A:ℤ))

noncomputable def normals (m n A : ℕ) : Finset (ℤ × ℤ) :=
  ((normalBox A) ×ˢ (normalBox A)).filter (fun z => Admissible m n A z.1 z.2)

theorem normalBox_mem {A : ℕ} {b : ℤ} (h : b.natAbs ≤ A) : b ∈ normalBox A := by
  refine Finset.mem_image.mpr ⟨(b+(A:ℤ)).toNat,Finset.mem_range.mpr ?_,?_⟩ <;> omega

theorem mem_normals {m n A : ℕ} {b d : ℤ} :
    (b,d) ∈ normals m n A ↔ Admissible m n A b d := by
  exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨normalBox_mem h.1,normalBox_mem h.2.1⟩,h⟩⟩

theorem normals_card_le (m n A : ℕ) :
    (normals m n A).card ≤ (2*A+1)^2 := by
  have h : (normalBox A).card ≤ 2*A+1 :=
    Finset.card_image_le.trans_eq (Finset.card_range _)
  rw [normals,Nat.pow_two]
  exact (Finset.card_filter_le ..).trans
    ((Finset.card_product ..).trans_le (Nat.mul_le_mul h h))

def truncOrder (A : ℕ) : ℕ := 2*A^2 + 1

def cost (A : ℕ) : ℕ := truncOrder A + (2*A+1)^2 * (A*A)

noncomputable def lineBlock (R : Type*) [CommRing R] (m n A : ℕ) (b d : ℤ) :
    MvPolynomial (Fin 2) R :=
  ∏ t ∈ normalValues m n b d,
    ((C (b:R) * X 0 + C (d:R) * X 1 - C (t:R)) ^ A)

noncomputable def allLines (R : Type*) [CommRing R] (m n A : ℕ) :
    MvPolynomial (Fin 2) R :=
  ∏ z ∈ normals m n A, lineBlock R m n A z.1 z.2

noncomputable def multiplier (R : Type*) [CommRing R] (m n A : ℕ) :
    MvPolynomial (Fin 2) R :=
  (∏ r ∈ Finset.range m, (X 0 - C (r:R))) ^ truncOrder A * allLines R m n A

theorem map_multiplier {S R : Type*} [CommRing S] [CommRing R] (f : S →+* R)
    (m n A : ℕ) :
    MvPolynomial.map f (multiplier S m n A) = multiplier R m n A := by
  simp only [multiplier,allLines,lineBlock,map_mul,map_prod,map_pow,map_sub,map_add,
    MvPolynomial.map_X,map_natCast,map_intCast]

variable (K : Type*) [Field K]

theorem lineBlock_eq (m n A : ℕ) (b d : ℤ) :
    lineBlock K m n A b d =
      ∏ t ∈ normalValues m n b d, line₂ (b:K) (d:K) (t:K) ^ A := rfl

theorem lineBlock_mem {m n A : ℕ} {b d : ℤ} (h : Admissible m n A b d) :
    lineBlock K m n A b d ∈ box K ((A*A)*m) ((A*A)*n) := by
  rw [lineBlock_eq]
  apply mem_box_iff.mpr
  constructor
  · apply (degreeOf_prod_le ..).trans
    by_cases hb : b = 0
    · have hdeg (t : ℤ) : (line₂ (b:K) (d:K) (t:K)^A).degreeOf 0 ≤ 0 := by
        apply (degreeOf_pow_le ..).trans
        simp [line₂_degree_left,hb]
      have hh := Finset.sum_le_card_nsmul (normalValues m n b d)
        (fun t => (line₂ (b:K) (d:K) (t:K)^A).degreeOf 0) 0 (fun t _ => hdeg t)
      exact hh.trans (by simp)
    · have hdeg (t : ℤ) : (line₂ (b:K) (d:K) (t:K)^A).degreeOf 0 ≤ A := by
        apply (degreeOf_pow_le ..).trans
        rw [line₂_degree_left]
        split <;> simp
      apply (Finset.sum_le_card_nsmul _ _ A (fun t _ => hdeg t)).trans
      rw [smul_eq_mul, Nat.mul_comm _ A, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (h.2.2.2.1 hb)
  · apply (degreeOf_prod_le ..).trans
    by_cases hd : d = 0
    · have hdeg (t : ℤ) : (line₂ (b:K) (d:K) (t:K)^A).degreeOf 1 ≤ 0 := by
        apply (degreeOf_pow_le ..).trans
        simp [line₂_degree_right,hd]
      have hh := Finset.sum_le_card_nsmul (normalValues m n b d)
        (fun t => (line₂ (b:K) (d:K) (t:K)^A).degreeOf 1) 0 (fun t _ => hdeg t)
      exact hh.trans (by simp)
    · have hdeg (t : ℤ) : (line₂ (b:K) (d:K) (t:K)^A).degreeOf 1 ≤ A := by
        apply (degreeOf_pow_le ..).trans
        rw [line₂_degree_right]
        split <;> simp
      apply (Finset.sum_le_card_nsmul _ _ A (fun t _ => hdeg t)).trans
      rw [smul_eq_mul, Nat.mul_comm _ A, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (h.2.2.2.2 hd)

theorem allLines_mem (m n A : ℕ) :
    allLines K m n A ∈ box K (((2*A+1)^2*(A*A))*m) (((2*A+1)^2*(A*A))*n) := by
  have hh (z : ℤ × ℤ) (hz : z ∈ normals m n A) :=
    mem_box_iff.mp (lineBlock_mem K (mem_normals.mp hz))
  rw [allLines]
  apply mem_box_iff.mpr
  constructor
  · apply (degreeOf_prod_le ..).trans
    apply (Finset.sum_le_card_nsmul _ _ ((A*A)*m) (fun z hz => (hh z hz).1)).trans
    rw [smul_eq_mul, Nat.mul_assoc ((2*A+1)^2)]
    exact Nat.mul_le_mul_right _ (normals_card_le m n A)
  · apply (degreeOf_prod_le ..).trans
    apply (Finset.sum_le_card_nsmul _ _ ((A*A)*n) (fun z hz => (hh z hz).2)).trans
    rw [smul_eq_mul, Nat.mul_assoc ((2*A+1)^2)]
    exact Nat.mul_le_mul_right _ (normals_card_le m n A)

theorem multiplier_mem (m n A : ℕ) :
    multiplier K m n A ∈ box K (cost A*m) (cost A*n) := by
  have h : (gridFactor K 0 m) ^ truncOrder A ∈ box K (truncOrder A*m) (truncOrder A*n) := by
    apply mem_box_iff.mpr
    constructor
    · apply (degreeOf_pow_le ..).trans
      rw [gridFactor_degree_self]
    · apply (degreeOf_pow_le ..).trans
      rw [gridFactor_degree_other K 0 1 m (by decide),Nat.mul_zero]
      exact Nat.zero_le _
  rw [cost,Nat.add_mul,Nat.add_mul]
  exact box_mul h (allLines_mem K m n A)

theorem multiplier_integral_degree (m n A : ℕ) :
    (multiplier ℤ m n A).degreeOf 0 ≤ cost A*m ∧
    (multiplier ℤ m n A).degreeOf 1 ≤ cost A*n := by
  have h := mem_box_iff.mp (multiplier_mem ℚ m n A)
  rw [← map_multiplier (Int.castRingHom ℚ),degreeOf_def,degreeOf_def,
    degrees_map_of_injective _ (Int.cast_injective (α := ℚ))] at h
  rw [degreeOf_def, degreeOf_def]
  exact h

theorem admissible_power_dvd {m n A e : ℕ} {b d t : ℤ}
    (h : Admissible m n A b d) (ht : t ∈ normalValues m n b d) (he : e ≤ A) :
    line₂ (b:K) (d:K) (t:K) ^ e ∣ allLines K m n A := by
  have h₁ : line₂ (b:K) (d:K) (t:K) ^ A ∣ lineBlock K m n A b d := by
    rw [lineBlock_eq]
    exact Finset.dvd_prod_of_mem (fun t : ℤ => line₂ (b:K) (d:K) (t:K) ^ A) ht
  have h₂ := Finset.dvd_prod_of_mem (fun z : ℤ × ℤ => lineBlock K m n A z.1 z.2)
    (mem_normals.mpr h)
  rw [allLines]
  exact (pow_dvd_pow (line₂ (b:K) (d:K) (t:K)) he).trans (h₁.trans h₂)

end Singmaster

end Src099

section Src100

namespace Singmaster

private theorem exists_avoid_submodules {K M ι : Type*} [Field K] [Infinite K]
    [AddCommGroup M] [Module K M] (W : Submodule K M)
    (U : ι → Submodule K M) (s : Finset ι)
    (h : ∀ i ∈ s, ∃ x ∈ W, x ∉ U i) :
    ∃ x ∈ W, ∀ i ∈ s, x ∉ U i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, W.zero_mem, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨x, hx, hxs⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨y, hy, hya⟩ := h a (Finset.mem_insert_self a s)
    let B (i : ι) : Set K := {t | x + t • y ∈ U i}
    have hB : ∀ i ∈ insert a s, (B i).Finite := by
      intro i hi
      by_cases hyi : y ∈ U i
      · have hi' : i ∈ s := by
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact (hya hyi).elim
          · exact hi'
        have h0 : B i = ∅ := by
          ext t
          refine ⟨fun ht => ?_, fun ht => ht.elim⟩
          have hm := (U i).sub_mem ht ((U i).smul_mem t hyi)
          rw [add_sub_cancel_right] at hm
          exact (hxs i hi' hm).elim
        simp [h0]
      · apply Set.Subsingleton.finite
        intro t ht u hu
        by_contra htu
        have H := (U i).sub_mem ht hu
        change (x + t • y) - (x + u • y) ∈ U i at H
        rw [add_sub_add_left_eq_sub, ← sub_smul] at H
        have H' := (U i).smul_mem (t-u)⁻¹ H
        rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr htu), one_smul] at H'
        exact hyi H'
    have hF : (⋃ i ∈ ((insert a s : Finset ι) : Set ι), B i).Finite :=
      (Finset.finite_toSet _).biUnion hB
    obtain ⟨t, ht⟩ := hF.exists_notMem
    refine ⟨x + t • y, W.add_mem hx (W.smul_mem t hy), ?_⟩
    intro i hi hm
    exact ht (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hm⟩⟩)

section Avoidance
variable {K A : Type*} [Field K] [Infinite K] [CommRing A] [IsDomain A] [Algebra K A]
    [UniqueFactorizationMonoid A]

theorem exists_isRelPrime_in_submodule {P : A} (h0 : P ≠ 0) {W : Submodule K A}
    (h : ∀ r : A, Irreducible r → r ∣ P → ∃ q ∈ W, ¬ r ∣ q) :
    ∃ Q ∈ W, IsRelPrime P Q := by
  classical
  let : StrongNormalizationMonoid A := UniqueFactorizationMonoid.strongNormalizationMonoid
  let s := (UniqueFactorizationMonoid.normalizedFactors P).toFinset
  let U (r : A) : Submodule K A := (Ideal.span ({r} : Set A)).restrictScalars K
  have hU (r q : A) : q ∈ U r ↔ r ∣ q := Ideal.mem_span_singleton
  obtain ⟨Q,hQ,havoid⟩ := exists_avoid_submodules W U s (fun r hr => by
    have hm : r ∈ UniqueFactorizationMonoid.normalizedFactors P := Multiset.mem_toFinset.mp hr
    obtain ⟨q,hq,hnot⟩ := h r (UniqueFactorizationMonoid.irreducible_of_normalized_factor _ hm)
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hm)
    exact ⟨q,hq,fun hu => hnot ((hU r q).mp hu)⟩)
  refine ⟨Q,hQ,(UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors h0).mpr ?_⟩
  intro r hrP hrQ hr
  obtain ⟨q,hq,ha⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
    h0 hr.irreducible hrP
  exact havoid q (Multiset.mem_toFinset.mpr hq) ((hU q Q).mpr (ha.dvd'.trans hrQ))

theorem exists_nonzero_isRelPrime_in_submodule {P : A} (h0 : P ≠ 0) {W : Submodule K A}
    (hP : P ∈ W) (h : ∀ r : A, Irreducible r → r ∣ P → ∃ q ∈ W, ¬ r ∣ q) :
    ∃ Q ∈ W, Q ≠ 0 ∧ IsRelPrime P Q := by
  obtain ⟨Q,hQ,hrel⟩ := exists_isRelPrime_in_submodule h0 h
  by_cases hq : Q = 0
  · subst Q
    exact ⟨P,hP,h0,(isRelPrime_zero_right.mp hrel).isRelPrime_left⟩
  · exact ⟨Q,hQ,hq,hrel⟩
end Avoidance

theorem exists_common_factor_and_primitive_family {A ι : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] [Fintype ι] [Nonempty ι] (F : ι → A)
    (hF : ∀ i, F i ≠ 0) :
    ∃ D : A, ∃ G : ι → A, (∀ i, F i = D * G i) ∧
      (∀ r, Irreducible r → ∃ i, ¬ r ∣ G i) := by
  classical
  let : StrongNormalizationMonoid A := UniqueFactorizationMonoid.strongNormalizationMonoid
  let := UniqueFactorizationMonoid.toNormalizedGCDMonoid A
  let D := Finset.univ.gcd F
  have hD (i : ι) : D ∣ F i := Finset.gcd_dvd (Finset.mem_univ i)
  have hD0 : D ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ne_zero_of_dvd_ne_zero (hF i) (hD i)
  choose G hG using hD
  refine ⟨D,G,hG,?_⟩
  intro r hr
  by_contra! hall
  have hd : D * r ∣ D := by
    apply Finset.dvd_gcd_iff.mpr
    intro i _
    rw [hG i, mul_dvd_mul_iff_left hD0]
    exact hall i
  have he : D*r ∣ D*1 := by simpa using hd
  rw [mul_dvd_mul_iff_left hD0] at he
  exact hr.not_isUnit (isUnit_of_dvd_one he)

end Singmaster

end Src100

section Src101

open Module MvPolynomial
namespace Singmaster

variable {K : Type*} [Field K]

theorem filtered_finrank {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (S : Submodule K V)
    [Module.Finite K S] :
    finrank K (S.map f) + finrank K ↥(S ⊓ LinearMap.ker f) = finrank K S := by
  have h := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype] at h
  exact h

theorem finite_of_exhaustion {V : Type*} [AddCommGroup V] [Module K V]
    (S : ℕ → Submodule K V) [∀ n, Module.Finite K (S n)]
    (hmono : Monotone S) (hex : ∀ v : V, ∃ n, v ∈ S n) (B : ℕ)
    (hB : ∀ n, finrank K (S n) ≤ B) : Module.Finite K V ∧ finrank K V ≤ B := by
  classical
  let P : ℕ → Prop := fun m => ∃ n, finrank K (S n) = m
  have hmax : P (Nat.findGreatest P B) := Nat.findGreatest_spec (hB 0) ⟨0,rfl⟩
  obtain ⟨n,hn⟩ := hmax
  have hle (m : ℕ) : finrank K (S m) ≤ finrank K (S n) := by
    rw [hn]
    exact Nat.le_findGreatest (hB m) (show P _ from ⟨m,rfl⟩)
  have hsurj : Function.Surjective (S n).subtype := by
    intro v
    obtain ⟨m,hm⟩ := hex v
    have hs : S n = S (max n m) :=
      Submodule.eq_of_le_of_finrank_le (hmono (le_max_left _ _)) (hle _)
    have hv : v ∈ S n := hs.symm ▸ (hmono (le_max_right n m) hm)
    exact ⟨⟨v,hv⟩,rfl⟩
  exact ⟨Module.Finite.of_surjective _ hsurj,
    (LinearMap.finrank_le_finrank_of_surjective hsurj).trans (hB n)⟩

variable {P Q : MvPolynomial (Fin 2) K}

theorem intersection_multiples_le (hp : P ≠ 0) (hq : Q ≠ 0)
    (hrel : IsRelPrime P Q) (u v : ℕ) :
    multiples P (Q.degreeOf 0+u) (Q.degreeOf 1+v) ⊓
      multiples Q (P.degreeOf 0+u) (P.degreeOf 1+v) ≤ multiples (P*Q) u v := by
  intro H hH
  have hbox := multiples_le_box P _ _ hH.1
  obtain ⟨R,_,hR⟩ := mem_multiples_iff.mp hH.1
  obtain ⟨S,_,hS⟩ := mem_multiples_iff.mp hH.2
  obtain ⟨T,hT⟩ := hrel.mul_dvd (show P ∣ H from ⟨R,hR.symm⟩)
    (show Q ∣ H from ⟨S,hS.symm⟩)
  refine mem_multiples_iff.mpr ⟨T,box_of_mul_mem (mul_ne_zero hp hq) ?_,hT.symm⟩
  rw [← hT,degreeOf_mul_eq hp hq,degreeOf_mul_eq hp hq,add_assoc,add_assoc]
  exact hbox

theorem multiples_le_ker {I : Ideal (MvPolynomial (Fin 2) K)} (hP : P ∈ I)
    (u v : ℕ) : multiples P u v ≤ LinearMap.ker (Ideal.Quotient.mkₐ K I).toLinearMap := by
  intro H hH
  obtain ⟨R,_,rfl⟩ := mem_multiples_iff.mp hH
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_right R hP)

set_option maxHeartbeats 500000 in
theorem filtered_bezout {I : Ideal (MvPolynomial (Fin 2) K)}
    (hp : P ≠ 0) (hq : Q ≠ 0) (hrel : IsRelPrime P Q)
    (hP : P ∈ I) (hQ : Q ∈ I) (u v : ℕ) :
    finrank K ((box K (P.degreeOf 0+(Q.degreeOf 0+u))
      (P.degreeOf 1+(Q.degreeOf 1+v))).map (Ideal.Quotient.mkₐ K I).toLinearMap) ≤
      P.degreeOf 0 * Q.degreeOf 1 + P.degreeOf 1 * Q.degreeOf 0 := by
  let A := multiples P (Q.degreeOf 0+u) (Q.degreeOf 1+v)
  let B := multiples Q (P.degreeOf 0+u) (P.degreeOf 1+v)
  let S := box K (P.degreeOf 0+(Q.degreeOf 0+u)) (P.degreeOf 1+(Q.degreeOf 1+v))
  let f := (Ideal.Quotient.mkₐ K I).toLinearMap
  have hab : A ⊔ B ≤ S ⊓ LinearMap.ker f := by
    apply sup_le
    · exact le_inf (multiples_le_box P _ _) (multiples_le_ker hP _ _)
    · apply le_inf _ (multiples_le_ker hQ _ _)
      dsimp [S]
      rw [add_left_comm (P.degreeOf 0),add_left_comm (P.degreeOf 1)]
      exact multiples_le_box Q _ _
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hmeet : finrank K ↥(A ⊓ B) ≤ (u+1)*(v+1) :=
    (Submodule.finrank_mono (intersection_multiples_le hp hq hrel u v)).trans_eq
      (finrank_multiples (mul_ne_zero hp hq) u v)
  have hsup := Submodule.finrank_mono hab
  have hmain := filtered_finrank f S
  have hA : finrank K A = (Q.degreeOf 0+u+1)*(Q.degreeOf 1+v+1) :=
    finrank_multiples hp _ _
  have hB : finrank K B = (P.degreeOf 0+u+1)*(P.degreeOf 1+v+1) :=
    finrank_multiples hq _ _
  have hS : finrank K S =
      (P.degreeOf 0+(Q.degreeOf 0+u)+1)*(P.degreeOf 1+(Q.degreeOf 1+v)+1) :=
    finrank_box K _ _
  change finrank K (S.map f) ≤ _
  nlinarith only [hsum,hmeet,hsup,hmain,hA,hB,hS]

theorem affine_bezout {I : Ideal (MvPolynomial (Fin 2) K)}
    (hp : P ≠ 0) (hq : Q ≠ 0) (hrel : IsRelPrime P Q)
    (hP : P ∈ I) (hQ : Q ∈ I) :
    Module.Finite K (MvPolynomial (Fin 2) K ⧸ I) ∧
    finrank K (MvPolynomial (Fin 2) K ⧸ I) ≤
      P.degreeOf 0 * Q.degreeOf 1 + P.degreeOf 1 * Q.degreeOf 0 := by
  let S (n : ℕ) := (box K (P.degreeOf 0+(Q.degreeOf 0+n))
    (P.degreeOf 1+(Q.degreeOf 1+n))).map (Ideal.Quotient.mkₐ K I).toLinearMap
  apply finite_of_exhaustion S _ _ _ (fun n => filtered_bezout hp hq hrel hP hQ n n)
  · intro m n hmn
    exact Submodule.map_mono (box_mono (by omega) (by omega))
  · intro x
    obtain ⟨H,rfl⟩ := Ideal.Quotient.mkₐ_surjective K I x
    refine ⟨H.degreeOf 0 + H.degreeOf 1, Submodule.mem_map.mpr ⟨H,?_,rfl⟩⟩
    exact mem_box_iff.mpr ⟨by omega,by omega⟩

theorem residual_colength [Infinite K] {ι : Type*} [Nonempty ι] (u v : ℕ)
    (G : ι → MvPolynomial (Fin 2) K) (hg : ∀ i, G i ≠ 0)
    (hb : ∀ i, G i ∈ box K u v)
    (hr : ∀ r, Irreducible r → ∃ i, ¬ r ∣ G i) :
    Module.Finite K (MvPolynomial (Fin 2) K ⧸ Ideal.span (Set.range G)) ∧
    finrank K (MvPolynomial (Fin 2) K ⧸ Ideal.span (Set.range G)) ≤ 2*u*v := by
  let I := Ideal.span (Set.range G)
  let W := box K u v ⊓ (I.restrictScalars K)
  have hmem (i : ι) : G i ∈ W :=
    ⟨hb i, Ideal.subset_span (Set.mem_range_self i)⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨Q,hQ,hq,hrel⟩ := exists_nonzero_isRelPrime_in_submodule (hg i) (hmem i)
    (by
      intro r hir _
      obtain ⟨j,hj⟩ := hr r hir
      exact ⟨G j,hmem j,hj⟩)
  have hI : G i ∈ I := (hmem i).2
  have hJ : Q ∈ I := hQ.2
  obtain ⟨hfin,hbound⟩ := affine_bezout (hg i) hq hrel hI hJ
  obtain ⟨hi₁,hi₂⟩ := mem_box_iff.mp (hb i)
  obtain ⟨hq₁,hq₂⟩ := mem_box_iff.mp hQ.1
  refine ⟨hfin,hbound.trans ?_⟩
  calc
    _ ≤ u*v + v*u := Nat.add_le_add (Nat.mul_le_mul hi₁ hq₂) (Nat.mul_le_mul hi₂ hq₁)
    _ = 2*u*v := by ring

theorem factor_and_bound [Infinite K] {ι : Type*} [Fintype ι] [Nonempty ι] (u v : ℕ)
    (F : ι → MvPolynomial (Fin 2) K) (hf : ∀ i, F i ≠ 0)
    (hb : ∀ i, F i ∈ box K u v) :
    ∃ D : MvPolynomial (Fin 2) K, ∃ G : ι → MvPolynomial (Fin 2) K,
      (∀ i, F i = D * G i) ∧
      Module.Finite K (MvPolynomial (Fin 2) K ⧸ Ideal.span (Set.range G)) ∧
      finrank K (MvPolynomial (Fin 2) K ⧸ Ideal.span (Set.range G)) ≤ 2*u*v := by
  obtain ⟨D,G,hG,hr⟩ := exists_common_factor_and_primitive_family F hf
  refine ⟨D,G,hG, residual_colength u v G ?_ ?_ hr⟩
  · intro i hi
    exact hf i (by rw [hG,hi,mul_zero])
  · intro i
    exact box_of_dvd (hf i) ⟨D,(hG i).trans (mul_comm _ _)⟩ (hb i)

end Singmaster

end Src101

section Src102

namespace Singmaster
open MvPolynomial
open scoped BigOperators Pointwise

variable {K : Type*} [Field K]

noncomputable def gridShifts (m n : ℕ) (B : MvPolynomial (Fin 2) K) :
    Fin (3*m) × Fin (3*n) → MvPolynomial (Fin 2) K :=
  fun h => shift₂ (h.1.val:K) (h.2.val:K) B

theorem pointIdeal_isMaximal (x y : K) : (pointIdeal x y).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  intro a
  exact ⟨C a, eval_C _⟩

theorem gridFactor_mem_pointIdeal {m : ℕ} (r : Fin m) (y : K) :
    gridFactor K 0 m ∈ pointIdeal (r.val:K) y := by
  rw [mem_pointIdeal, gridFactor, map_prod]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr r.isLt)
  simp

theorem exists_shifted_residual_ideal {m n c M : ℕ}
    {B D : MvPolynomial (Fin 2) K} {G : Fin m × Fin n → MvPolynomial (Fin 2) K}
    (hG : ∀ i, shift₂ (i.1.val:K) (i.2.val:K) (shift₂ (m:K) (n:K) B) = D * G i)
    (z r : Fin m × Fin n)
    (hJ : (pointIdeal (z.1.val:K) (z.2.val:K))^c ≤
      Ideal.span (Set.range G) ⊔ (pointIdeal (z.1.val:K) (z.2.val:K))^M) :
    let Q := shift₂ ((z.1.val:K) - r.1.val) ((z.2.val:K) - r.2.val)
    ∃ J : Ideal (MvPolynomial (Fin 2) K),
      (pointIdeal (r.1.val:K) (r.2.val:K))^c ≤
        J ⊔ (pointIdeal (r.1.val:K) (r.2.val:K))^M ∧
      Ideal.span ({Q D} : Set _) * J ≤ Ideal.span (Set.range (gridShifts m n B)) := by
  dsimp only
  let Q := shift₂ ((z.1.val:K) - r.1.val) ((z.2.val:K) - r.2.val)
  let f := Q.toRingEquiv.toRingHom
  let I := pointIdeal (r.1.val:K) (r.2.val:K)
  let I' := pointIdeal (z.1.val:K) (z.2.val:K)
  let J := (Ideal.span (Set.range G)).map f
  have hI : I.comap f = I' := by
    dsimp only [I,I',f,Q]
    rw [comap_shift₂_pointIdeal]
    congr 1 <;> ring_nf
  have hm : I'.map f = I := by
    rw [← hI]
    exact Ideal.map_comap_of_surjective f Q.surjective I
  refine ⟨J, ?_, ?_⟩
  · have hh := Ideal.map_mono (f := f) hJ
    change (I'^c).map f ≤ ((Ideal.span (Set.range G)) ⊔ I'^M).map f at hh
    rwa [Ideal.map_sup, Ideal.map_pow, Ideal.map_pow, hm] at hh
  · change Ideal.span ({Q D} : Set _) * (Ideal.span (Set.range G)).map f ≤ _
    rw [Ideal.map_span, Ideal.span_mul_span]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨x,hx,y,hy,rfl⟩
    obtain rfl := Set.mem_singleton_iff.mp hx
    obtain ⟨_,⟨i,rfl⟩,rfl⟩ := hy
    have he : Q D * f (G i) = Q (D * G i) := (map_mul Q D (G i)).symm
    change Q D * f (G i) ∈ Ideal.span (Set.range (gridShifts m n B))
    rw [he, ← hG i]
    apply Ideal.subset_span
    refine ⟨(⟨z.1.val+i.1.val+m-r.1.val, by have := z.1.isLt; have := i.1.isLt; omega⟩,
      ⟨z.2.val+i.2.val+n-r.2.val, by have := z.2.isLt; have := i.2.isLt; omega⟩), ?_⟩
    have h₀ : r.1.val ≤ z.1.val+i.1.val+m := by have := r.1.isLt; omega
    have h₁ : r.2.val ≤ z.2.val+i.2.val+n := by have := r.2.isLt; omega
    dsimp [gridShifts,Q]
    rw [shift₂_add, shift₂_add, Nat.cast_sub h₀, Nat.cast_sub h₁]
    push_cast
    congr 1 <;> ring_nf

end Singmaster

end Src102

section Src103

namespace Singmaster

variable {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]

private theorem exists_dvd_mul_outside {I : Ideal A} (hI : I.IsPrime) {D V : A}
    (hD : D ≠ 0)
    (h : ∀ r, Irreducible r → r ∈ I → ∀ e : ℕ, 0 < e → r^e ∣ D → r^e ∣ V) :
    ∃ H : A, H ∉ I ∧ D ∣ H * V := by
  classical
  by_cases hV : V = 0
  · exact ⟨1, (fun h1 => hI.ne_top ((Ideal.eq_top_iff_one I).mpr h1)), by simp [hV]⟩
  let : StrongNormalizationMonoid A := UniqueFactorizationMonoid.strongNormalizationMonoid
  let s := UniqueFactorizationMonoid.normalizedFactors D
  let a := s.filter (fun r => r ∈ I)
  let b := s.filter (fun r => r ∉ I)
  have ha : ∀ r ∈ a, r ∈ s := fun _ hr => (Multiset.mem_filter.mp hr).1
  have hapos : ∀ r ∈ a, Irreducible r := fun r hr =>
    UniqueFactorizationMonoid.irreducible_of_normalized_factor r (ha r hr)
  have hb : b.prod ∉ I := by
    have hh (m : Multiset A) : (∀ r ∈ m, r ∉ I) → m.prod ∉ I := by
      induction m using Multiset.induction_on with
      | empty =>
        intro _ h1
        exact hI.ne_top ((Ideal.eq_top_iff_one I).mpr (by simpa using h1))
      | cons q m ih =>
        rw [Multiset.prod_cons]
        intro hb' ht
        rcases hI.mem_or_mem ht with hq | hbmem
        · exact hb' q (Multiset.mem_cons_self _ _) hq
        · exact ih (fun r hr => hb' r (Multiset.mem_cons_of_mem hr)) hbmem
    exact hh b (fun _ hr => (Multiset.mem_filter.mp hr).2)
  have hadd : a + b = s := by
    exact Multiset.filter_add_not (fun r => r ∈ I) s
  have ha0 : a.prod ≠ 0 := Multiset.prod_ne_zero fun hz => (hapos 0 hz).ne_zero rfl
  have hfac : UniqueFactorizationMonoid.normalizedFactors a.prod = a := by
    rw [UniqueFactorizationMonoid.normalizedFactors_prod_eq a hapos]
    refine (Multiset.map_congr rfl ?_).trans (Multiset.map_id a)
    intro r hr
    exact UniqueFactorizationMonoid.normalize_normalized_factor r (ha r hr)
  have had : a.prod ∣ V := by
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors ha0 hV,
      hfac, Multiset.le_iff_count]
    intro r
    by_cases hr : r ∈ a
    · have hir := hapos r hr
      have hn := UniqueFactorizationMonoid.normalize_normalized_factor r (ha r hr)
      have hrs : r ∈ s := ha r hr
      have hrI := (Multiset.mem_filter.mp hr).2
      have hcount : a.count r = s.count r := Multiset.count_filter_of_pos hrI
      have hd : r ^ (a.count r) ∣ D := by
        apply pow_dvd_iff_le_emultiplicity.mpr
        rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hir hD, hn, hcount]
      have hv := h r hir hrI (a.count r) (Multiset.count_pos.mpr hr) hd
      have hv' := pow_dvd_iff_le_emultiplicity.mp hv
      rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hir hV, hn] at hv'
      exact ENat.natCast_le_natCast.mp hv'
    · simp [Multiset.count_eq_zero_of_notMem hr]
  refine ⟨b.prod,hb,?_⟩
  have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hD
  change Associated s.prod D at hassoc
  rw [← hadd, Multiset.prod_add, mul_comm] at hassoc
  exact hassoc.dvd'.trans (mul_dvd_mul_left _ had)

theorem mem_span_singleton_sup_pow_of_local_divisibility (I : Ideal A) (hI : I.IsMaximal)
    {D V : A} (hD : D ≠ 0)
    (h : ∀ r, Irreducible r → r ∈ I → ∀ e : ℕ, 0 < e → r^e ∣ D → r^e ∣ V)
    (M : ℕ) : V ∈ Ideal.span ({D} : Set A) ⊔ I^M := by
  obtain ⟨H,hH,hHV⟩ := exists_dvd_mul_outside hI.isPrime hD h
  have ht : Ideal.span ({H} : Set A) ⊔ I = ⊤ := by
    by_contra hne
    have he := hI.eq_of_le hne (show I ≤ Ideal.span ({H} : Set A) ⊔ I from le_sup_right)
    apply hH
    rw [he]
    exact (show Ideal.span ({H} : Set A) ≤ Ideal.span ({H} : Set A) ⊔ I from le_sup_left)
      (Ideal.subset_span (by simp))
  have htM := Ideal.sup_pow_eq_top (n := M) ht
  have h1 : (1 : A) ∈ Ideal.span ({H} : Set A) ⊔ I^M := by rw [htM]; simp
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp h1
  have hAV : a * V ∈ Ideal.span ({D} : Set A) := by
    rw [Ideal.mem_span_singleton] at ha ⊢
    exact hHV.trans (mul_dvd_mul_right ha V)
  have hBV : b * V ∈ I^M := Ideal.mul_mem_right V _ hb
  have he : a * V + b * V = V := by rw [← add_mul, hab, one_mul]
  exact Submodule.mem_sup.mpr ⟨_,hAV,_,hBV,he⟩

theorem mul_mem_span_mul_sup_pow_of_local_divisibility (I J : Ideal A) (hI : I.IsMaximal)
    {D V W : A} (hD : D ≠ 0)
    (h : ∀ r, Irreducible r → r ∈ I → ∀ e : ℕ, 0 < e → r^e ∣ D → r^e ∣ V)
    {c M : ℕ} (hW : W ∈ I^c) (hJ : I^c ≤ J ⊔ I^M) :
    W * V ∈ Ideal.span ({D} : Set A) * J ⊔ I^M := by
  have hv := mem_span_singleton_sup_pow_of_local_divisibility I hI hD h M
  have hp := Ideal.mul_mem_mul hv (hJ hW)
  rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup] at hp
  have he : (Ideal.span ({D} : Set A) * J ⊔ Ideal.span ({D} : Set A) * I^M) ⊔
      (I^M * J ⊔ I^M * I^M) ≤ Ideal.span ({D} : Set A) * J ⊔ I^M :=
    sup_le (sup_le le_sup_left (Ideal.mul_le_right.trans le_sup_right))
      (sup_le (Ideal.mul_le_left.trans le_sup_right) (Ideal.mul_le_left.trans le_sup_right))
  simpa [mul_comm V W] using he hp

end Singmaster

end Src103
