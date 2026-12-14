import Conjectures.Goldbach.Ogp12SieveShift.SsLocal
import Conjectures.Goldbach.Ogp12FiPrimes.Core

namespace Conjectures.Goldbach.Ogp12SieveShift_aux

open Finset Filter Topology Ogp12ErdosTotal_aux
noncomputable section

open Ogp12FiPrimes_aux (primeMass primeIntegral primeMain primeErr)
open Ogp12FiWeighted_aux (mem_pairs normSq_eq)

open scoped Classical

def ssA (c : ℤ) (X : ℕ) : Finset ℕ := (Icc 2 X).filter fun p =>
  p.Prime ∧ (∃ u v : ℕ, Nat.Prime u ∧ p = u^2 + v^2) ∧ c.natAbs < p

def ssN (c : ℤ) (p : ℕ) := ((p:ℤ)-c).toNat

lemma ssA_mem {c : ℤ} {X p : ℕ} : p ∈ ssA c X ↔
    p ≤ X ∧ p.Prime ∧ (∃ u v : ℕ, Nat.Prime u ∧ p = u^2 + v^2) ∧ c.natAbs < p := by
  rw [ssA, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.1.two_le, h.1⟩, h.2⟩⟩

lemma ssN_pos {c : ℤ} {X p : ℕ} (hp : p ∈ ssA c X) : 0 < ssN c p := by
  have := (ssA_mem.mp hp).2.2.2
  unfold ssN
  omega

lemma ssN_cast {c : ℤ} {X p : ℕ} (hp : p ∈ ssA c X) :
    (ssN c p : ℤ) = (p : ℤ) - c := by
  have := (ssA_mem.mp hp).2.2.2
  exact Int.toNat_of_nonneg (by omega)

lemma ssN_le {c : ℤ} {X p : ℕ} (hp : p ∈ ssA c X) :
    ssN c p ≤ X + c.natAbs := by
  have := (ssA_mem.mp hp).1
  unfold ssN
  omega

lemma ssN_inj (c : ℤ) (X : ℕ) : Set.InjOn (ssN c) ↑(ssA c X) := by
  intro a ha b hb he
  have h := congrArg (Nat.cast : ℕ → ℤ) he
  rw [ssN_cast ha, ssN_cast hb] at h
  omega

lemma ssN_dvd {c : ℤ} {p d X : ℕ} (hp : p ∈ ssA c X) (hd : 0 < d) :
    d ∣ ssN c p ↔ p % d = ssRes c d % d := by
  rw [Nat.mod_eq_of_lt (ssRes_lt c hd)]
  have h : ((d:ℤ) ∣ (ssN c p:ℤ)) ↔ ((p % d:ℕ) : ℤ) = (ssRes c d : ℤ) := by
    rw [ssN_cast hp, Int.natCast_emod, ssRes_cast c hd, ← Int.modEq_iff_dvd]
    exact ⟨fun he => he.symm, fun he => (show (p:ℤ) ≡ c [ZMOD (d:ℤ)] from he).symm⟩
  exact_mod_cast h

def ssRaw (X d a : ℕ) : Finset ℕ :=
  (((pairs X d a).filter (fun z => Nat.Prime z.1 ∧ Nat.Prime (form z.1 z.2.natAbs))).image
    (fun z => form z.1 z.2.natAbs))

lemma ssRaw_mem {X d a p : ℕ} :
    p ∈ ssRaw X d a ↔ p ≤ X ∧ p.Prime ∧ (∃ u v : ℕ, Nat.Prime u ∧ p = u^2 + v^2) ∧
      p % d = a % d := by
  unfold ssRaw
  constructor
  · intro h
    obtain ⟨⟨u,v⟩, hz, rfl⟩ := mem_image.mp h
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hz
    obtain ⟨_,hn,he⟩ := mem_pairs.mp h1
    rw [Nat.floor_natCast] at hn
    exact ⟨hn,h3,⟨u,v.natAbs,h2,by simp [form]⟩,he⟩
  · rintro ⟨h1,h2,⟨u,v,hu,rfl⟩,he⟩
    refine mem_image.mpr ⟨(u,(v:ℤ)),mem_filter.mpr ⟨mem_pairs.mpr
      ⟨hu.pos,?_,?_⟩,hu,?_⟩,?_⟩
    · simpa [normSq_eq] using h1
    · simpa [normSq_eq] using he
    · simpa [form] using h2
    · simp [form]

lemma ssCount_eq {d : ℕ} (hd : 0 < d) (c : ℤ) (X : ℕ) :
    ((ssA c X).filter fun p => d ∣ ssN c p) =
      (ssRaw X d (ssRes c d)).filter (fun p => c.natAbs < p) := by
  ext p
  simp only [mem_filter, ssRaw_mem]
  constructor
  · rintro ⟨ha,hb⟩
    obtain ⟨h1,h2,h3,h4⟩ := ssA_mem.mp ha
    exact ⟨⟨h1,h2,h3,(ssN_dvd ha hd).mp hb⟩,h4⟩
  · rintro ⟨⟨h1,h2,h3,h4⟩,hh⟩
    have ha : p ∈ ssA c X := ssA_mem.mpr ⟨h1,h2,h3,hh⟩
    exact ⟨ha,(ssN_dvd ha hd).mpr h4⟩

def ssBase (X : ℕ) := psi 1 * primeIntegral X

def ssE (c : ℤ) (X d : ℕ) :=
  |(((ssA c X).filter (fun p => d ∣ ssN c p)).card : ℝ) -
    ssBase X * law (ssRes c d) d|

lemma ssE_le {d : ℕ} (hd : 0 < d) (c : ℤ) (X : ℕ) :
    ssE c X d ≤ primeErr X d (ssRes c d) + (c.natAbs + 1 : ℝ) := by
  let A := ssRaw X d (ssRes c d)
  have hA : primeMass X d (ssRes c d) = A.card := rfl
  have hB : ssBase X * law (ssRes c d) d = primeMain X d (ssRes c d) := by
    change psi 1 * primeIntegral X * (density d (ssRes c d) / psi 1) =
      density d (ssRes c d) * primeIntegral X
    have h := psi_one.1
    field_simp
  have hs : (A.filter fun p => ¬c.natAbs < p) ⊆ range (c.natAbs+1) :=
    fun p h => mem_range.mpr (by have := (mem_filter.mp h).2; omega)
  have ht := card_le_card hs
  rw [card_range] at ht
  have hu := card_filter_add_card_filter_not (s := A) (fun p => c.natAbs < p)
  have hv : |((A.filter fun p => c.natAbs < p).card : ℝ) - A.card| ≤ c.natAbs + (1 : ℝ) := by
    rw [← hu, Nat.cast_add, show ∀ a b : ℝ, a - (a + b) = -b from fun a b => by ring, abs_neg, Nat.abs_cast]
    exact_mod_cast ht
  rw [ssE, ssCount_eq hd, hB, primeErr, hA]
  exact (abs_sub_le _ (A.card:ℝ) _).trans (by rw [add_comm]; exact add_le_add le_rfl hv)

end
end Conjectures.Goldbach.Ogp12SieveShift_aux
