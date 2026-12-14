import Conjectures.Goldbach.Ogp12SieveShift.SsBasis

namespace Conjectures.Goldbach.Ogp12SieveEven_aux

open Finset Filter Topology Ogp12ErdosTotal_aux Ogp12SieveShift_aux
open scoped Classical
noncomputable section

open Ogp12FiPrimes_aux (primeMass primeMain primeErr primeIntegral)

def seA (X : ℕ) := (ssA 1 X).filter fun p => p < X

def seN (X p : ℕ) := X-p

def seE (X d : ℕ) :=
  |(((seA X).filter (fun p => d ∣ seN X p)).card : ℝ) -
    ssBase X * law (ssRes X d) d|

def seTail (X : ℕ) (D : ℝ) :=
  ∑ d ∈ Icc 1 ⌊D⌋₊, tau d * seE X d

lemma seA_mem {X p : ℕ} : p ∈ seA X ↔
    p ≤ X ∧ p.Prime ∧ (∃ u v : ℕ, Nat.Prime u ∧ p = u^2 + v^2) ∧ p < X := by
  rw [seA, mem_filter, ssA_mem]
  change (_ ∧ _ ∧ _ ∧ 1 < p) ∧ _ ↔ _
  constructor
  · rintro ⟨⟨hx,hp,hu,_⟩,he⟩
    exact ⟨hx,hp,hu,he⟩
  · rintro ⟨hx,hp,hu,he⟩
    exact ⟨⟨hx,hp,hu,hp.one_lt⟩,he⟩

lemma seN_pos {X p : ℕ} (hp : p ∈ seA X) : 0 < seN X p :=
  Nat.sub_pos_of_lt (seA_mem.mp hp).2.2.2

lemma seN_cast {X p : ℕ} (hp : p ∈ seA X) : (seN X p : ℤ) = (X : ℤ)-p :=
  Nat.cast_sub (seA_mem.mp hp).1

lemma seN_le {X p : ℕ} (_ : p ∈ seA X) : seN X p ≤ X := Nat.sub_le _ _

lemma seN_inj (X : ℕ) : Set.InjOn (seN X) ↑(seA X) := by
  intro a ha b hb he
  have h1 := seN_cast ha
  have h2 := seN_cast hb
  omega

lemma seN_dvd {p d X : ℕ} (hp : p ∈ seA X) (hd : 0 < d) :
    d ∣ seN X p ↔ p % d = ssRes X d % d := by
  rw [Nat.mod_eq_of_lt (ssRes_lt X hd)]
  have h : ((d:ℤ) ∣ (seN X p:ℤ)) ↔ ((p % d:ℕ) : ℤ) = (ssRes X d : ℤ) := by
    rw [seN_cast hp, Int.natCast_emod, ssRes_cast X hd, ← Int.modEq_iff_dvd]
    rfl
  exact_mod_cast h

lemma seCount_eq {X d : ℕ} (hx : 2 < X) (he : Even X) (hd : 0 < d) :
    ((seA X).filter fun p => d ∣ seN X p) = ssRaw X d (ssRes X d) := by
  ext p
  rw [mem_filter, ssRaw_mem]
  constructor
  · rintro ⟨ha,hb⟩
    obtain ⟨h1,h2,h3,_⟩ := seA_mem.mp ha
    exact ⟨h1,h2,h3,(seN_dvd ha hd).mp hb⟩
  · rintro ⟨h1,h2,h3,h4⟩
    have hp : p < X := h1.lt_of_ne (by
      rintro rfl
      rcases h2.eq_two_or_odd with hv | hv
      · omega
      · rw [Nat.even_iff] at he
        omega)
    have ha : p ∈ seA X := seA_mem.mpr ⟨h1,h2,h3,hp⟩
    exact ⟨ha,(seN_dvd ha hd).mpr h4⟩

lemma seE_eq {X d : ℕ} (hx : 2 < X) (he : Even X) (hd : 0 < d) :
    seE X d = primeErr X d (ssRes X d) := by
  have hB : ssBase X * law (ssRes X d) d = primeMain X d (ssRes X d) := by
    change psi 1 * primeIntegral X * (density d (ssRes X d) / psi 1) =
      density d (ssRes X d) * primeIntegral X
    have h := psi_one.1
    field_simp
  rw [seE,seCount_eq hx he hd,hB]
  rfl

end
end Conjectures.Goldbach.Ogp12SieveEven_aux
