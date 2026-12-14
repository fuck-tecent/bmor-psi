import Conjectures.Erdos.Ms19PortraitGap.Places

/-!
A dyadic test for a return through the critical point. It suffices to
work at one valuation above 2, even if the ground field has positive
transcendence degree.
-/

namespace Portrait
open IsLocalRing

section

lemma above_two (K : Type) [Field K] [CharZero K] :
    ∃ O : ValuationSubring K, (2 : ResidueField O) = 0 := by
  let A := (Int.castRingHom K).range
  have h : Ideal.span ({2} : Set A) ≠ ⊤ := by
    rw [Ne,Ideal.span_singleton_eq_top]
    intro hu
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hu
    obtain ⟨k,hk⟩ := b.property
    have h' : (2:K) * (k:K) = 1 := by
      change (k:K) = (b:K) at hk
      rw [hk]
      have e := congrArg A.subtype hb
      rw [map_mul,map_ofNat,map_one] at e
      exact e
    have : 2*k = 1 := by exact_mod_cast h'
    omega
  obtain ⟨O,_,he⟩ := Ideal.image_subset_nonunits_valuationSubring (A := A) _ h
  have hh : (2:K) ∈ O.nonunits := by
    apply he
    exact ⟨2,Ideal.subset_span rfl,map_ofNat _ _⟩
  refine ⟨O,?_⟩
  have hr : residue O 2 = 0 := (residue_eq_zero_iff _).mpr
    ((O.valuation_lt_one_iff _).mpr (by
      have := O.mem_nonunits_iff.mp hh
      change O.valuation (O.subtype 2) < 1
      rw [map_ofNat]
      exact this))
  simpa only [map_ofNat] using hr

variable {k : Type} [Field k]

def tailJac {R : Type} [CommRing R] (x y : ℕ → R) (n t : ℕ) :=
  drive x n - (mult x n - 1) * drive y t

def halfJac {R : Type} [CommRing R] (x y : ℕ → R) (n t : ℕ) :=
  1 + y t * drive y t + x n * (drive x n - mult x n * drive y (t+1))

lemma twice_half {R : Type} [CommRing R] (x y : ℕ → R) (n t : ℕ) :
    tailJac x y (n+1) (t+1) = 2 * halfJac x y n t := by
  rw [tailJac,halfJac,drive,drive,mult_succ]
  ring

lemma map_tailJac {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (x y : ℕ → R) (n t : ℕ) :
    f (tailJac x y n t) = tailJac (f ∘ x) (f ∘ y) n t := by
  simp [tailJac,map_drive,map_mult]

lemma map_halfJac {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (x y : ℕ → R) (n t : ℕ) :
    f (halfJac x y n t) = halfJac (f ∘ x) (f ∘ y) n t := by
  simp [halfJac,map_drive,map_mult]

lemma dyadic_half (h2 : (2:k) = 0) {x y : ℕ → k} {t n : ℕ}
    (hit : y t * mult y t = 0) (same : x n^2 = y t^2) :
    halfJac x y n t = 1 := by
  have minus (a : k) : -a = a := by
    apply neg_eq_iff_add_eq_zero.mpr
    rw [← two_mul,h2,zero_mul]
  have xy : x n = y t :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp same).elim id (fun h => h.trans (minus _))
  have d (z : ℕ → k) (j : ℕ) : drive z j - mult z j = 1 := by
    cases j with
    | zero => simp [drive,minus]
    | succ i => rw [drive,mult_succ,h2]; ring
  have ey : y t * drive y t = y t := by
    linear_combination y t * d y t + hit
  rw [halfJac,show drive y (t+1) = 1 by rw [drive,h2];ring,mul_one,d x n,ey,xy,mul_one]
  linear_combination (y t)*h2

end
end Portrait
