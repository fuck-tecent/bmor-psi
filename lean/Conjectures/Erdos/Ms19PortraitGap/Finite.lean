import Conjectures.Erdos.Ms19PortraitGap.Witnesses
import Conjectures.Erdos.Ms19PortraitGap.CriticalHit
import Conjectures.Erdos.Ms19PortraitGap.SmallField

/-!
On the affine locus every sample is an integral linear combination
of the two partials of the return equation. This includes the case
when the tail meets the critical point modulo the valuation.
-/

namespace Portrait
open IsLocalRing Cardinal

section
variable {R : Type} [CommRing R]

def jacC (c z p : R) (t n : ℕ) :=
  (mult (it c p) n - 1)*mult (it c z) t

def jacZ (c z p : R) (t n : ℕ) :=
  tailJac (it c p) (it c z) n t

lemma map_jacC {S : Type} [CommRing S] (f : R →+* S) (c z p : R) (t n : ℕ) :
    f (jacC c z p t n) = jacC (f c) (f z) (f p) t n := by
  simp only [jacC,map_mul,map_sub,map_one,map_mult,map_it]

lemma map_jacZ {S : Type} [CommRing S] (f : R →+* S) (c z p : R) (t n : ℕ) :
    f (jacZ c z p t n) = jacZ (f c) (f z) (f p) t n := by
  rw [jacZ,map_tailJac,map_it,map_it];rfl

lemma span_step {A B u T : R} (h : span₂ A B u) (hT : IsUnit T) (v : R) :
    span₂ (A*T) (B-A*v) u := by
  obtain ⟨p,q,hp⟩ := h
  obtain ⟨s,hs⟩ := isUnit_iff_exists_inv.mp hT
  exact ⟨(p+q*v)*s,q,by linear_combination hp - (p+q*v)*A*hs⟩

variable {K : Type} [Field K] [CharZero K] [IsDomain R] {c z p : R} {t n : ℕ}

theorem integral_span (f : R →+* K) (lift_unit : ∀ a, f a ≠ 0 → IsUnit a)
    (σ : K →+* ℂ) (cyc : it c p n = p) (inj : Set.InjOn (it c p) (Set.Iio n)) (hn : 0 < n)
    (tail : (t = 0 ∧ z = p) ∨ it c z t = -p)
    (hb : Bounded (f c) (f z)) (w : Word n) :
    span₂ (jacC c z p t n) (jacZ c z p t n) (sample n (it c p) w) := by
  by_cases hit : f (mult (it c z) t) = 0
  · apply span_right
    apply lift_unit
    rw [map_jacZ]
    have hper := congrArg f cyc
    rw [it_map] at hper
    rw [map_mult,map_it] at hit
    rcases tail with ⟨e,_⟩|e
    · simp [e] at hit
    exact critical_hit hit hb hn hper (by rw [← it_map,e,map_neg])
  exact span_step (periodic_span f lift_unit σ cyc inj hn _ (sample_payable c p hn w))
    (lift_unit _ hit) (drive (it c z) t)

end

section
variable {K : Type} [Field K] (O : ValuationSubring K)
  {c z p : K} {t n : ℕ}

lemma val_span {A B u : O} (h : span₂ A B u) :
    O.valuation ↑u ≤ max (O.valuation ↑A) (O.valuation ↑B) := by
  obtain ⟨a,b,rfl⟩ := h
  change O.valuation (O.subtype (a*A+b*B)) ≤ _
  rw [map_add,map_mul,map_mul]
  apply (O.valuation.map_add _ _).trans
  rw [map_mul,map_mul]
  exact max_le_max (mul_le_of_le_one_left zero_le (O.valuation_le_one _))
    (mul_le_of_le_one_left zero_le (O.valuation_le_one _))

variable [CharZero (ResidueField O)]

theorem finite_sample (hK : #K ≤ ℵ₀) (h : Marked c z p t n) (hc : O.valuation c ≤ 1) (w : Word n) :
    O.valuation (sample n (it c p) w) ≤
      max (O.valuation (jacC c z p t n)) (O.valuation (jacZ c z p t n)) := by
  let C : O := ⟨c,O.mem_of_valuation_le_one _ hc⟩
  let Z : O := ⟨z,O.mem_of_valuation_le_one _ (integral_orbit _ h.bounded hc)⟩
  let P : O := ⟨p,O.mem_of_valuation_le_one _ (integral_orbit _ h.cycleBound hc)⟩
  have hi : Function.Injective O.subtype := Subtype.val_injective
  have hcyc : it C P n = P := hi (by rw [it_map]; exact h.ret)
  have hinj : Set.InjOn (it C P) (Set.Iio n) := by
    intro i a j b e
    have e' := congrArg O.subtype e
    rw [it_map,it_map] at e'
    exact h.distinct a b e'
  have htail : (t = 0 ∧ Z = P) ∨ it C Z t = -P := by
    rcases h.tail with ⟨e,ez⟩|e
    · exact Or.inl ⟨e,hi ez⟩
    exact Or.inr (hi (by rw [it_map,map_neg];exact e))
  have hb : Bounded (residue O C) (residue O Z) := by
    obtain ⟨i,j,hj,e⟩ := h.bounded
    have e' : it C Z (i+j) = it C Z i := hi (by rw [it_map,it_map];exact e)
    exact ⟨i,j,hj,by rw [← it_map,← it_map,e']⟩
  obtain ⟨σ⟩ := residue_embedding O hK
  have hs := integral_span (residue O) (fun a => (residue_ne_zero_iff_isUnit a).mp)
    σ hcyc hinj h.pos htail hb w
  have hu := val_span O hs
  change O.valuation (O.subtype (sample n (it C P) w)) ≤
      max (O.valuation (O.subtype (jacC C Z P t n))) (O.valuation (O.subtype (jacZ C Z P t n))) at hu
  rw [map_sample,map_it,map_jacC,map_jacZ] at hu
  exact hu

end
end Portrait
