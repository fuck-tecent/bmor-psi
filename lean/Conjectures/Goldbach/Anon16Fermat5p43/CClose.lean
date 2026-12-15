import Conjectures.Goldbach.Anon16Fermat5p43.CProof
import Conjectures.Goldbach.Anon16Fermat5p43.CHigh
import Conjectures.Goldbach.Anon16Fermat5p43.CEnd

open Fermat529.Certificate (Relation obstruction_exists)
namespace Fermat543.CPack
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem possibilities (p f : ℕ) (hne : p ≠ 2) (hp : p.Prime) (hb : p^f ≤ 102400)
    (hf : f=2 ∨ f=3 ∨ f=6 ∨ f=7 ∨ f=14 ∨ f=21) (hn : ¬ 43 ∣ p-1) (hi : 43 ∣ p^f-1) :
    p ≤ 707 ∧ f ≤ 4 ∧ HasRows p f := by
  have hl : p < 321 := by
    by_contra! h
    have ha := Nat.pow_le_pow_left h 2
    have hh := Nat.pow_le_pow_right hp.pos (show 2 ≤ f by omega)
    omega
  have aux (a : Fin 321) (d : ℕ) (hd : d=2 ∨ d=3 ∨ d=6 ∨ d=7 ∨ d=14 ∨ d=21) :
      a.val^d ≤ 102400 → ¬ 43 ∣ a.val-1 → 43 ∣ a.val^d-1 → a.val.Prime → a.val ≠ 2 →
      a.val = 257 ∧ d = 2 := by
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> revert a <;> decide +kernel
  obtain ⟨h,h'⟩ := aux ⟨p,hl⟩ f hf hb hn hi hp hne
  change p = 257 at h
  subst p f
  exact ⟨by decide,by decide,high257⟩
end Fermat543.CPack
namespace Fermat543.Cert
open NumberField Ideal Fermat543.Certificate
open scoped nonZeroDivisors
variable {E : Type*} [Field E] [NumberField E] {b : 𝓞 E}

theorem small_relations (rows : CPack.Good 3 102401) (hd : Module.finrank ℚ E = 43) (hb : b^43 = 2)
    (P : (Ideal (𝓞 E))⁰) (hc : Candidate 0 P)
    (hle : absNorm (P : Ideal (𝓞 E)) ≤ 102400) : Relation P := by
  obtain ⟨hP,hq,h2,p,f,hp,hm,hn,hf,hdeg,hcop,hpos⟩ := hc
  have hne : p ≠ 2 := by
    rintro rfl
    exact h2 (by simpa [radicand] using hm)
  have h29 : p ≠ 43 := by
    rintro rfl
    exact hq (by simpa using hm)
  rw [hn] at hle
  rcases hf with rfl|hf
  · rw [pow_one] at hle hn hpos
    exact CPack.linearPrincipal rows hd hb hp hne h29 hle hP hm hn hpos
  · have h1 : ¬ 43 ∣ p-1 := by
      intro he
      have hh := hdeg 1 (by simpa using he)
      rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> revert hh <;> decide
    have hh : 43 ∣ p^f-1 := by
      by_contra h
      have hh := hcop (((by decide : Nat.Prime 43).coprime_iff_not_dvd.mpr h).symm)
      rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> revert hh <;> decide
    obtain ⟨hl,hdg,hs⟩ := CPack.possibilities p f hne hp hle hf h1 hh
    exact CPack.highPrincipal hd hb hp hne h29 hl hdg hP hm hn hs

end Fermat543.Cert


namespace Fermat543.C43
open NumberField Ideal Fermat543.Certificate
open scoped Real nonZeroDivisors

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem class_certificate (rows : CPack.Good 3 102401)
    (c : ClassGroup (𝓞 K)) (hs : c^2 = 1) : c = 1 := by
  by_contra hc
  obtain ⟨P,h,_⟩ := obstruction_exists (K := K)
    (n := ⌊(4 / π) ^ InfinitePlace.nrComplexPlaces K *
      (((Module.finrank ℚ K).factorial : ℝ) / (Module.finrank ℚ K) ^ (Module.finrank ℚ K) *
        Real.sqrt |(discr K:ℝ)|)⌋₊)
    (by
      intro g
      obtain ⟨I,rfl,hI⟩ := NumberField.exists_ideal_in_class_of_norm_le g
      exact ⟨I,rfl,Nat.le_floor hI⟩) hs hc
  have hd := field_degree
  let b := lambda
  have hb : b^43=2 := by simpa [b] using lambda_pow
  have hP := Ideal.isPrime_of_prime h.prime
  have ht : (43:𝓞 K) ∉ (P:Ideal (𝓞 K)) := fun hm =>
    Certificate.Obstruction.not_total h hd (by decide : Nat.Prime 43)
      (by rw [Nat.cast_ofNat];exact F543Good.prime_mem_power hP hb hm)
  have hr : (radicand 0:𝓞 K) ∉ (P:Ideal (𝓞 K)) := by
    simp only [radicand,pow_zero,mul_one,Int.cast_ofNat]
    intro hm
    apply Certificate.Obstruction.not_total h hd (by decide : Nat.Prime 2)
    rw [Nat.cast_ofNat,←hb]
    exact Ideal.pow_mem_pow (hP.mem_of_pow_mem 43 (by rw [hb];exact hm)) 43
  have hcand := Certificate.Obstruction.candidate h hd (v:=0) (b:=b) (by simpa [radicand] using hb) ht hr
  exact h.excludes (Cert.small_relations rows hd hb P hcand (least_bound P h))

theorem unramified (rows : CPack.Good 3 102401) : ∀ u v : ℚ, 5*v^2 = 4*u^43 + 1 → u = 1 := by
  intro x y h
  exact F543Half.COverlap.c43 (class_certificate rows) h

end Fermat543.C43
