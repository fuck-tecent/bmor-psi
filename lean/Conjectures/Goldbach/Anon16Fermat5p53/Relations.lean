import Conjectures.Goldbach.Anon16Fermat5p53.Linear
import Conjectures.Goldbach.Anon16Fermat5p53.Quadratic

/- Adapted from quietsmile, Anon16Fermat5p43 (77218fb19). -/
namespace Fermat553.Cert
open NumberField Ideal Fermat553.Certificate
open Fermat529.Certificate (Relation obstruction_exists)
open scoped nonZeroDivisors

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
theorem possibilities (p f : ℕ) (hne : p ≠ 2) (hp : p.Prime) (hb : p^f ≤ 152100)
    (hf : f=2 ∨ f=4 ∨ f=13 ∨ f=26) (hn : ¬ 53 ∣ p-1) (hi : 53 ∣ p^f-1) :
    (p = 211 ∨ p = 317) ∧ f = 2 := by
  have hl : p < 391 := by
    by_contra! h
    have ha := Nat.pow_le_pow_left h 2
    have hh := Nat.pow_le_pow_right hp.pos (show 2 ≤ f by omega)
    omega
  have aux (a : Fin 391) (d : ℕ) (hd : d=2 ∨ d=4 ∨ d=13 ∨ d=26) :
      a.val^d ≤ 152100 → ¬ 53 ∣ a.val-1 → 53 ∣ a.val^d-1 → a.val.Prime → a.val ≠ 2 →
      (a.val = 211 ∨ a.val = 317) ∧ d = 2 := by
    rcases hd with rfl|rfl|rfl|rfl <;> revert a <;> decide +kernel
  exact aux ⟨p,hl⟩ f hf hb hn hi hp hne

variable {E : Type*} [Field E] [NumberField E] {b : 𝓞 E}
theorem small_relations (hd : Module.finrank ℚ E = 53) (hb : b^53 = 2)
    (P : (Ideal (𝓞 E))⁰) (hc : Fermat553.Certificate.Candidate 0 P)
    (hle : absNorm (P : Ideal (𝓞 E)) ≤ 152100) : Relation P := by
  obtain ⟨hP,hq,h2,p,f,hp,hm,hn,hf,hdeg,hcop,hpos⟩ := hc
  have hne : p ≠ 2 := by
    rintro rfl
    exact h2 (by simpa [Fermat553.Certificate.radicand] using hm)
  have h29 : p ≠ 53 := by
    rintro rfl
    exact hq (by simpa using hm)
  rw [hn] at hle
  rcases hf with rfl|hf
  · rw [pow_one] at hle hn hpos
    exact linear_relation hd hb hp hne h29 hle hP hm hn hpos
  · have h1 : ¬ 53 ∣ p-1 := by
      intro he
      have hh := hdeg 1 (by simpa using he)
      rcases hf with rfl|rfl|rfl|rfl <;> revert hh <;> decide
    have hh : 53 ∣ p^f-1 := by
      by_contra h
      have hh := hcop (((by decide : Nat.Prime 53).coprime_iff_not_dvd.mpr h).symm)
      rcases hf with rfl|rfl|rfl|rfl <;> revert hh <;> decide
    obtain ⟨hpp,rfl⟩ := possibilities p f hne hp hle hf h1 hh
    exact quadratic_relation hd hb hpp hP hm hn

end Fermat553.Cert


namespace Fermat553.C53
open NumberField Ideal Fermat553.Certificate
open Fermat529.Certificate (Relation obstruction_exists)
open scoped Real nonZeroDivisors

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem class_certificate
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
  have hb : b^53=2 := by simpa [b] using lambda_pow
  have hP := Ideal.isPrime_of_prime h.prime
  have ht : (53:𝓞 K) ∉ (P:Ideal (𝓞 K)) := fun hm =>
    Certificate.Obstruction.not_total h hd (by decide : Nat.Prime 53)
      (by rw [Nat.cast_ofNat];exact F553Good.prime_mem_power hP hb hm)
  have hr : (Fermat553.Certificate.radicand 0:𝓞 K) ∉ (P:Ideal (𝓞 K)) := by
    simp only [Fermat553.Certificate.radicand,pow_zero,mul_one,Int.cast_ofNat]
    intro hm
    apply Certificate.Obstruction.not_total h hd (by decide : Nat.Prime 2)
    rw [Nat.cast_ofNat,←hb]
    exact Ideal.pow_mem_pow (hP.mem_of_pow_mem 53 (by rw [hb];exact hm)) 53
  have hcand := Certificate.Obstruction.candidate h hd (v:=0) (b:=b) (by simpa [Fermat553.Certificate.radicand] using hb) ht hr
  exact h.excludes (Cert.small_relations hd hb P hcand (least_bound P h))

end Fermat553.C53
