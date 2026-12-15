import Conjectures.Goldbach.Anon16Fermat5p23.Part11Bound
import Conjectures.Goldbach.Anon16Fermat5p23.Part2Class
import Conjectures.Goldbach.Anon16Fermat5p23.Part7Class
import Conjectures.Goldbach.Anon16Fermat5p23.Part12Pack

open NumberField Ideal Module
open scoped nonZeroDivisors

namespace Fermat523.Pack
open Fermat523.D23.Certificate

/-- The tests left after the small primes and the analytic norm cutoff. -/
def Linear (v n : ℕ) : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] {x : 𝓞 E},
    Module.finrank ℚ E = 23 → x^23 = (radicand v : 𝓞 E) →
    ∀ {P : (Ideal (𝓞 E))⁰}, Obstruction P →
    ∀ {p : ℕ}, p.Prime → 137 < p → p ≤ n → (p : 𝓞 E) ∈ (P : Ideal (𝓞 E)) →
      absNorm (P : Ideal (𝓞 E)) = p → possible v p p → False

end Fermat523.Pack

namespace Fermat523.D23.Certificate

variable {K : Type} [Field K] [NumberField K]
variable {P : (Ideal (𝓞 K))⁰} {n v : ℕ}

/-- The first possible quadratic prime beyond 137 lies above the cutoff. -/
theorem no_quadratic {p : ℕ} (hp : p.Prime) (hs : 137 < p)
    (hd : 23 ∣ p+1) (hn : p^2 ≤ 51100) : False := by
  have hlt : p < 229 := by
    by_contra! he
    exact (by decide : ¬ (229:ℕ)^2 ≤ 51100) ((Nat.pow_le_pow_left he 2).trans hn)
  have ht : ∀ q : Fin 229, 137 < q.val → 23 ∣ q.val + 1 → ¬ q.val.Prime := by decide +kernel
  exact ht ⟨p,hlt⟩ hs hd hp

theorem Obstruction.excludeLinear (h : Obstruction P)
    (hd : Module.finrank ℚ K = 23) {b : 𝓞 K} (hx : b^23 = radicand v)
    (h23 : (23 : 𝓞 K) ∉ (P : Ideal (𝓞 K)))
    (hr : (radicand v : 𝓞 K) ∉ (P : Ideal (𝓞 K)))
    (hsmall : ∀ p : ℕ, Nat.Prime p → p ≤ 137 → p ≠ 2 → p ≠ 23 →
      (p : 𝓞 K) ∈ (P : Ideal (𝓞 K)) → Checked v p ∨ p = 47)
    (h47 : (radicand v ^ 2 - 1) % (47 : ℤ) ≠ 0)
    (hn : absNorm (P : Ideal (𝓞 K)) ≤ n) (hle : n ≤ 51100)
    (lin : Fermat523.Pack.Linear v n) : False := by
  have hbound : n ≤ 8065580297779646753 := hle.trans (by decide)
  obtain ⟨p,f,hp,hm,hf,hf',he⟩ := h.norm_power hd
  have h23p : p ≠ 23 := by rintro rfl; exact h23 (by simpa using hm)
  have hmul : (2 : 𝓞 K) * 5^v ∉ (P : Ideal (𝓞 K)) := by
    simpa only [radicand,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using hr
  have h2p : p ≠ 2 := by
    rintro rfl
    exact hmul ((P : Ideal (𝓞 K)).mul_mem_right _ (by simpa using hm))
  have h5 : (5 : 𝓞 K)^v ∉ (P : Ideal (𝓞 K)) :=
    fun hh => hmul ((P : Ideal (𝓞 K)).mul_mem_left _ hh)
  obtain ⟨hdeg,hcop,hpos⟩ := h.degree hd hx hm hp h23 hr he
  rw [he] at hn
  rcases le_or_gt p 137 with hs|hs
  · rcases hsmall p hp hs h2p h23p hm with hc|rfl
    · exact h.no_table hd hx h5 hp hm hf hf' he (hn.trans hbound) hc
    · have hh := hdeg 1 (by decide)
      have : f = 1 := ((Nat.dvd_prime (by decide : Nat.Prime (1*23))).mp hh).resolve_right (by omega)
      subst f
      exact h47 (hpos 2 (by decide))
  rcases degree_one_two hp h23p hf hf' hdeg hcop hs (hn.trans hbound) with rfl|⟨rfl,hdv⟩
  · rw [pow_one] at he hn hpos
    exact lin hd hx h hp hs hn hm he hpos
  · exact no_quadratic hp hs hdv (hn.trans hle)

end Fermat523.D23.Certificate

namespace Fermat523.Cert
open Fermat523.D23.Certificate
variable {E : Type} [Field E] [NumberField E] {b : 𝓞 E}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem no_two_of_linear (hd : finrank ℚ E = 23) (hb : b^23 = 2)
    (lin : Fermat523.Pack.Linear 0 19400)
    (c : ClassGroup (𝓞 E)) (hs : c^2 = 1) : c = 1 := by
  by_contra hc
  have hbnd (g : ClassGroup (𝓞 E)) :
      ∃ I : (Ideal (𝓞 E))⁰, ClassGroup.mk0 I = g ∧
        absNorm (I : Ideal (𝓞 E)) ≤ 165183084498 := by
    obtain ⟨I,rfl,hI⟩ := NumberField.exists_ideal_in_class_of_norm_le g
    have hlt : ((I : Ideal (𝓞 E)).absNorm : ℝ) < 165183084499 :=
      hI.trans_lt (bound_twenty_three hd (discr_bound hd hb))
    have hn : (I : Ideal (𝓞 E)).absNorm < 165183084499 := by exact_mod_cast hlt
    exact ⟨I,rfl,Nat.le_of_lt_succ hn⟩
  obtain ⟨P,h,_⟩ := obstruction_exists hbnd hs hc
  have hn := Fermat523.Bounds.leastC hd (discr_bound hd hb) (P := P) ⟨h.bad,h.least⟩
  have hP := Ideal.isPrime_of_prime h.prime
  have h2 : (2 : 𝓞 E) ∉ (P : Ideal (𝓞 E)) := by
    intro hm
    apply h.not_total hd (by decide : Nat.Prime 2)
    rw [Nat.cast_ofNat,← hb]
    exact Ideal.pow_mem_pow (hP.mem_of_pow_mem 23 (by rw [hb];exact hm)) 23
  have h23 : (23 : 𝓞 E) ∉ (P : Ideal (𝓞 E)) := fun hm =>
    h.not_total hd (by decide : Nat.Prime 23)
      (by rw [Nat.cast_ofNat]; exact F523Good.prime_mem_power hP hb hm)
  have hx : b^23 = (radicand 0 : 𝓞 E) := by simp [hb,radicand]
  refine h.excludeLinear hd hx h23 (by simpa [radicand] using h2) ?_ (by decide) hn (by decide) lin
  intro p hp hle hp2 hp23 _
  have ht : ∀ q : Fin 138, q.val.Prime → q.val ≠ 2 → q.val ≠ 23 →
      q.val ∈ CRows.primes ∨ q.val = 47 := by decide +kernel
  exact (ht ⟨p,by omega⟩ hp hp2 hp23).imp_left (CRows.all_checked p)

end Fermat523.Cert

namespace Fermat523.D23
open Certificate

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem no_two_of_linear (lin : Fermat523.Pack.Linear 14 51100)
    (c : ClassGroup (𝓞 K)) (hs : c^2 = 1) : c = 1 := by
  by_contra hc
  have hbnd (g : ClassGroup (𝓞 K)) :
      ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = g ∧
        absNorm (I : Ideal (𝓞 K)) ≤ 8065580297779646753 := by
    obtain ⟨I,rfl,hI⟩ := NumberField.exists_ideal_in_class_of_norm_le g
    have hlt : ((I : Ideal (𝓞 K)).absNorm : ℝ) < 8065580297779646754 :=
      hI.trans_lt (bound_twenty_three field_degree discr_bound)
    have hn : (I : Ideal (𝓞 K)).absNorm < 8065580297779646754 := by exact_mod_cast hlt
    exact ⟨I,rfl,Nat.le_of_lt_succ hn⟩
  obtain ⟨P,h,_⟩ := obstruction_exists hbnd hs hc
  have hn := Fermat523.Bounds.leastD field_degree discr_bound (P := P) ⟨h.bad,h.least⟩
  have hP := Ideal.isPrime_of_prime h.prime
  obtain ⟨a,ha⟩ := generator_160
  have h2 : (2 : 𝓞 K) ∉ (P : Ideal (𝓞 K)) := fun hm =>
    h.not_total field_degree (by decide : Nat.Prime 2)
      (by rw [Nat.cast_ofNat]; exact ramify_two lambda_pow hP hm)
  have h5 : (5 : 𝓞 K) ∉ (P : Ideal (𝓞 K)) := fun hm =>
    h.not_total field_degree (by decide : Nat.Prime 5)
      (by rw [Nat.cast_ofNat]; exact ramify_five ha hP hm)
  have h23 : (23 : 𝓞 K) ∉ (P : Ideal (𝓞 K)) := fun hm =>
    h.not_total field_degree (by decide : Nat.Prime 23)
      (by rw [Nat.cast_ofNat]; exact ramify_twenty_three ha hP hm)
  have hx : lambda^23 = (radicand 14 : 𝓞 K) := by
    rw [lambda_pow,radicand,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_ofNat]
  refine h.excludeLinear field_degree hx h23 ?_ ?_ (by decide) hn le_rfl lin
  · rw [radicand,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_ofNat]
    intro he
    exact h5 (hP.mem_of_pow_mem 14 ((hP.mem_or_mem he).resolve_left h2))
  · intro p hp hle hp2 hp23 hm
    have hp5 : p ≠ 5 := by rintro rfl; exact h5 (by simpa using hm)
    have ht : ∀ q : Fin 138, q.val.Prime → q.val ≠ 2 → q.val ≠ 23 → q.val ≠ 5 →
        q.val ∈ Certificate.primes ∨ q.val = 47 := by decide +kernel
    exact (ht ⟨p,by omega⟩ hp hp2 hp23 hp5).imp_left (all_checked p)

end Fermat523.D23
