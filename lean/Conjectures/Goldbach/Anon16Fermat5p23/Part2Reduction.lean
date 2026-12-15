import Conjectures.Goldbach.Anon16Fermat5p23.Part2Descent

namespace Fermat523.D23.Certificate
open NumberField Ideal IsDedekindDomain
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]
variable {P : (Ideal (𝓞 K))⁰} {n v p f : ℕ}

/-- In a finite group a nontrivial kernel of squaring gives a class outside
    its image. Minimize among all integral representatives of all such classes. -/
theorem obstruction_exists (hb : ∀ c : ClassGroup (𝓞 K),
    ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = c ∧ absNorm (I : Ideal (𝓞 K)) ≤ n)
    {c : ClassGroup (𝓞 K)} (hc : c^2 = 1) (hne : c ≠ 1) :
    ∃ P : (Ideal (𝓞 K))⁰, Obstruction P ∧ absNorm (P : Ideal (𝓞 K)) ≤ n := by
  classical
  have nall : ¬ ∀ g : ClassGroup (𝓞 K), IsSquare g := by
    intro hall
    have hs : Function.Surjective (fun a : ClassGroup (𝓞 K) => a^2) := by
      intro g
      obtain ⟨a,ha⟩ := (hall g).exists_sq
      exact ⟨a,ha.symm⟩
    exact hne (Finite.injective_iff_surjective.mpr hs (hc.trans (one_pow 2).symm))
  obtain ⟨g,hg⟩ := not_forall.mp nall
  obtain ⟨I,rfl,hi⟩ := hb g
  let S := fun k : ℕ => ∃ J : (Ideal (𝓞 K))⁰,
    absNorm (J : Ideal (𝓞 K)) = k ∧ ¬ IsSquare (ClassGroup.mk0 J)
  have he : ∃ k, S k := ⟨_,I,rfl,hg⟩
  obtain ⟨P,hp,hbad⟩ := Nat.find_spec he
  refine ⟨P,⟨hbad,?_⟩,hp.le.trans ((Nat.find_min' he ⟨I,rfl,hg⟩).trans hi)⟩
  intro J hj
  by_contra hn
  exact Nat.find_min he (hj.trans_eq hp) ⟨J,rfl,hn⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem Obstruction.not_total (h : Obstruction P) (hd : Module.finrank ℚ K = 23)
    (hp : Nat.Prime p) (hm : (p : 𝓞 K) ∈ (P : Ideal (𝓞 K))^23) : False := by
  let w : HeightOneSpectrum (𝓞 K) :=
    ⟨P,Ideal.isPrime_of_prime h.prime,nonZeroDivisors.coe_ne_zero P⟩
  have ht : span {(p : 𝓞 K)} = (P : Ideal (𝓞 K))^23 := (F523Good.total w hd hp (by change (p : 𝓞 K) ∈ (P : Ideal (𝓞 K))^23; exact hm)).2
  have he : ClassGroup.mk0 P ^ 23 = 1 := by
    rw [← map_pow, SubmonoidClass.mk_pow]
    exact (ClassGroup.mk0_eq_one_iff (pow_mem P.prop 23)).mpr ⟨_,ht.symm⟩
  apply h.bad
  refine (isSquare_iff_exists_sq _).mpr ⟨ClassGroup.mk0 P ^ 12,?_⟩
  rw [← pow_mul,show 12*2=23+1 by decide,pow_succ,he,one_mul]

theorem degree_one_two (hp : Nat.Prime p) (h23 : p ≠ 23)
    (hf : 1 ≤ f) (hf' : f ≤ 11)
    (hdeg : ∀ d : ℕ, 23 ∣ p^d-1 → f ∣ d*23)
    (hcop : (p^f-1).Coprime 23 → f ∣ 1)
    (hbig : 137 < p) (hb : p^f ≤ 8065580297779646753) :
    f = 1 ∨ (f = 2 ∧ 23 ∣ p+1) := by
  have hf11 : f < 11 := by
    by_contra! hh
    exact (by decide : ¬ (138:ℕ)^11 ≤ 8065580297779646753)
      ((Nat.pow_le_pow_left hbig 11).trans ((Nat.pow_le_pow_right hp.pos hh).trans hb))
  have hdiv := hdeg 22 (fermat hp h23)
  have hf12 : f = 1 ∨ f = 2 := by
    clear hdeg hcop hb
    interval_cases f <;> omega
  rcases hf12 with he|he
  · exact Or.inl he
  subst f
  have hd : 23 ∣ p^2-1 := by
    by_contra hn
    have hc := hcop (Nat.coprime_comm.mp ((show Nat.Prime 23 by decide).coprime_iff_not_dvd.mpr hn))
    omega
  have hm : p^2-1 = (p-1)*(p+1) := by
    have he := Nat.sub_add_cancel hp.pos
    conv => lhs; rw [← he]
    rw [show (p-1+1)^2=(p-1)*(p+1)+1 by
      have h : p-1+1=p := he
      nlinarith [congrArg (fun i => (p-1)*i) h]]
    omega
  rw [hm] at hd
  refine Or.inr ⟨rfl, ((show Nat.Prime 23 by decide).dvd_mul.mp hd).resolve_left ?_⟩
  intro hl
  have := hdeg 1 (by simpa only [pow_one] using hl)
  omega

/-- The residual norm tests permit a square multiplier and a cofactor smaller
    than the prime ideal. -/
def Remaining (K : Type*) [Field K] [NumberField K] (v n : ℕ) : Prop :=
  ∀ (P : (Ideal (𝓞 K))⁰), Prime (P : Ideal (𝓞 K)) →
    ∀ p f : ℕ, p.Prime → 137 < p → (p : 𝓞 K) ∈ (P : Ideal (𝓞 K)) →
      absNorm (P : Ideal (𝓞 K)) = p^f → p^f ≤ n →
      (f = 1 ∨ (f = 2 ∧ 23 ∣ p+1)) → possible v p (p^f) →
      ∃ (J : (Ideal (𝓞 K))⁰) (a : 𝓞 K), a ≠ 0 ∧
        a ∈ (P : Ideal (𝓞 K)) * (J : Ideal (𝓞 K))^2 ∧
        (Algebra.norm ℤ a).natAbs < (p^f)^2 * absNorm (J : Ideal (𝓞 K))^2

theorem Obstruction.exclude (h : Obstruction P)
    (hd : Module.finrank ℚ K = 23) {b : 𝓞 K} (hx : b^23 = radicand v)
    (h23 : (23 : 𝓞 K) ∉ (P : Ideal (𝓞 K)))
    (hr : (radicand v : 𝓞 K) ∉ (P : Ideal (𝓞 K)))
    (hsmall : ∀ p : ℕ, Nat.Prime p → p ≤ 137 → p ≠ 2 → p ≠ 23 →
      (p : 𝓞 K) ∈ (P : Ideal (𝓞 K)) → Checked v p ∨ p = 47)
    (h47 : (radicand v ^ 2 - 1) % (47 : ℤ) ≠ 0)
    (hn : absNorm (P : Ideal (𝓞 K)) ≤ n) (hbound : n ≤ 8065580297779646753)
    (hrem : Remaining K v n) : False := by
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
  obtain ⟨J,a,ha,hm',hlt⟩ := hrem P h.prime p f hp hs hm he hn
    (degree_one_two hp h23p hf hf' hdeg hcop hs (hn.trans hbound)) hpos
  exact hlt.not_ge (by rw [← he]; exact h.norm_lower J a ha hm')

end Fermat523.D23.Certificate
