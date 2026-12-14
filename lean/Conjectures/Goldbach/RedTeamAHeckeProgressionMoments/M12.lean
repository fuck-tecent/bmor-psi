import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.ZMod.Basic
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.M11
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.M09

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- RamanujanPetersson.Modular.Deuring.ClassGroup.Surjective
section
section
namespace RamanujanPetersson
namespace QOrd
variable {O : Type*} [CommRing O] [IsDomain O] {Q : QOrd O}
omit [IsDomain O] in
theorem u_mul_Iq_le {a t c e : ℤ} (hb : ∀ b, 2 * t = Q.s - b → e ∣ b) (hea : e ∣ a) (hec : e ∣ c)
    (h : Q.NormEq a t c) :
    Ideal.span {Q.ω - (t : O)} * Q.Iq a t ≤ Ideal.span {(e : O)} * Q.Iq a t := by
  rw [Ideal.mul_le]
  intro r hr z hz
  rw [Ideal.mem_span_singleton'] at hr
  obtain ⟨ρ, rfl⟩ := hr
  rw [Q.mem_Iq_iff h] at hz
  obtain ⟨p, q, rfl⟩ := hz
  obtain ⟨a', ha'⟩ := hea
  obtain ⟨c', hc'⟩ := hec
  obtain ⟨b', hb'⟩ := hb (Q.s - 2 * t) (by ring)
  have hsq := Q.u_sq (a := a) (b := Q.s - 2 * t) (c := c) (t := t) (by ring) h
  have hmem : (e : O) * (((-q * c' : ℤ) : O) * a + ((p * a' + q * b' : ℤ) : O) * (Q.ω - t)) ∈
      Ideal.span {(e : O)} * Q.Iq a t := by
    refine Ideal.mul_mem_mul (Ideal.subset_span (by simp)) ?_
    rw [Q.mem_Iq_iff h]
    exact ⟨-q * c', p * a' + q * b', rfl⟩
  have : (Q.ω - (t : O)) * ((p : O) * a + (q : O) * (Q.ω - t)) =
      (e : O) * (((-q * c' : ℤ) : O) * a + ((p * a' + q * b' : ℤ) : O) * (Q.ω - t)) := by
    have zc : ∀ {x y : ℤ}, x = y → (x : O) = y := fun h => by rw [h]
    have ha'O : (a : O) = e * a' := by have := zc ha'; push_cast at this; exact this
    have hc'O : (c : O) = e * c' := by have := zc hc'; push_cast at this; exact this
    have hb'O : (Q.s : O) - 2 * t = e * b' := by have := zc hb'; push_cast at this; exact this
    push_cast at hsq ⊢
    linear_combination (q : O) * hsq + (p : O) * (Q.ω - t) * ha'O + (q : O) * (Q.ω - t) * hb'O -
      (q : O) * a * hc'O
  have e2 : ρ * (Q.ω - (t : O)) * ((p : O) * a + (q : O) * (Q.ω - t)) =
      ρ * ((Q.ω - (t : O)) * ((p : O) * a + (q : O) * (Q.ω - t))) := by ring
  rw [e2, this]
  exact Ideal.mul_mem_left _ ρ hmem
theorem prim_of_invt {a t c : ℤ} (ha : 0 < a) (h : Q.NormEq a t c) (hinv : Invt (Q.Iq a t)) :
    Int.gcd (Int.gcd a (Q.s - 2 * t)) c = 1 := by
  set e : ℤ := ((Int.gcd (Int.gcd a (Q.s - 2 * t)) c : ℕ) : ℤ) with hedef
  have d1 : e ∣ ((Int.gcd a (Q.s - 2 * t) : ℕ) : ℤ) := Int.gcd_dvd_left _ _
  have d2 : e ∣ c := Int.gcd_dvd_right _ _
  have d3 : ((Int.gcd a (Q.s - 2 * t) : ℕ) : ℤ) ∣ a := Int.gcd_dvd_left _ _
  have d4 : ((Int.gcd a (Q.s - 2 * t) : ℕ) : ℤ) ∣ Q.s - 2 * t := Int.gcd_dvd_right _ _
  have hepos : 0 < e := by
    have : Int.gcd a (Q.s - 2 * t) ≠ 0 := by
      have := Int.gcd_pos_of_ne_zero_left (Q.s - 2 * t) ha.ne'
      omega
    have : 0 < Int.gcd (Int.gcd a (Q.s - 2 * t)) c := by
      apply Int.gcd_pos_of_ne_zero_left
      exact_mod_cast this
    exact Nat.cast_pos.2 this
  have hle := Q.u_mul_Iq_le (a := a) (t := t) (c := c) (e := e) (fun b hb => by
    have : b = Q.s - 2 * t := by omega
    rw [this]; exact d1.trans d4) (d1.trans d3) d2 h
  obtain ⟨J, n, hn, hIJ⟩ := hinv
  have hle2 : Ideal.span {Q.ω - (t : O)} * Ideal.span {n} ≤
      Ideal.span {(e : O)} * Ideal.span {n} := by
    calc Ideal.span {Q.ω - (t : O)} * Ideal.span {n}
        = Ideal.span {Q.ω - (t : O)} * (Q.Iq a t * J) := by rw [hIJ]
      _ = (Ideal.span {Q.ω - (t : O)} * Q.Iq a t) * J := by rw [mul_assoc]
      _ ≤ (Ideal.span {(e : O)} * Q.Iq a t) * J := Ideal.mul_mono_left hle
      _ = Ideal.span {(e : O)} * (Q.Iq a t * J) := by rw [mul_assoc]
      _ = Ideal.span {(e : O)} * Ideal.span {n} := by rw [hIJ]
  have hmem : (Q.ω - (t : O)) * n ∈ Ideal.span {(e : O)} * Ideal.span {n} :=
    hle2 (Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton'] at hmem
  obtain ⟨w, hw⟩ := hmem
  have hwe : w * e = Q.ω - (t : O) := by
    apply mul_right_cancel₀ hn
    linear_combination hw
  have hy : Q.y (Q.ω - (t : O)) = 1 := by
    have : Q.ω - (t : O) = ((-t : ℤ) : O) + ((1 : ℤ) : O) * Q.ω := by push_cast; ring
    rw [this]; exact Q.y_add _ _
  have hy2 : Q.y (w * e) = e * Q.y w := by
    rw [mul_comm]; exact Q.y_mul_int e w
  rw [hwe, hy] at hy2
  have he1 : e = 1 := Int.eq_one_of_dvd_one hepos.le ⟨Q.y w, hy2⟩
  have h' : ((Int.gcd (Int.gcd a (Q.s - 2 * t)) c : ℕ) : ℤ) = 1 := he1
  exact_mod_cast h'
theorem exists_form_cls (c : ClassGroup O) :
    ∃ a b c' : ℤ, ∃ h : Q.IsPF a b c', Q.Phi h = c := by
  refine ClassGroup.induction (FractionRing O) (fun J => ?_) c
  obtain ⟨I, hI, hJ⟩ := exists_invt_cls J
  rw [hJ]
  obtain ⟨J', x, hx, hIJ⟩ := hI
  have hIne : I ≠ ⊥ := by
    rintro rfl
    rw [Ideal.bot_mul] at hIJ
    have : x ∈ Ideal.span {x} := Ideal.subset_span (by simp)
    rw [← hIJ] at this
    exact hx (by simpa using this)
  obtain ⟨g, a, t, c, hg, ha, hn, hIeq⟩ := exists_hnf Q hIne
  have hinv : Invt (Q.Iq a t) := by
    refine ⟨Ideal.span {(g : O)} * J', x, hx, ?_⟩
    rw [hIeq] at hIJ
    rw [← hIJ]; ring
  have hprim := prim_of_invt ha hn hinv
  have hpf : Q.IsPF a (Q.s - 2 * t) c := by
    refine ⟨ha, ?_, hprim⟩
    have h0 : a * c = t ^ 2 - Q.s * t + Q.m := hn
    nlinarith
  refine ⟨a, Q.s - 2 * t, c, hpf, ?_⟩
  symm
  have hI' : Invt I := ⟨J', x, hx, by rw [hIeq] at hIJ ⊢; exact hIJ⟩
  refine (Invt.cls_eq_iff hI' hpf.invt).2 ⟨1, g, one_ne_zero, QOrd.cast_ne Q hg.ne', ?_⟩
  have htof : Q.tOf (Q.s - 2 * t) = t := by unfold tOf; omega
  rw [Iform, htof, hIeq, Ideal.span_singleton_one, Ideal.top_mul]
end QOrd
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.ClassGroup.PFComp
section
section
namespace RamanujanPetersson
theorem prim_iff {a b c : ℤ} :
    Int.gcd (Int.gcd a b) c = 1 ↔ ∀ d : ℤ, d ∣ a → d ∣ b → d ∣ c → d ∣ 1 := by
  constructor
  · intro h d ha hb hc
    have h1 : d ∣ ((Int.gcd a b : ℕ) : ℤ) := Int.dvd_coe_gcd ha hb
    have h2 : d ∣ (((Int.gcd (Int.gcd a b) c : ℕ)) : ℤ) := Int.dvd_coe_gcd h1 hc
    rw [h] at h2
    simpa using h2
  · intro h
    have h1 : ((Int.gcd (Int.gcd a b) c : ℕ) : ℤ) ∣ 1 := by
      apply h
      · exact (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left _ _)
      · exact (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_right _ _)
      · exact Int.gcd_dvd_right _ _
    have := Int.eq_one_of_dvd_one (by positivity) h1
    exact_mod_cast this
theorem form_pos {a b c p r : ℤ} (ha : 0 < a) (hd : 0 < 4 * a * c - b ^ 2) (hpr : p ≠ 0 ∨ r ≠ 0) :
    0 < a * p ^ 2 + b * p * r + c * r ^ 2 := by
  have h4 : 4 * a * (a * p ^ 2 + b * p * r + c * r ^ 2) =
      (2 * a * p + b * r) ^ 2 + (4 * a * c - b ^ 2) * r ^ 2 := by ring
  by_contra hneg
  push Not at hneg
  have hr : r = 0 := by
    by_contra hr0
    have : 0 < r ^ 2 := by positivity
    nlinarith [sq_nonneg (2 * a * p + b * r)]
  subst hr
  have hp : p ≠ 0 := by simpa using hpr
  have : 0 < p ^ 2 := by positivity
  nlinarith
namespace QOrd
variable {O : Type*} [CommRing O] [IsDomain O] {Q : QOrd O}
omit [IsDomain O] in
theorem IsPF.of_comp {a b c p q r w : ℤ} (h : Q.IsPF a b c) (hdet : p * w - q * r = 1) :
    Q.IsPF (a * p ^ 2 + b * p * r + c * r ^ 2) (2 * a * p * q + b * (p * w + q * r) + 2 * c * r * w)
      (a * q ^ 2 + b * q * w + c * w ^ 2) := by
  have hdisc : 4 * (a * p ^ 2 + b * p * r + c * r ^ 2) * (a * q ^ 2 + b * q * w + c * w ^ 2) -
      (2 * a * p * q + b * (p * w + q * r) + 2 * c * r * w) ^ 2 = 4 * a * c - b ^ 2 := by
    linear_combination (4 * a * c - b ^ 2) * (p * w - q * r + 1) * hdet
  have hΔ : 0 < 4 * a * c - b ^ 2 := by
    have := h.disc; have := Q.neg; omega
  refine ⟨form_pos h.pos hΔ ?_, by rw [← h.disc]; linear_combination hdisc, ?_⟩
  · by_contra hcon
    push Not at hcon
    rw [hcon.1, hcon.2] at hdet
    simp at hdet
  · rw [prim_iff]
    intro d hda hdb hdc
    have hp := prim_iff.1 h.prim
    have comb : ∀ u v w' : ℤ, d ∣ u * (a * p ^ 2 + b * p * r + c * r ^ 2) +
        v * (2 * a * p * q + b * (p * w + q * r) + 2 * c * r * w) +
        w' * (a * q ^ 2 + b * q * w + c * w ^ 2) := fun u v w' =>
      dvd_add (dvd_add (hda.mul_left u) (hdb.mul_left v)) (hdc.mul_left w')
    apply hp d
    · have ea : a = w ^ 2 * (a * p ^ 2 + b * p * r + c * r ^ 2) +
          (-w * r) * (2 * a * p * q + b * (p * w + q * r) + 2 * c * r * w) +
          r ^ 2 * (a * q ^ 2 + b * q * w + c * w ^ 2) := by
        linear_combination (-a * (p * w - q * r + 1)) * hdet
      rw [ea]; exact comb _ _ _
    · have eb : b = (-2 * w * q) * (a * p ^ 2 + b * p * r + c * r ^ 2) +
          (w * p + q * r) * (2 * a * p * q + b * (p * w + q * r) + 2 * c * r * w) +
          (-2 * r * p) * (a * q ^ 2 + b * q * w + c * w ^ 2) := by
        linear_combination (-b * (p * w - q * r + 1)) * hdet
      rw [eb]; exact comb _ _ _
    · have ec : c = q ^ 2 * (a * p ^ 2 + b * p * r + c * r ^ 2) +
          (-q * p) * (2 * a * p * q + b * (p * w + q * r) + 2 * c * r * w) +
          p ^ 2 * (a * q ^ 2 + b * q * w + c * w ^ 2) := by
        linear_combination (-c * (p * w - q * r + 1)) * hdet
      rw [ec]; exact comb _ _ _
end QOrd
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.ClassGroup.CoprimeValue
section
section
namespace RamanujanPetersson
theorem local_value {a b c : ℤ} (hp : Int.gcd (Int.gcd a b) c = 1) (ℓ : ℕ) (hℓ : ℓ.Prime) :
    ∃ x y : ℕ, x ≤ 1 ∧ y ≤ 1 ∧ ¬ (ℓ : ℤ) ∣ a * x ^ 2 + b * x * y + c * y ^ 2 := by
  by_contra hcon
  push Not at hcon
  have h1 := hcon 1 0 (by norm_num) (by norm_num)
  have h2 := hcon 0 1 (by norm_num) (by norm_num)
  have h3 := hcon 1 1 (by norm_num) (by norm_num)
  simp only [Nat.cast_one, Nat.cast_zero] at h1 h2 h3
  have ha : (ℓ : ℤ) ∣ a := by simpa using h1
  have hc : (ℓ : ℤ) ∣ c := by simpa using h2
  have hs : (ℓ : ℤ) ∣ a + b + c := by simpa [pow_two, mul_one, one_mul] using h3
  have hb : (ℓ : ℤ) ∣ b := by
    have : b = (a + b + c) - a - c := by ring
    rw [this]; exact dvd_sub (dvd_sub hs ha) hc
  have := (prim_iff.1 hp) ℓ ha hb hc
  have h1' : (ℓ : ℤ) ∣ 1 := this
  have := Int.eq_one_of_dvd_one (by positivity) h1'
  have : ℓ = 1 := by exact_mod_cast this
  exact hℓ.ne_one this
theorem exists_coprime_value {a b c : ℤ} (hp : Int.gcd (Int.gcd a b) c = 1) (m : ℕ) (hm : 0 < m) :
    ∃ x y : ℤ, Int.gcd x y = 1 ∧ Nat.Coprime (a * x ^ 2 + b * x * y + c * y ^ 2).natAbs m := by
  classical
  by_cases hm1 : m = 1
  · exact ⟨1, 0, by simp, by simp [hm1]⟩
  choose! X Y hX hY hF using (fun ℓ (hℓ : ℓ.Prime) => local_value hp ℓ hℓ)
  set S := m.primeFactors with hS
  have hne : ∀ i ∈ S, (id i) ≠ 0 := fun i hi => (Nat.prime_of_mem_primeFactors hi).ne_zero
  have hpair : (↑S : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := fun i hi j hj hij =>
    (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi) (Nat.prime_of_mem_primeFactors hj)).2 hij
  obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset X id S hne hpair
  obtain ⟨y, hy⟩ := Nat.chineseRemainderOfFinset Y id S hne hpair
  have hval : ∀ ℓ ∈ S, ¬ (ℓ : ℤ) ∣ a * (x : ℤ) ^ 2 + b * x * y + c * (y : ℤ) ^ 2 := by
    intro ℓ hℓ hdvd
    have hprime := Nat.prime_of_mem_primeFactors hℓ
    have h1 : (x : ℤ) ≡ (X ℓ : ℤ) [ZMOD ℓ] := Int.natCast_modEq_iff.2 (hx ℓ hℓ)
    have h2 : (y : ℤ) ≡ (Y ℓ : ℤ) [ZMOD ℓ] := Int.natCast_modEq_iff.2 (hy ℓ hℓ)
    have h3 : a * (x : ℤ) ^ 2 + b * x * y + c * (y : ℤ) ^ 2 ≡
        a * (X ℓ : ℤ) ^ 2 + b * (X ℓ) * (Y ℓ) + c * (Y ℓ : ℤ) ^ 2 [ZMOD ℓ] :=
      Int.ModEq.add (Int.ModEq.add ((h1.pow 2).mul_left a) ((h1.mul_left b).mul h2))
        ((h2.pow 2).mul_left c)
    exact hF ℓ hprime ((Int.modEq_zero_iff_dvd).1
      (h3.symm.trans ((Int.modEq_zero_iff_dvd).2 hdvd)))
  have hcop : Nat.Coprime (a * (x : ℤ) ^ 2 + b * x * y + c * (y : ℤ) ^ 2).natAbs m := by
    refine (Nat.coprime_of_dvd (fun k hk hkm hkf => ?_)).symm
    exact hval k (Nat.mem_primeFactors.2 ⟨hk, hkm, hm.ne'⟩) (Int.natCast_dvd.2 hkf)
  have hxy : 0 < Int.gcd (x : ℤ) y := by
    rcases Nat.eq_zero_or_pos (Int.gcd (x : ℤ) y) with h | h
    · exfalso
      have hx0 : (x : ℤ) = 0 ∧ (y : ℤ) = 0 := Int.gcd_eq_zero_iff.1 h
      rw [hx0.1, hx0.2] at hcop
      exact hm1 (by simpa using hcop)
    · exact h
  obtain ⟨g, x', y', hg, hgcd, hxe, hye⟩ := Int.exists_gcd_one' hxy
  refine ⟨x', y', hgcd, ?_⟩
  have hdvd : (a * x' ^ 2 + b * x' * y' + c * y' ^ 2).natAbs ∣
      (a * (x : ℤ) ^ 2 + b * x * y + c * (y : ℤ) ^ 2).natAbs := by
    rw [hxe, hye]
    refine Int.natAbs_dvd_natAbs.2 ⟨(g : ℤ) ^ 2, by ring⟩
  exact Nat.Coprime.coprime_dvd_left hdvd hcop
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.ClassGroup.CoprimeRep
section
noncomputable section
namespace RamanujanPetersson
namespace QOrd
variable {O : Type*} [CommRing O] [IsDomain O] {Q : QOrd O}
theorem exists_invt_coprime (Q : QOrd O) (m : ℕ) (hm : 0 < m) (c : ClassGroup O) :
    ∃ (I : Ideal O) (h : Invt I), h.cls = c ∧ (Nat.card (O ⧸ I)).Coprime m := by
  obtain ⟨a, b, c', hpf, hc⟩ := exists_form_cls (Q := Q) c
  obtain ⟨x, y, hxy, hcop⟩ := exists_coprime_value hpf.prim m hm
  obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, x * u + y * v = 1 := by
    have := Int.isCoprime_iff_gcd_eq_one.2 hxy
    obtain ⟨u, v, h⟩ := this
    exact ⟨u, v, by linarith⟩
  have hdet : x * u - (-v) * y = 1 := by linarith
  have hpf' := IsPF.of_comp hpf hdet
  refine ⟨Q.Iform (a * x ^ 2 + b * x * y + c' * y ^ 2)
    (2 * a * x * (-v) + b * (x * u + (-v) * y) + 2 * c' * y * u), hpf'.invt, ?_, ?_⟩
  · have := cls_comp hpf hpf' hdet rfl rfl
    rw [← hc]
    exact this
  · change Nat.Coprime (Nat.card (O ⧸ Q.Iq _ _)) m
    rw [natCard_quot hpf'.normEq]
    exact hcop
end QOrd
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.ClassGroup.Bridge
section
noncomputable section
namespace RamanujanPetersson
open Submodule
theorem exists_qord (R : Type*) [CommRing R] [IsDomain R] [Module.Finite ℤ R]
    (hrank : Module.finrank ℤ R = 2)
    (hprim : ∀ (n : ℤ) (r : R), n ≠ 0 → n • r ∈ Set.range (Int.cast : ℤ → R) →
      r ∈ Set.range (Int.cast : ℤ → R))
    (hneg : ∀ (s m : ℤ) (u : R), u ^ 2 = (s : R) * u - m →
      u ∉ Set.range (Int.cast : ℤ → R) → s ^ 2 - 4 * m < 0) [CharZero R] :
    Nonempty (QOrd R) := by
  classical
  set L : Submodule ℤ R := Submodule.span ℤ {(1 : R)} with hLdef
  have hL : ∀ z : R, z ∈ L ↔ z ∈ Set.range (Int.cast : ℤ → R) := fun z => by
    rw [hLdef, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, by simp⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, by simp⟩
  have hL1 : Module.finrank ℤ L = 1 := by
    have h1 := finrank_span_eq_card (R := ℤ)
      (linearIndependent_unique_iff.2 one_ne_zero : LinearIndependent ℤ ![(1 : R)])
    rw [Matrix.range_cons_empty, Fintype.card_fin] at h1
    exact h1
  have hM : Module.finrank ℤ (R ⧸ L) = 1 := by
    have := Submodule.finrank_quotient_add_finrank L
    omega
  have : NoZeroSMulDivisors ℤ (R ⧸ L) := ⟨by
    intro n x hx
    by_cases hn : n = 0
    · exact Or.inl hn
    right
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective L x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hL] at hx
    rw [Submodule.Quotient.mk_eq_zero, hL]
    exact hprim n r hn hx⟩
  have : Module.Finite ℤ (R ⧸ L) := inferInstance
  have : Module.Free ℤ (R ⧸ L) := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasisOfFinrankEq ℤ (R ⧸ L) hM
  obtain ⟨ω, hω⟩ := Submodule.Quotient.mk_surjective L (b 0)
  have hcoord : ∀ z : R, ∃ n k : ℤ, z = (n : R) + (k : R) * ω := by
    intro z
    have hz := b.sum_repr (Submodule.Quotient.mk z)
    rw [Fin.sum_univ_one] at hz
    set k := b.repr (Submodule.Quotient.mk z) 0 with hk
    have hmem : z - k • ω ∈ L := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
        hω, hz, sub_self]
    obtain ⟨n, hn⟩ := (hL _).1 hmem
    exact ⟨n, k, by rw [hn]; simp [zsmul_eq_mul]⟩
  have hmkcast : ∀ n : ℤ, (Submodule.Quotient.mk (n : R) : R ⧸ L) = 0 := fun n =>
    (Submodule.Quotient.mk_eq_zero L).2 ((hL _).2 ⟨n, rfl⟩)
  have hmk : ∀ n k : ℤ, (Submodule.Quotient.mk ((n : R) + (k : R) * ω) : R ⧸ L) = k • b 0 := by
    intro n k
    rw [Submodule.Quotient.mk_add, hmkcast, zero_add, ← zsmul_eq_mul, Submodule.Quotient.mk_smul,
      hω]
  have huniq : ∀ n k n' k' : ℤ, (n : R) + (k : R) * ω = (n' : R) + (k' : R) * ω →
      n = n' ∧ k = k' := by
    intro n k n' k' h
    have h1 := congrArg (Submodule.Quotient.mk (p := L)) h
    rw [hmk, hmk] at h1
    have h2 := congrArg (fun v => b.repr v 0) h1
    simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one] at h2
    subst h2
    refine ⟨?_, rfl⟩
    have : (n : R) = n' := by simpa using h
    exact Int.cast_injective this
  obtain ⟨n, k, hsq⟩ := hcoord (ω ^ 2)
  have hrel : ω ^ 2 = (k : R) * ω - ((-n : ℤ) : R) := by rw [hsq]; push_cast; ring
  have hωnot : ω ∉ Set.range (Int.cast : ℤ → R) := by
    rintro ⟨j, hj⟩
    have : (Submodule.Quotient.mk ω : R ⧸ L) = 0 := by rw [← hj]; exact hmkcast j
    rw [hω] at this
    exact b.ne_zero 0 this
  exact ⟨{ ω := ω, s := k, m := -n
           basis := fun z => by
             obtain ⟨n', k', hz⟩ := hcoord z
             exact ⟨(n', k'), hz, fun uv huv => by
               have := huniq _ _ _ _ (hz.symm.trans huv)
               exact Prod.ext this.1.symm this.2.symm⟩
           rel := hrel
           neg := hneg k (-n) ω hrel hωnot }⟩
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.ClassGroup.Count
section
section
namespace RamanujanPetersson
theorem reduced_unique {R R' : QForm} (hR : IsReducedForm R.1 R.2.1 R.2.2)
    (hR' : IsReducedForm R'.1 R'.2.1 R'.2.2) (γ : Gam) (h : R' = R.comp (γ : M2)) : R' = R := by
  have hne : redW (R.comp (γ : M2)) ≠ 0 := by
    rw [← h]
    simp only [redW, hR', ite_true]
    unfold hurwitzWeight
    split_ifs <;> norm_num
  have hmem := ent_mem_of_redW hR hne
  have := (stabSet_spec hmem).2
  rw [h, coe_eq_tmat]
  exact this
namespace QOrd
variable {O : Type*} [CommRing O] [IsDomain O] (Q : QOrd O)
noncomputable def redPrim : Finset QForm :=
  (redForms_hz (4 * Q.m - Q.s ^ 2)).filter (fun x => Int.gcd (Int.gcd x.1 x.2.1) x.2.2 = 1)
variable {Q}
omit [IsDomain O] in
theorem mem_redPrim {x : QForm} :
    x ∈ Q.redPrim ↔ IsReducedForm x.1 x.2.1 x.2.2 ∧ Q.IsPF x.1 x.2.1 x.2.2 := by
  have hΔ : 0 < 4 * Q.m - Q.s ^ 2 := by have := Q.neg; omega
  unfold redPrim
  rw [Finset.mem_filter, mem_redForms_hz hΔ]
  constructor
  · rintro ⟨⟨hr, hd⟩, hp⟩
    exact ⟨hr, hr.1, hd, hp⟩
  · rintro ⟨hr, hpf⟩
    exact ⟨⟨hr, hpf.disc⟩, hpf.prim⟩
theorem comp_eq (a b c : ℤ) (g : M2) :
    QForm.comp (a, b, c) g =
      (a * g 0 0 ^ 2 + b * g 0 0 * g 1 0 + c * g 1 0 ^ 2,
        2 * a * g 0 0 * g 0 1 + b * (g 0 0 * g 1 1 + g 0 1 * g 1 0) + 2 * c * g 1 0 * g 1 1,
        a * g 0 1 ^ 2 + b * g 0 1 * g 1 1 + c * g 1 1 ^ 2) := rfl
theorem det_gam (g : Gam) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have := g.2
  rw [Matrix.det_fin_two] at this
  exact this
noncomputable def redPhi (x : Q.redPrim) : ClassGroup O := Q.Phi (mem_redPrim.1 x.2).2
theorem redPhi_injective : Function.Injective (redPhi (Q := Q)) := by
  rintro ⟨⟨a, b, c⟩, hx⟩ ⟨⟨a2, b2, c2⟩, hy⟩ heq
  have hx' := mem_redPrim.1 hx
  have hy' := mem_redPrim.1 hy
  obtain ⟨p, q, r, w, hdet, ha, hb, hc⟩ := eq_comp hx'.2 hy'.2 heq
  let γ : Gam := ⟨!![p, q; r, w], by simp [Matrix.det_fin_two, hdet]⟩
  have hcomp : ((a2, b2, c2) : QForm) = QForm.comp (a, b, c) (γ : M2) := by
    rw [comp_eq]
    simp only [Prod.mk.injEq]
    simp only at ha hb hc
    exact ⟨ha, hb, hc⟩
  have := reduced_unique hx'.1 hy'.1 γ hcomp
  exact Subtype.ext this.symm
theorem redPhi_surjective : Function.Surjective (redPhi (Q := Q)) := by
  intro c
  obtain ⟨a, b, c', hpf, hc⟩ := exists_form_cls (Q := Q) c
  have hΔ : 0 < 4 * a * c' - b ^ 2 := by have := hpf.disc; have := Q.neg; omega
  obtain ⟨γ, hγ⟩ := exists_reduced_hz a.toNat (a, b, c') (Int.toNat_of_nonneg hpf.pos.le).symm
    hpf.pos hΔ
  have hdet := det_gam γ
  have hpf' := IsPF.of_comp hpf hdet
  rw [comp_eq] at hγ
  have hmem : ((a * γ 0 0 ^ 2 + b * γ 0 0 * γ 1 0 + c' * γ 1 0 ^ 2,
        2 * a * γ 0 0 * γ 0 1 + b * (γ 0 0 * γ 1 1 + γ 0 1 * γ 1 0) + 2 * c' * γ 1 0 * γ 1 1,
        a * γ 0 1 ^ 2 + b * γ 0 1 * γ 1 1 + c' * γ 1 1 ^ 2) : QForm) ∈ Q.redPrim := by
    rw [mem_redPrim]
    exact ⟨hγ, hpf'⟩
  refine ⟨⟨_, hmem⟩, ?_⟩
  rw [← hc]
  unfold redPhi
  exact cls_comp hpf (mem_redPrim.1 hmem).2 hdet rfl rfl
theorem card_classGroup_eq_redPrim : Nat.card (ClassGroup O) = Q.redPrim.card := by
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨redPhi_injective (Q := Q), redPhi_surjective⟩)]
  simp
end QOrd
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.SupersingularMass.HasseCoeff
section
section
namespace RamanujanPetersson.SS3
open Polynomial Finset
theorem coeff_pow_geom {F : Type*} [Field F] (p : ℕ) [hp : Fact p.Prime] [CharP F p]
    (g : F[X]) (hg : g.natDegree < 2 * p - 1) (n : ℕ) :
    (g ^ (∑ k ∈ range n, p ^ k)).coeff (p ^ n - 1) =
      (g.coeff (p - 1)) ^ (∑ k ∈ range n, p ^ k) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  induction n with
  | zero => simp
  | succ n ih =>
    set S := ∑ k ∈ range n, p ^ k with hS
    have hS' : ∑ k ∈ range (n + 1), p ^ k = 1 + p * S := by
      rw [Finset.sum_range_succ', hS, Finset.mul_sum]
      simp [pow_succ, mul_comm, add_comm]
    rw [hS']
    set h := g ^ S with hh
    have hpow : g ^ (1 + p * S) = g * h ^ p := by
      rw [pow_add, pow_one, pow_mul', hh]
    rw [hpow]
    have hexp : h ^ p = (expand F p h).map (frobenius F p) := (map_frobenius_expand p h).symm
    have hpn : 1 ≤ p ^ n := Nat.one_le_pow _ _ (by omega)
    have hN : p ^ (n + 1) - 1 = (p - 1) + p * (p ^ n - 1) := by
      rw [pow_succ]
      zify [hpn, show 1 ≤ p by omega, show 1 ≤ p ^ n * p from by nlinarith]
      ring
    rw [coeff_mul, Finset.sum_eq_single (p - 1, p * (p ^ n - 1))]
    · simp only
      rw [hexp, coeff_map, coeff_expand (by omega), ite_eq_left (Dvd.intro _ rfl),
        Nat.mul_div_cancel_left _ (by omega), ih]
      simp only [frobenius_def]
      rw [pow_add, pow_one, ← pow_mul, mul_comm S p, pow_mul]
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      simp only at hij hne
      by_cases hi : g.natDegree < i
      · simp [coeff_eq_zero_of_natDegree_lt hi]
      · by_cases hj : p ∣ j
        · exfalso
          obtain ⟨c, rfl⟩ := hj
          apply hne
          have h1 : i + p * c = (p - 1) + p * (p ^ n - 1) := by rw [← hN]; exact hij
          have hilt : i < 2 * p - 1 := lt_of_le_of_lt (not_lt.1 hi) hg
          have hcM : c = p ^ n - 1 := by
            by_contra hc
            rcases lt_or_gt_of_ne hc with hlt | hgt
            · have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hlt)
              rw [Nat.mul_succ] at this
              omega
            · have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hgt)
              rw [Nat.mul_succ] at this
              omega
          rw [hcM] at h1
          have hi' : i = p - 1 := by omega
          rw [hi', hcM]
        · have : (expand F p h).coeff j = 0 := by
            rw [coeff_expand (by omega), ite_eq_right hj]
          rw [hexp, coeff_map, this]
          simp
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      exact hN.symm
theorem mul_geom_sum_nat (p : ℕ) (hp : 2 ≤ p) (n : ℕ) :
    (p - 1) * ∑ i ∈ range n, p ^ i = p ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ihn =>
    rw [Finset.sum_range_succ, mul_add, ihn, pow_succ]
    have h1 : 1 ≤ p ^ n := Nat.one_le_pow _ _ (by omega)
    zify [h1, show 1 ≤ p by omega, show 1 ≤ p ^ n * p from by nlinarith]
    ring
theorem coeff_p_sub_one_eq_zero {F : Type*} [Field F] [Fintype F] (p n : ℕ) [hp : Fact p.Prime]
    [CharP F p] (hcard : Fintype.card F = p ^ n) (hn : 1 ≤ n) (hp2 : p ≠ 2) (a b : F)
    (h : ((X ^ 3 + C a * X + C b) ^ ((Fintype.card F - 1) / 2)).coeff (Fintype.card F - 1) = 0) :
    ((X ^ 3 + C a * X + C b) ^ ((p - 1) / 2)).coeff (p - 1) = 0 := by
  have hpo : Odd p := hp.out.odd_of_ne_two hp2
  obtain ⟨k, hk⟩ := hpo
  set f : F[X] := X ^ 3 + C a * X + C b with hf
  set m := (p - 1) / 2 with hm
  have hmk : m = k := by omega
  have hdeg : (f ^ m).natDegree < 2 * p - 1 := by
    refine lt_of_le_of_lt natDegree_pow_le ?_
    have h3 : f.natDegree ≤ 3 := by rw [hf]; compute_degree
    have := Nat.mul_le_mul_left m h3
    omega
  have hp2' : 2 ≤ p := hp.out.two_le
  have hgeom : (p - 1) * ∑ i ∈ range n, p ^ i = p ^ n - 1 := mul_geom_sum_nat p hp2' n
  have hexp : (Fintype.card F - 1) / 2 = m * ∑ i ∈ range n, p ^ i := by
    have h2m : (p - 1) = 2 * m := by omega
    have e : (p - 1) * ∑ i ∈ range n, p ^ i = 2 * (m * ∑ i ∈ range n, p ^ i) := by
      rw [h2m]; ring
    rw [hcard, ← hgeom, e]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [hexp, hcard, pow_mul, coeff_pow_geom p (f ^ m) hdeg n] at h
  have hS : ∑ i ∈ range n, p ^ i ≠ 0 := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp
  exact (pow_eq_zero_iff hS).1 h
theorem coeff_q_eq_pow {F : Type*} [Field F] [Fintype F] (p n : ℕ) [hp : Fact p.Prime]
    [CharP F p] (hcard : Fintype.card F = p ^ n) (hp2 : p ≠ 2) (a b : F) :
    ((X ^ 3 + C a * X + C b) ^ ((Fintype.card F - 1) / 2)).coeff (Fintype.card F - 1) =
      (((X ^ 3 + C a * X + C b) ^ ((p - 1) / 2)).coeff (p - 1)) ^ ∑ i ∈ range n, p ^ i := by
  have hpo : Odd p := hp.out.odd_of_ne_two hp2
  obtain ⟨k, hk⟩ := hpo
  set f : F[X] := X ^ 3 + C a * X + C b with hf
  set m := (p - 1) / 2 with hm
  have hmk : m = k := by omega
  have hdeg : (f ^ m).natDegree < 2 * p - 1 := by
    refine lt_of_le_of_lt natDegree_pow_le ?_
    have h3 : f.natDegree ≤ 3 := by rw [hf]; compute_degree
    have := Nat.mul_le_mul_left m h3
    omega
  have hp2' : 2 ≤ p := hp.out.two_le
  have hgeom : (p - 1) * ∑ i ∈ range n, p ^ i = p ^ n - 1 := mul_geom_sum_nat p hp2' n
  have hexp : (Fintype.card F - 1) / 2 = m * ∑ i ∈ range n, p ^ i := by
    have h2m : (p - 1) = 2 * m := by omega
    have e : (p - 1) * ∑ i ∈ range n, p ^ i = 2 * (m * ∑ i ∈ range n, p ^ i) := by
      rw [h2m]; ring
    rw [hcard, ← hgeom, e]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [hexp, hcard, pow_mul, coeff_pow_geom p (f ^ m) hdeg n]
end RamanujanPetersson.SS3
end
end

-- RamanujanPetersson.Modular.Deuring.Ell.HasseInvariant
section
section
namespace RamanujanPetersson.Ell
open Polynomial
lemma isElliptic_shortW' {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (a b : F)
    (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) : (shortW a b).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  have hΔ : (shortW a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
    simp only [shortW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have h16 : (16 : F) ≠ 0 := by
    have : (16 : F) = 2 ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero 4 h2
  rw [hΔ]
  exact mul_ne_zero (neg_ne_zero.mpr h16) h
lemma sum_pow_field {F : Type*} [Field F] [Fintype F] (k : ℕ) (hk : k ≠ 0) :
    ∑ x : F, x ^ k = if Fintype.card F - 1 ∣ k then -1 else 0 := by
  classical
  let φ : Fˣ ↪ F := ⟨fun x ↦ x, Units.val_injective⟩
  have : Finset.univ.map φ = Finset.univ \ {0} := by
    ext x
    simpa only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Finset.mem_sdiff, Finset.mem_singleton, φ] using! isUnit_iff_ne_zero
  calc ∑ x : F, x ^ k = ∑ x ∈ Finset.univ \ {(0 : F)}, x ^ k := by
        rw [← Finset.sum_sdiff ({0} : Finset F).subset_univ, Finset.sum_singleton, zero_pow hk, add_zero]
    _ = ∑ x : Fˣ, (x ^ k : F) := by simp [φ, ← this, Finset.univ.sum_map φ]
    _ = _ := FiniteField.sum_pow_units F k
theorem traceFrob_cast_eq_coeff {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) (a b : F) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    ((traceFrob (shortW a b) : ℤ) : F) =
      ((X ^ 3 + C a * X + C b) ^ ((Fintype.card F - 1) / 2)).coeff (Fintype.card F - 1) := by
  classical
  have hF : ringChar F ≠ 2 := fun h => by
    have := FiniteField.even_card_iff_char_two.mp h; have := Nat.odd_iff.mp hq; omega
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have := isElliptic_shortW' h2 a b h
  rw [traceFrob_eq_neg_sum hF (shortW a b) rfl rfl]
  set q := Fintype.card F with hqdef
  obtain ⟨n, hn⟩ := hq
  have hq3 : 3 ≤ q := by
    have : 1 < q := Fintype.one_lt_card
    omega
  set m := (q - 1) / 2 with hm
  have hmq : q / 2 = m := by omega
  have hmn : m = n := by omega
  set f : F[X] := X ^ 3 + C a * X + C b with hf
  push_cast
  have hchi : ∀ x : F, ((quadraticChar F (x ^ 3 + (shortW a b).a₂ * x ^ 2 +
      (shortW a b).a₄ * x + (shortW a b).a₆) : ℤ) : F) = (f ^ m).eval x := by
    intro x
    rw [quadraticChar_eq_pow_of_char_ne_two' hF, hmq]
    simp [hf, shortW]
  simp only [hchi]
  have hdeg : (f ^ m).natDegree ≤ 3 * m := by
    refine (natDegree_pow_le).trans ?_
    have : f.natDegree ≤ 3 := by
      rw [hf]; compute_degree
    nlinarith
  have hcard : (Fintype.card F : F) = 0 := FiniteField.cast_card_eq_zero F
  have key : ∑ x : F, (f ^ m).eval x = - (f ^ m).coeff (q - 1) := by
    simp_rw [eval_eq_sum_range' (n := 3 * m + 1) (Nat.lt_succ_of_le hdeg)]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_eq_single_of_mem (q - 1)]
    · rw [sum_pow_field (q - 1) (by omega), ite_eq_left (dvd_refl _)]
      ring
    · simp only [Finset.mem_range]; omega
    · intro k hk hne
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp [hcard]
      · rw [sum_pow_field k hpos.ne', ite_eq_right, mul_zero]
        intro hdvd
        simp only [Finset.mem_range] at hk
        obtain ⟨c, hc⟩ := hdvd
        rcases c with _ | _ | c
        · omega
        · omega
        · have h1 : 2 * (q - 1) ≤ k := by rw [hc]; nlinarith
          omega
  rw [key, neg_neg]
end RamanujanPetersson.Ell
end
end

-- RamanujanPetersson.Modular.Deuring.SupersingularMass.Orbit
section
section
namespace RamanujanPetersson.SS3
open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem orbit_card_mul_autCard (x : F × F) :
    #(Finset.univ.image (fun u : Fˣ => scaleAB u x)) * autCard x = Fintype.card F - 1 := by
  classical
  let : SMul Fˣ (F × F) := ⟨scaleAB⟩
  let : MulAction Fˣ (F × F) := scaleAction
  have hset : (MulAction.orbit Fˣ x : Set (F × F)) =
      ↑(Finset.univ.image (fun u : Fˣ => scaleAB u x)) := by
    ext y
    simp [MulAction.mem_orbit_iff, eq_comm]
    rfl
  have h1 := MulAction.card_orbit_mul_card_stabilizer_eq_card_group Fˣ x
  simp only [← Nat.card_eq_fintype_card] at h1
  have hc1 : Nat.card (MulAction.orbit Fˣ x) =
      #(Finset.univ.image (fun u : Fˣ => scaleAB u x)) := by
    rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hc2 : Nat.card (MulAction.stabilizer Fˣ x) = autCard x := by
    rw [Nat.card_eq_fintype_card, autCard]
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun u => MulAction.mem_stabilizer_iff)
  have e : #(Finset.univ.image (fun u : Fˣ => scaleAB u x)) * autCard x = Nat.card Fˣ := by
    rw [← hc1, ← hc2]; exact h1
  rw [e, Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units]
end RamanujanPetersson.SS3
end
end

-- RamanujanPetersson.Modular.Deuring.SupersingularMass.Aut
section
section
namespace RamanujanPetersson.SS3
open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
omit [DecidableEq F] in
lemma exists_primitiveRoot_twelve (h : 12 ∣ Fintype.card F - 1) :
    ∃ ω : F, IsPrimitiveRoot ω 12 := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  rw [Nat.card_eq_fintype_card, Fintype.card_units] at hg
  obtain ⟨m, hm⟩ := h
  have hm0 : 0 < m := by
    have : 1 < Fintype.card F := Fintype.one_lt_card
    omega
  refine ⟨((g ^ m : Fˣ) : F), ?_⟩
  have h0 : IsPrimitiveRoot g (Fintype.card F - 1) := hg ▸ IsPrimitiveRoot.orderOf g
  have h1 := h0.pow_of_dvd (p := m) hm0.ne' ⟨12, by omega⟩
  have e : (Fintype.card F - 1) / m = 12 := by rw [hm]; exact Nat.mul_div_cancel 12 hm0
  rw [e] at h1
  exact h1.map_of_injective (f := Units.coeHom F) Units.val_injective
lemma card_le_autCard_of_pow_eq_one (x : F × F) (k : ℕ) (hk : 0 < k)
    (hex : ∃ ζ : F, IsPrimitiveRoot ζ k)
    (hst : ∀ u : Fˣ, (u : F) ^ k = 1 → scaleAB u x = x) : k ≤ autCard x := by
  obtain ⟨ζ, hζ⟩ := hex
  have hζu : IsUnit ζ := hζ.isUnit hk.ne'
  let z : Fˣ := hζu.unit
  have hz : IsPrimitiveRoot z k :=
    IsPrimitiveRoot.of_map_of_injective (f := Units.coeHom F) (by simpa [z] using hζ)
      Units.val_injective
  have hinj : Function.Injective (fun i : Fin k => z ^ (i : ℕ)) := by
    intro i j hij
    exact Fin.ext (hz.pow_inj i.2 j.2 hij)
  calc k = (Finset.univ : Finset (Fin k)).card := by simp
    _ = (Finset.univ.image (fun i : Fin k => z ^ (i : ℕ))).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ autCard x := by
        apply Finset.card_le_card
        intro u hu
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply hst
        have := hz.pow_eq_one
        have h3 : (z : F) ^ k = 1 := by simpa using congrArg Units.val this
        push_cast
        rw [← pow_mul, mul_comm, pow_mul, h3, one_pow]
lemma autCard_ge (h12 : 12 ∣ Fintype.card F - 1) (x : F × F) :
    (if x.1 = 0 then 6 else if x.2 = 0 then 4 else 2) ≤ autCard x := by
  obtain ⟨ω, hω⟩ := exists_primitiveRoot_twelve (F := F) h12
  obtain ⟨a, b⟩ := x
  by_cases ha : a = 0
  · simp only [ha, ite_true]
    refine card_le_autCard_of_pow_eq_one (0, b) 6 (by norm_num)
      ⟨ω ^ 2, by simpa using hω.pow_of_dvd (p := 2) (by norm_num) (by norm_num)⟩ ?_
    intro u hu
    simp only [scaleAB, Prod.mk.injEq]
    refine ⟨by simp [], ?_⟩
    rw [hu, one_mul]
  by_cases hb : b = 0
  · simp only [ha, hb, ite_false, ite_true]
    refine card_le_autCard_of_pow_eq_one (a, 0) 4 (by norm_num)
      ⟨ω ^ 3, by simpa using hω.pow_of_dvd (p := 3) (by norm_num) (by norm_num)⟩ ?_
    intro u hu
    simp only [scaleAB, Prod.mk.injEq]
    refine ⟨by rw [hu, one_mul], by simp []⟩
  · simp only [ha, hb, ite_false]
    refine card_le_autCard_of_pow_eq_one (a, b) 2 (by norm_num)
      ⟨ω ^ 6, by simpa using hω.pow_of_dvd (p := 6) (by norm_num) (by norm_num)⟩ ?_
    intro u hu
    simp only [scaleAB, Prod.mk.injEq]
    have h4 : (u : F) ^ 4 = 1 := by rw [show 4 = 2 * 2 by rfl, pow_mul, hu, one_pow]
    have h6 : (u : F) ^ 6 = 1 := by rw [show 6 = 2 * 3 by rfl, pow_mul, hu, one_pow]
    rw [h4, h6, one_mul, one_mul]
    exact ⟨rfl, rfl⟩
lemma card_pow_eq_one_le (k : ℕ) (hk : 0 < k) :
    #{u : Fˣ | (u : F) ^ k = 1} ≤ k := by
  calc #{u : Fˣ | (u : F) ^ k = 1}
      ≤ #(Polynomial.nthRootsFinset k (1 : F)) := by
        refine Finset.card_le_card_of_injOn (fun u => (u : F)) ?_ (Units.val_injective.injOn)
        intro u hu
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu
        simp [Polynomial.mem_nthRootsFinset hk, hu]
    _ ≤ k := by
        rw [Polynomial.nthRootsFinset]
        refine le_trans (le_of_eq ?_)
          ((Multiset.toFinset_card_le (Polynomial.nthRoots k (1 : F))).trans
            (Polynomial.card_nthRoots k 1))
        congr
        exact Subsingleton.elim _ _
lemma autCard_le (x : F × F) (hx : x.1 ≠ 0 ∨ x.2 ≠ 0) :
    autCard x ≤ (if x.1 = 0 then 6 else if x.2 = 0 then 4 else 2) := by
  obtain ⟨a, b⟩ := x
  simp only at hx ⊢
  by_cases ha : a = 0
  · have hb : b ≠ 0 := hx.resolve_left (by simpa using not_not.2 ha)
    simp only [ha, ite_true]
    refine le_trans (Finset.card_le_card ?_) (card_pow_eq_one_le 6 (by norm_num))
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, scaleAB, Prod.mk.injEq] at hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := hu.2
    have h6 : (u : F) ^ 6 * b = 1 * b := by rw [this, one_mul]
    exact mul_right_cancel₀ hb h6
  · by_cases hb : b = 0
    · simp only [ha, hb, ite_false, ite_true]
      refine le_trans (Finset.card_le_card ?_) (card_pow_eq_one_le 4 (by norm_num))
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, scaleAB, Prod.mk.injEq] at hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h4 : (u : F) ^ 4 * a = 1 * a := by rw [hu.1, one_mul]
      exact mul_right_cancel₀ ha h4
    · simp only [ha, hb, ite_false]
      refine le_trans (Finset.card_le_card ?_) (card_pow_eq_one_le 2 (by norm_num))
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, scaleAB, Prod.mk.injEq] at hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h4 : (u : F) ^ 4 * a = 1 * a := by rw [hu.1, one_mul]
      have h6 : (u : F) ^ 6 * b = 1 * b := by rw [hu.2, one_mul]
      have h4' := mul_right_cancel₀ ha h4
      have h6' := mul_right_cancel₀ hb h6
      have hu0 : (u : F) ≠ 0 := u.ne_zero
      apply mul_right_cancel₀ (pow_ne_zero 4 hu0)
      calc (u : F) ^ 2 * (u : F) ^ 4 = (u : F) ^ 6 := by ring
        _ = 1 * (u : F) ^ 4 := by rw [h6', h4', one_mul]
end RamanujanPetersson.SS3
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.SS.Explicit
section
section
namespace RamanujanPetersson
private lemma shortW_Δ {F : Type*} [Field F] (a b : F) :
    (shortW a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [shortW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring
private lemma isElliptic_shortW_explicit {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (a b : F)
    (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) : (shortW a b).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, shortW_Δ]
  have h16 : (16 : F) ≠ 0 := by
    have : (16 : F) = 2 ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero 4 h2
  exact mul_ne_zero (neg_ne_zero.mpr h16) h
private lemma two_ne_zero_of_ringChar {F : Type*} [Field F] (hF : ringChar F ≠ 2) :
    (2 : F) ≠ 0 := Ring.two_ne_zero hF
theorem traceFrob_shortW_a_zero_of_not_isSquare {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (h1 : ¬ IsSquare (-1 : F)) (a : F) (ha : a ≠ 0) :
    traceFrob (shortW a 0) = 0 := by
  classical
  have h2 := two_ne_zero_of_ringChar hF
  have := isElliptic_shortW_explicit h2 a 0 (by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    exact mul_ne_zero (by
      have : (4 : F) = 2 ^ 2 := by norm_num
      rw [this]; exact pow_ne_zero _ h2) (pow_ne_zero _ ha))
  rw [traceFrob_eq_neg_sum hF _ rfl rfl, neg_eq_zero]
  have hχ : quadraticChar F (-1) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr h1
  set S := ∑ x : F, quadraticChar F (x ^ 3 + (shortW a 0).a₂ * x ^ 2 + (shortW a 0).a₄ * x +
    (shortW a 0).a₆) with hS
  have : S = -S := by
    conv_lhs => rw [hS, ← Equiv.sum_comp (Equiv.neg F)]
    rw [hS, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e : (-x) ^ 3 + (shortW a 0).a₂ * (-x) ^ 2 + (shortW a 0).a₄ * (-x) + (shortW a 0).a₆ =
        (-1) * (x ^ 3 + (shortW a 0).a₂ * x ^ 2 + (shortW a 0).a₄ * x + (shortW a 0).a₆) := by
      simp [shortW]; ring
    change quadraticChar F ((-x) ^ 3 + (shortW a 0).a₂ * (-x) ^ 2 + (shortW a 0).a₄ * (-x) +
      (shortW a 0).a₆) = _
    rw [e, map_mul, hχ]; ring
  omega
theorem traceFrob_shortW_zero_b_of_card_mod_three {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (h3 : Fintype.card F % 3 = 2) (b : F) (hb : b ≠ 0) :
    traceFrob (shortW 0 b) = 0 := by
  classical
  have h2 := two_ne_zero_of_ringChar hF
  have h27 : (27 : F) ≠ 0 := by
    intro h
    obtain ⟨n, hn, hc⟩ := FiniteField.card F (ringChar F)
    have hdv : ringChar F ∣ 27 := ringChar.dvd (by exact_mod_cast h)
    have hp3 : ringChar F = 3 := by
      have : ringChar F ∣ 3 ^ 3 := by simpa using hdv
      exact (Nat.prime_dvd_prime_iff_eq hn Nat.prime_three).mp (hn.dvd_of_dvd_pow this)
    have : 3 ∣ Fintype.card F := by
      rw [hc, hp3]; exact dvd_pow_self 3 (by exact_mod_cast n.pos.ne')
    omega
  have := isElliptic_shortW_explicit h2 0 b (by simp [h27, hb])
  rw [traceFrob_eq_neg_sum hF _ rfl rfl, neg_eq_zero]
  have hinj : Function.Injective (fun x : F => x ^ 3) := by
    intro x y hxy
    simp only at hxy
    by_cases hy : y = 0
    · subst hy; simpa using hxy
    have hx : x ≠ 0 := by
      rintro rfl
      exact hy (by simpa using hxy.symm)
    have hz : (x / y) ^ 3 = 1 := by rw [div_pow, hxy, div_self (pow_ne_zero _ hy)]
    have hz0 : x / y ≠ 0 := div_ne_zero hx hy
    have hq := FiniteField.pow_card_sub_one_eq_one (x / y) hz0
    have hk : Fintype.card F - 1 = 3 * (Fintype.card F / 3) + 1 := by
      have := Fintype.card_pos (α := F); omega
    rw [hk, pow_succ, pow_mul, hz, one_pow, one_mul] at hq
    exact (div_eq_one_iff_eq hy).mp hq
  have hbij := Finite.injective_iff_bijective.mp hinj
  have e : ∀ x : F, x ^ 3 + (shortW 0 b).a₂ * x ^ 2 + (shortW 0 b).a₄ * x + (shortW 0 b).a₆ =
      x ^ 3 + b := by
    intro x; simp [shortW]
  simp only [e]
  have h1 := Equiv.sum_comp (Equiv.ofBijective _ hbij) (fun u => quadraticChar F (u + b))
  simp only [Equiv.ofBijective_apply] at h1
  rw [h1]
  have h2' := Equiv.sum_comp (Equiv.addRight b) (fun u => quadraticChar F u)
  simp only [Equiv.coe_addRight] at h2'
  rw [h2']
  exact quadraticChar_sum_zero hF
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.SS.TwistAux
section
section
namespace RamanujanPetersson
open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
lemma sum_chi_mul_add (hF : ringChar F ≠ 2) (c : F) :
    ∑ a : F, quadraticChar F (a * (a + c)) =
      if c = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
  split_ifs with hc
  · subst hc
    have : ∀ a : F, quadraticChar F (a * (a + 0)) = if a = 0 then 0 else 1 := by
      intro a
      by_cases ha : a = 0
      · simp [ha]
      · simp only [add_zero, ha, ite_false]
        rw [← sq, map_pow, quadraticChar_sq_one ha]
    simp only [this]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const]
    have : (Finset.univ.filter fun a : F => ¬ a = 0) = Finset.univ.erase 0 := by
      ext a; simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _)]
    have := Fintype.card_pos (α := F)
    rw [Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (R := ℤ) (by omega : 1 ≤ Fintype.card F)]; simp
  · have h1 : ∀ a : F, quadraticChar F (a * (a + c)) =
        quadraticChar F (1 + c * a⁻¹) - if a = 0 then 1 else 0 := by
      intro a
      by_cases ha : a = 0
      · simp [ha]
      · simp only [ha, ite_false, sub_zero]
        have : a * (a + c) = a ^ 2 * (1 + c * a⁻¹) := by field_simp
        rw [this, map_mul, map_pow, quadraticChar_sq_one ha, one_mul]
    simp only [h1, Finset.sum_sub_distrib]
    have h2 : ∑ a : F, quadraticChar F (1 + c * a⁻¹) = 0 := by
      rw [← Equiv.sum_comp (Function.Involutive.toPerm _ (inv_involutive (G := F)))]
      simp only [Function.Involutive.coe_toPerm, inv_inv]
      rw [Fintype.sum_equiv ((Equiv.mulLeft₀ c hc).trans (Equiv.addLeft (1 : F)))
        (fun a => quadraticChar F (1 + c * a)) (fun v => quadraticChar F v) (fun a => rfl)]
      simpa using quadraticChar_sum_zero hF
    rw [h2]
    simp
lemma chi_pow_three (u : F) : quadraticChar F (u ^ 3) = quadraticChar F u := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [map_pow, pow_succ, quadraticChar_sq_one hu, one_mul]
noncomputable def charSumA (a : F) : ℤ := ∑ x : F, quadraticChar F (x ^ 3 + a * x)
lemma charSumA_sq_mul {u : F} (hu : u ≠ 0) (a : F) :
    charSumA (u ^ 2 * a) = quadraticChar F u * charSumA a := by
  unfold charSumA
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ u hu), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  change quadraticChar F ((u * y) ^ 3 + u ^ 2 * a * (u * y)) = _
  have : (u * y) ^ 3 + u ^ 2 * a * (u * y) = u ^ 3 * (y ^ 3 + a * y) := by ring
  rw [this, map_mul, chi_pow_three]
lemma sum_chi_shift (hF : ringChar F ≠ 2) (e c : F) :
    ∑ a : F, quadraticChar F ((a + e) * ((a + e) + c)) =
      if c = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
  rw [← sum_chi_mul_add hF c]
  exact Fintype.sum_equiv (Equiv.addRight e) _ _ (fun a => rfl)
lemma sum_chi_eq_zero' (hF : ringChar F ≠ 2) : ∑ x : F, quadraticChar F x = 0 := by
  simpa using quadraticChar_sum_zero hF
lemma sum_chi_sq (x : F) : quadraticChar F x * quadraticChar F x = if x = 0 then 0 else 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [ite_eq_right hx, ← sq, quadraticChar_sq_one hx]
lemma sum_ite_ne_zero : ∑ a : F, (if a = 0 then (0 : ℤ) else 1) = (Fintype.card F : ℤ) - 1 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const]
  have : (Finset.univ.filter fun a : F => ¬ a = 0) = Finset.univ.erase 0 := by
    ext a; simp
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _)]
  have := Fintype.card_pos (α := F)
  rw [Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (R := ℤ) (by omega : 1 ≤ Fintype.card F)]; simp
lemma sum_charSumA_sq (hF : ringChar F ≠ 2) (h1 : IsSquare (-1 : F)) :
    ∑ a : F, charSumA a ^ 2 = 2 * Fintype.card F * (Fintype.card F - 1) := by
  have hm1 : quadraticChar F (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.2 one_ne_zero)).2 h1
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  set q : ℤ := (Fintype.card F : ℤ) with hq
  have key : ∀ x y : F, ∑ a : F, quadraticChar F (x ^ 3 + a * x) * quadraticChar F (y ^ 3 + a * y) =
      quadraticChar F x * quadraticChar F y * (q * (if y ^ 2 = x ^ 2 then 1 else 0) - 1) := by
    intro x y
    have : ∀ a : F, quadraticChar F (x ^ 3 + a * x) * quadraticChar F (y ^ 3 + a * y) =
        quadraticChar F x * quadraticChar F y *
          quadraticChar F ((a + x ^ 2) * ((a + x ^ 2) + (y ^ 2 - x ^ 2))) := by
      intro a
      have e1 : x ^ 3 + a * x = x * (a + x ^ 2) := by ring
      have e2 : y ^ 3 + a * y = y * (a + y ^ 2) := by ring
      have e3 : (a + x ^ 2) + (y ^ 2 - x ^ 2) = a + y ^ 2 := by ring
      rw [e1, e2, e3, map_mul, map_mul, map_mul]; ring
    simp only [this]
    rw [← Finset.mul_sum, sum_chi_shift hF]
    simp only [sub_eq_zero]
    split_ifs <;> simp [hq]
  have hy : ∀ x : F, ∑ y : F, quadraticChar F y * (if y ^ 2 = x ^ 2 then (1 : ℤ) else 0) =
      2 * quadraticChar F x := by
    intro x
    have : ∀ y : F, quadraticChar F y * (if y ^ 2 = x ^ 2 then (1 : ℤ) else 0) =
        (if y = x then quadraticChar F y else 0) + (if y = -x then quadraticChar F y else 0) := by
      intro y
      by_cases hy0 : y = 0
      · simp [hy0]
      by_cases hx0 : x = 0
      · simp [hx0, hy0]
      simp only [sq_eq_sq_iff_eq_or_eq_neg]
      have hxx : x ≠ -x := fun h => hx0 (by
        have : (2 : F) * x = 0 := by linear_combination h
        exact (mul_eq_zero.1 this).resolve_left h2)
      by_cases a1 : y = x
      · have : y ≠ -x := by rw [a1]; exact hxx
        simp [a1, hxx]
      · by_cases a2 : y = -x
        · simp [a2, hxx.symm]
        · simp [a1, a2]
    simp only [this, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    rw [show -x = (-1) * x by ring, map_mul, hm1]; ring
  have hsq : ∀ a : F, charSumA a ^ 2 = ∑ x : F, ∑ y : F,
      quadraticChar F (x ^ 3 + a * x) * quadraticChar F (y ^ 3 + a * y) := by
    intro a; rw [sq]; unfold charSumA; rw [Finset.sum_mul_sum]
  simp only [hsq]
  rw [Finset.sum_comm]
  have : ∀ x : F, ∑ a : F, ∑ y : F,
      quadraticChar F (x ^ 3 + a * x) * quadraticChar F (y ^ 3 + a * y) =
      ∑ y : F, quadraticChar F x * quadraticChar F y *
        (q * (if y ^ 2 = x ^ 2 then 1 else 0) - 1) := by
    intro x; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => key x y
  simp only [this]
  have e : ∀ x : F, ∑ y : F, quadraticChar F x * quadraticChar F y *
      (q * (if y ^ 2 = x ^ 2 then 1 else 0) - 1) =
      2 * q * (quadraticChar F x * quadraticChar F x) - quadraticChar F x * 0 := by
    intro x
    have := hy x
    have h0 := sum_chi_eq_zero' hF (F := F)
    calc _ = ∑ y : F, (q * quadraticChar F x *
          (quadraticChar F y * (if y ^ 2 = x ^ 2 then (1:ℤ) else 0))
          - quadraticChar F x * quadraticChar F y) := by
          refine Finset.sum_congr rfl fun y _ => ?_; ring
      _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, this, ← Finset.mul_sum, h0]; ring
  simp only [e, sum_chi_sq]
  simp only [mul_zero, sub_zero]
  rw [← Finset.mul_sum, sum_ite_ne_zero]
omit [Fintype F] [DecidableEq F] in
lemma isElliptic_shortW_aux (h2 : (2 : F) ≠ 0) (a b : F) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (shortW a b).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  have hΔ : (shortW a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
    simp only [shortW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have h16 : (16 : F) ≠ 0 := by
    have : (16 : F) = 2 ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero _ h2
  rw [hΔ]
  exact mul_ne_zero (neg_ne_zero.2 h16) h
lemma traceFrob_shortW_a_zero_eq (hF : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) :
    traceFrob (shortW a 0) = - charSumA a := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have := isElliptic_shortW_aux h2 a 0
    (by simpa using And.intro h4 (pow_ne_zero 3 ha) |> fun h => mul_ne_zero h.1 h.2)
  rw [traceFrob_eq_neg_sum hF (shortW a 0) rfl rfl]
  simp [shortW, charSumA]
lemma card_chi_pos_eq_neg (hF : ringChar F ≠ 2) :
    (#{a : F | quadraticChar F a = 1} : ℤ) = #{a : F | quadraticChar F a = -1} := by
  have h := sum_chi_eq_zero' hF (F := F)
  have e : ∀ a : F, quadraticChar F a =
      (if quadraticChar F a = 1 then 1 else 0) - (if quadraticChar F a = -1 then 1 else 0) := by
    intro a
    by_cases ha : a = 0
    · simp [ha]
    · rcases quadraticChar_dichotomy ha with h | h <;> simp [h]
  rw [Finset.sum_congr rfl (fun a _ => e a), Finset.sum_sub_distrib] at h
  simp only [Finset.sum_boole] at h
  linarith
lemma card_chi_pos_add_neg :
    (#{a : F | quadraticChar F a = 1} : ℤ) + #{a : F | quadraticChar F a = -1} =
      (Fintype.card F : ℤ) - 1 := by
  rw [← sum_ite_ne_zero]
  have e : ∀ a : F, (if a = 0 then (0 : ℤ) else 1) =
      (if quadraticChar F a = 1 then 1 else 0) + (if quadraticChar F a = -1 then 1 else 0) := by
    intro a
    by_cases ha : a = 0
    · simp [ha]
    · rcases quadraticChar_dichotomy ha with h | h <;> simp [ha, h]
  simp only [e, Finset.sum_add_distrib, Finset.sum_boole]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.SS.TwistAuxB
section
section
namespace RamanujanPetersson
open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
omit [Fintype F] [DecidableEq F] in
lemma three_ne_zero_of_ringChar (h3 : ringChar F ≠ 3) : (3 : F) ≠ 0 := by
  intro h
  have hd : ringChar F ∣ 3 := (CharP.cast_eq_zero_iff F (ringChar F) 3).1 (by exact_mod_cast h)
  rcases (Nat.dvd_prime Nat.prime_three).1 hd with h1 | h1
  · exact CharP.ringChar_ne_one h1
  · exact h3 h1
noncomputable def charSumB (b : F) : ℤ := ∑ x : F, quadraticChar F (x ^ 3 + b)
lemma charSumB_cube_mul {d : F} (hd : d ≠ 0) (b : F) :
    charSumB (d ^ 3 * b) = quadraticChar F d * charSumB b := by
  unfold charSumB
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ d hd), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  change quadraticChar F ((d * y) ^ 3 + d ^ 3 * b) = _
  have : (d * y) ^ 3 + d ^ 3 * b = d ^ 3 * (y ^ 3 + b) := by ring
  rw [this, map_mul, chi_pow_three]
lemma charSumB_zero (hF : ringChar F ≠ 2) : charSumB (0 : F) = 0 := by
  unfold charSumB
  simp only [add_zero, chi_pow_three]
  exact sum_chi_eq_zero' hF
lemma traceFrob_shortW_zero_b_eq (hF : ringChar F ≠ 2) (hF3 : ringChar F ≠ 3) {b : F}
    (hb : b ≠ 0) : traceFrob (shortW 0 b) = - charSumB b := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h3 : (3 : F) ≠ 0 := three_ne_zero_of_ringChar hF3
  have h27 : (27 : F) ≠ 0 := by
    have : (27 : F) = 3 ^ 3 := by norm_num
    rw [this]; exact pow_ne_zero _ h3
  have := isElliptic_shortW_aux h2 0 b (by simpa using mul_ne_zero h27 (pow_ne_zero 2 hb))
  rw [traceFrob_eq_neg_sum hF (shortW 0 b) rfl rfl]
  simp [shortW, charSumB]
lemma sum_chi_mul_charSumB (hF : ringChar F ≠ 2) :
    ∑ b : F, quadraticChar F b * charSumB b = 0 := by
  unfold charSumB
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ x : F, ∑ b : F, quadraticChar F b * quadraticChar F (x ^ 3 + b) =
      if x = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
    intro x
    have e := sum_chi_mul_add hF (x ^ 3)
    have hx3 : x ^ 3 = 0 ↔ x = 0 := pow_eq_zero_iff (by norm_num)
    simp only [hx3] at e
    rw [← e]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← map_mul, add_comm (x ^ 3) b]
  simp only [this]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
  rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℤ))]
  · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have := Fintype.card_pos (α := F)
    simp only [ite_true, nsmul_eq_mul, Nat.cast_sub (R := ℤ) (by omega : 1 ≤ Fintype.card F)]
    push_cast; ring
  · intro x hx; simp [(Finset.mem_erase.1 hx).1]
lemma card_units_cube_roots (h3 : Fintype.card F % 3 = 1) :
    #{z : Fˣ | z ^ 3 = 1} = 3 := by
  have hk := IsCyclic.card_powMonoidHom_ker Fˣ 3
  have hc : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  have hd : (Nat.card Fˣ).gcd 3 = 3 := by
    apply Nat.gcd_eq_right
    rw [hc]; omega
  rw [hd, Nat.card_eq_fintype_card, Fintype.card_subtype] at hk
  refine Eq.trans ?_ hk
  congr 1
lemma card_cube_eq (h3 : Fintype.card F % 3 = 1) {x : F} (hx : x ≠ 0) :
    #{y : F | y ^ 3 = x ^ 3} = 3 := by
  refine Eq.trans ?_ (card_units_cube_roots h3)
  symm
  refine Finset.card_bij (fun z _ => x * (z : F)) ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rw [mul_pow, ← Units.val_pow_eq_pow_val, hz]; simp
  · intro z1 _ z2 _ h
    exact Units.ext (mul_left_cancel₀ hx h)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hy0 : y ≠ 0 := by
      rintro rfl; simp at hy; exact hx (pow_eq_zero_iff (by norm_num) |>.1 hy.symm)
    refine ⟨Units.mk0 (y / x) (div_ne_zero hy0 hx), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply Units.ext
      simp [div_pow, hy, pow_ne_zero 3 hx]
    · simp; field_simp
lemma card_cube_pairs (h3 : Fintype.card F % 3 = 1) :
    ∑ x : F, (#{y : F | y ^ 3 = x ^ 3} : ℤ) = 3 * Fintype.card F - 2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
  rw [Finset.sum_congr rfl (g := fun _ => (3 : ℤ))]
  · have h0 : #{y : F | y ^ 3 = (0 : F) ^ 3} = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨0, ?_⟩
      ext y; simp [pow_eq_zero_iff]
    rw [h0, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have := Fintype.card_pos (α := F)
    simp only [nsmul_eq_mul, Nat.cast_sub (R := ℤ) (by omega : 1 ≤ Fintype.card F)]
    push_cast; ring
  · intro x hx
    rw [card_cube_eq h3 (Finset.mem_erase.1 hx).1]; rfl
lemma sum_charSumB_sq (hF : ringChar F ≠ 2) (h3 : Fintype.card F % 3 = 1) :
    ∑ b : F, charSumB b ^ 2 = 2 * Fintype.card F * (Fintype.card F - 1) := by
  set q : ℤ := (Fintype.card F : ℤ) with hq
  have key : ∀ x y : F, ∑ b : F, quadraticChar F (x ^ 3 + b) * quadraticChar F (y ^ 3 + b) =
      q * (if y ^ 3 = x ^ 3 then 1 else 0) - 1 := by
    intro x y
    have : ∀ b : F, quadraticChar F (x ^ 3 + b) * quadraticChar F (y ^ 3 + b) =
        quadraticChar F ((b + x ^ 3) * ((b + x ^ 3) + (y ^ 3 - x ^ 3))) := by
      intro b
      rw [← map_mul]; congr 1; ring
    simp only [this]
    rw [sum_chi_shift hF]
    simp only [sub_eq_zero]
    split_ifs <;> simp [hq]
  have hsq : ∀ b : F, charSumB b ^ 2 = ∑ x : F, ∑ y : F,
      quadraticChar F (x ^ 3 + b) * quadraticChar F (y ^ 3 + b) := by
    intro b; rw [sq]; unfold charSumB; rw [Finset.sum_mul_sum]
  simp only [hsq]
  rw [Finset.sum_comm]
  have : ∀ x : F, ∑ b : F, ∑ y : F,
      quadraticChar F (x ^ 3 + b) * quadraticChar F (y ^ 3 + b) =
      ∑ y : F, (q * (if y ^ 3 = x ^ 3 then 1 else 0) - 1) := by
    intro x; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => key x y
  simp only [this]
  have e : ∀ x : F, ∑ y : F, (q * (if y ^ 3 = x ^ 3 then (1 : ℤ) else 0) - 1) =
      q * #{y : F | y ^ 3 = x ^ 3} - q := by
    intro x
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp [hq]
  simp only [e]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, card_cube_pairs h3]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hq]
  ring
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.SS.TwistAuxC
section
section
namespace RamanujanPetersson
open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
lemma sum_range_six_mul_periodic (h : ℕ → ℤ) (hp : ∀ k, h (k + 6) = h k) (n : ℕ) :
    ∑ k ∈ Finset.range (6 * n), h k = n * ∑ c ∈ Finset.range 6, h c := by
  have hj : ∀ j c : ℕ, h (6 * j + c) = h c := by
    intro j; induction j with
    | zero => intro c; simp
    | succ j ih => intro c; rw [show 6 * (j + 1) + c = (6 * j + c) + 6 by ring, hp, ih]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 6 * (n + 1) = 6 * n + 6 by ring, Finset.sum_range_add, ih]
    simp only [hj]
    push_cast; ring
lemma sum_erase_eq_sum_range {g : Fˣ} (hg : ∀ x, x ∈ Subgroup.zpowers g) (f : F → ℤ) :
    ∑ b ∈ Finset.univ.erase (0 : F), f b =
      ∑ k ∈ Finset.range (Fintype.card F - 1), f ((g ^ k : Fˣ) : F) := by
  have hord : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  have hpos : 0 < Fintype.card F - 1 := by
    have := Fintype.one_lt_card (α := F); omega
  symm
  refine Finset.sum_bij (fun k _ => ((g ^ k : Fˣ) : F)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k _
    simp
  · intro k1 h1 k2 h2 h
    have := Units.ext h
    have h1' := Finset.mem_range.1 h1
    have h2' := Finset.mem_range.1 h2
    exact pow_injOn_Iio_orderOf (by simpa [hord] using h1') (by simpa [hord] using h2') this
  · intro b hb
    have hb0 : b ≠ 0 := (Finset.mem_erase.1 hb).1
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hg (Units.mk0 b hb0))
    refine ⟨(n % (orderOf g : ℤ)).toNat, ?_, ?_⟩
    · rw [Finset.mem_range, ← hord]
      have h1 : 0 ≤ n % (orderOf g : ℤ) := Int.emod_nonneg _ (by exact_mod_cast (hord ▸ hpos).ne')
      have h2 : n % (orderOf g : ℤ) < orderOf g :=
        Int.emod_lt_of_pos _ (by exact_mod_cast (hord ▸ hpos))
      omega
    · have h1 : 0 ≤ n % (orderOf g : ℤ) := Int.emod_nonneg _ (by exact_mod_cast (hord ▸ hpos).ne')
      have : g ^ (n % (orderOf g : ℤ)).toNat = Units.mk0 b hb0 := by
        rw [← zpow_natCast, Int.toNat_of_nonneg h1, zpow_mod_orderOf, hn]
      simp [this]
theorem card_core (hF : ringChar F ≠ 2) (hF3 : ringChar F ≠ 3) (h3 : Fintype.card F % 3 = 1)
    (hS1 : charSumB (1 : F) ^ 2 = 4 * (Fintype.card F : ℤ))
    (t : ℤ) (ht : t ^ 2 = Fintype.card F) :
    ((Fintype.card F : ℚ) - 1) / 3 ≤ #{b : F | b ≠ 0 ∧ traceFrob (shortW 0 b) = t} := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  set q : ℤ := (Fintype.card F : ℤ) with hq
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  have hq1 := Fintype.one_lt_card (α := F)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Fintype.card F - 1 = 6 * n := ⟨(Fintype.card F - 1) / 6, by
    omega⟩
  have hnpos : 0 < n := by omega
  let Fk : ℕ → ℤ := fun k => charSumB ((g ^ k : Fˣ) : F)
  have hg0 : ((g : Fˣ) : F) ≠ 0 := g.ne_zero
  have hχg : quadraticChar F ((g : Fˣ) : F) = -1 := by
    obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hF
    have ha0 : a ≠ 0 := by rintro rfl; exact ha ⟨0, by simp⟩
    have hχa := quadraticChar_neg_one_iff_not_isSquare.2 ha
    obtain ⟨k, -, hk⟩ : ∃ k ∈ Finset.range (Fintype.card F - 1), ((g ^ k : Fˣ) : F) = a := by
      by_contra hcon
      push Not at hcon
      have := sum_erase_eq_sum_range hg (fun b => if b = a then (1 : ℤ) else 0)
      have h1 : ∑ b ∈ Finset.univ.erase (0 : F), (if b = a then (1 : ℤ) else 0) = 1 := by
        rw [Finset.sum_ite_eq']; simp [ha0]
      rw [h1] at this
      have h2 : ∑ k ∈ Finset.range (Fintype.card F - 1),
          (if ((g ^ k : Fˣ) : F) = a then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [ite_eq_right (hcon k hk)]
      omega
    rw [← hk, Units.val_pow_eq_pow_val, map_pow] at hχa
    rcases quadraticChar_dichotomy hg0 with h | h
    · rw [h] at hχa; simp at hχa
    · exact h
  have hχk : ∀ k : ℕ, quadraticChar F ((g ^ k : Fˣ) : F) = (-1) ^ k := by
    intro k; rw [Units.val_pow_eq_pow_val, map_pow, hχg]
  have hFk3 : ∀ k, Fk (k + 3) = - Fk k := by
    intro k
    change charSumB ((g ^ (k + 3) : Fˣ) : F) = - charSumB ((g ^ k : Fˣ) : F)
    have : ((g ^ (k + 3) : Fˣ) : F) = ((g : Fˣ) : F) ^ 3 * ((g ^ k : Fˣ) : F) := by
      rw [pow_add, Units.val_mul, mul_comm, Units.val_pow_eq_pow_val]
    rw [this, charSumB_cube_mul hg0, hχg]; ring
  have hFk6 : ∀ k, Fk (k + 6) = Fk k := by
    intro k; rw [show k + 6 = (k + 3) + 3 by ring, hFk3, hFk3, neg_neg]
  have hmom := sum_charSumB_sq hF h3 (F := F)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), charSumB_zero hF,
    sum_erase_eq_sum_range hg (fun b => charSumB b ^ 2), ← hq] at hmom
  have hmom' : ∑ k ∈ Finset.range (6 * n), Fk k ^ 2 = 2 * q * (q - 1) := by
    rw [← hn]; simpa [Fk] using hmom
  rw [sum_range_six_mul_periodic (fun k => Fk k ^ 2) (fun k => by simp only [hFk6])] at hmom'
  have hlin := sum_chi_mul_charSumB hF (F := F)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), quadraticChar_zero, zero_mul, zero_add,
    sum_erase_eq_sum_range hg (fun b => quadraticChar F b * charSumB b)] at hlin
  have hlin' : ∑ k ∈ Finset.range (6 * n), (-1 : ℤ) ^ k * Fk k = 0 := by
    rw [← hn]
    exact (Finset.sum_congr rfl fun k _ => (by rw [hχk] :
      (-1 : ℤ) ^ k * Fk k =
        quadraticChar F ((g ^ k : Fˣ) : F) * charSumB ((g ^ k : Fˣ) : F))).trans hlin
  rw [sum_range_six_mul_periodic (fun k => (-1 : ℤ) ^ k * Fk k) (fun k => by
    simp only [hFk6, pow_add]; ring)] at hlin'
  have v3 : Fk 3 = - Fk 0 := hFk3 0
  have v4 : Fk 4 = - Fk 1 := hFk3 1
  have v5 : Fk 5 = - Fk 2 := hFk3 2
  have hs : Fk 0 ^ 2 = 4 * q := by simpa [Fk] using hS1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, v3, v4, v5] at hmom' hlin'
  have hqn : q - 1 = 6 * n := by omega
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hnpos.ne'
  have hm2 : Fk 0 ^ 2 + Fk 1 ^ 2 + Fk 2 ^ 2 = 6 * q := by
    have : (n : ℤ) * (2 * (Fk 0 ^ 2 + Fk 1 ^ 2 + Fk 2 ^ 2 - 6 * q)) = 0 := by
      rw [hqn] at hmom'; linear_combination hmom'
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hn0
    · linarith
  have hl2 : Fk 0 - Fk 1 + Fk 2 = 0 := by
    have : (n : ℤ) * (2 * (Fk 0 - Fk 1 + Fk 2)) = 0 := by
      push_cast at hlin'; linear_combination hlin'
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hn0
    · linarith
  have hx : 2 * Fk 1 = Fk 0 := by
    have : (2 * Fk 1 - Fk 0) ^ 2 = 0 := by
      have hy : Fk 2 = Fk 1 - Fk 0 := by linarith
      rw [hy] at hm2
      nlinarith
    have := (pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)).1 this
    linarith
  have hF1 : Fk 1 = t ∨ Fk 1 = -t := by
    have h0 : (2 * Fk 1) ^ 2 = 4 * q := by rw [hx]; exact hs
    have h4 : 4 * ((Fk 1 - t) * (Fk 1 + t)) = 0 := by linear_combination h0 - 4 * ht
    have : (Fk 1 - t) * (Fk 1 + t) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  have hF2 : Fk 2 = - Fk 1 := by linarith
  have hset : (Finset.univ.filter fun b : F => b ≠ 0 ∧ traceFrob (shortW 0 b) = t) =
      (Finset.univ.erase (0 : F)).filter (fun b => charSumB b = -t) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    constructor
    · rintro ⟨hb, h⟩
      rw [traceFrob_shortW_zero_b_eq hF hF3 hb] at h
      exact ⟨hb, by linarith⟩
    · rintro ⟨hb, h⟩
      rw [traceFrob_shortW_zero_b_eq hF hF3 hb]
      exact ⟨hb, by linarith⟩
  set ind : ℕ → ℤ := fun k => if Fk k = -t then 1 else 0 with hind
  have hcount : (#{b : F | b ≠ 0 ∧ traceFrob (shortW 0 b) = t} : ℤ) =
      n * ∑ c ∈ Finset.range 6, ind c := by
    rw [hset, Finset.natCast_card_filter,
      sum_erase_eq_sum_range hg (fun b => if charSumB b = -t then (1 : ℤ) else 0),
      show Fintype.card F - 1 = 6 * n from hn]
    exact sum_range_six_mul_periodic ind (fun k => by simp only [hind, hFk6]) n
  have hnn : ∀ c, 0 ≤ ind c := fun c => by simp only [hind]; split_ifs <;> norm_num
  have hsum : 2 ≤ ∑ c ∈ Finset.range 6, ind c := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    have a0 := hnn 0; have a1 := hnn 1; have a2 := hnn 2; have a3 := hnn 3; have a4 := hnn 4
    have a5 := hnn 5
    rcases hF1 with h | h
    · have e2 : ind 2 = 1 := by simp only [hind]; rw [ite_eq_left (by rw [hF2, h])]
      have e4 : ind 4 = 1 := by simp only [hind]; rw [ite_eq_left (by rw [v4, h])]
      linarith
    · have e1 : ind 1 = 1 := by simp only [hind]; rw [ite_eq_left h]
      have e5 : ind 5 = 1 := by simp only [hind]; rw [ite_eq_left (by rw [v5, hF2, h]; ring)]
      linarith
  have key : (2 : ℤ) * n ≤ #{b : F | b ≠ 0 ∧ traceFrob (shortW 0 b) = t} := by
    rw [hcount]
    calc (2 : ℤ) * n = n * 2 := by ring
      _ ≤ n * ∑ c ∈ Finset.range 6, ind c :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
  have key' : (2 : ℚ) * n ≤ #{b : F | b ≠ 0 ∧ traceFrob (shortW 0 b) = t} := by exact_mod_cast key
  have hcardq : (Fintype.card F : ℚ) - 1 = 6 * n := by
    have : ((Fintype.card F - 1 : ℕ) : ℚ) = 6 * n := by exact_mod_cast hn
    rw [Nat.cast_sub (by omega)] at this; simpa using this
  linarith
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.SS.Twist
section
section
namespace RamanujanPetersson
open Finset
theorem card_traceFrob_shortW_a_zero_ge {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (h1 : IsSquare (-1 : F))
    (h4q : traceFrob (shortW (1 : F) 0) ^ 2 = 4 * (Fintype.card F : ℤ)) :
    ((Fintype.card F : ℚ) - 1) / 2 ≤ #{a : F | a ≠ 0 ∧ traceFrob (shortW a 0) = 0} := by
  set q : ℤ := (Fintype.card F : ℤ) with hq
  have hS1 : charSumA (1 : F) ^ 2 = 4 * q := by
    have := traceFrob_shortW_a_zero_eq hF (one_ne_zero : (1 : F) ≠ 0)
    rw [this] at h4q
    simpa [neg_sq] using h4q
  have hP : ∀ a : F, quadraticChar F a = 1 → charSumA a ^ 2 = 4 * q := by
    intro a ha
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    obtain ⟨u, hu⟩ := (quadraticChar_one_iff_isSquare ha0).1 ha
    have hu0 : u ≠ 0 := by rintro rfl; exact ha0 (by simpa using hu)
    have e : a = u ^ 2 * 1 := by rw [hu]; ring
    rw [e, charSumA_sq_mul hu0, mul_pow, sq, ← sq, quadraticChar_sq_one hu0, one_mul, hS1]
  have hmom := sum_charSumA_sq hF h1
  have hcard := card_chi_pos_eq_neg hF (F := F)
  have hcard' := card_chi_pos_add_neg (F := F)
  set T : F → ℤ := fun a => if quadraticChar F a = 1 then 0 else charSumA a ^ 2 with hT
  have hsplit : ∀ a : F, charSumA a ^ 2 = (if quadraticChar F a = 1 then 4 * q else 0) + T a := by
    intro a
    by_cases h : quadraticChar F a = 1
    · simp only [hT, ite_eq_left h, hP a h]; ring
    · simp only [hT, ite_eq_right h]; ring
  have hTsum : ∑ a : F, T a = 0 := by
    rw [Finset.sum_congr rfl (fun a _ => hsplit a), Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul] at hmom
    rw [← hq] at hmom hcard'
    linear_combination hmom - 2 * q * (hcard + hcard')
  have hT0 : ∀ a : F, T a = 0 := by
    have hnn : ∀ a ∈ (Finset.univ : Finset F), 0 ≤ T a := by
      intro a _
      simp only [hT]; split_ifs <;> positivity
    exact fun a => (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hTsum a (Finset.mem_univ a)
  have hN : ∀ a ∈ (Finset.univ.filter fun a : F => quadraticChar F a = -1),
      a ∈ (Finset.univ.filter fun a : F => a ≠ 0 ∧ traceFrob (shortW a 0) = 0) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    refine ⟨ha0, ?_⟩
    have := hT0 a
    simp only [hT] at this
    rw [ite_eq_right (by rw [ha]; decide)] at this
    rw [traceFrob_shortW_a_zero_eq hF ha0, pow_eq_zero_iff (two_ne_zero)  |>.1 this]
    simp
  have hle := Finset.card_le_card hN
  have h2 : (2 : ℚ) * #{a : F | quadraticChar F a = -1} = (Fintype.card F : ℚ) - 1 := by
    have : (2 : ℤ) * #{a : F | quadraticChar F a = -1} = (Fintype.card F : ℤ) - 1 := by
      rw [← hq]; linarith
    exact_mod_cast this
  have : ((Fintype.card F : ℚ) - 1) / 2 ≤ #{a : F | quadraticChar F a = -1} := by linarith
  exact this.trans (by exact_mod_cast hle)
theorem card_traceFrob_shortW_zero_b_ge {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (hF3 : ringChar F ≠ 3) (h3 : Fintype.card F % 3 = 1)
    (h4q : traceFrob (shortW 0 (1 : F)) ^ 2 = 4 * (Fintype.card F : ℤ))
    (t : ℤ) (ht : t ^ 2 = Fintype.card F) :
    ((Fintype.card F : ℚ) - 1) / 3 ≤ #{b : F | b ≠ 0 ∧ traceFrob (shortW 0 b) = t} := by
  refine card_core hF hF3 h3 ?_ t ht
  have := traceFrob_shortW_zero_b_eq hF hF3 (one_ne_zero : (1 : F) ≠ 0)
  rw [this] at h4q
  simpa [neg_sq] using h4q
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Hurwitz.Cosets
section
section
namespace RamanujanPetersson
def cosetRep (p : ℕ) (j : Fin (p + 1)) : M2 :=
  if (j : ℕ) < p then !![(p : ℤ), (j : ℕ); 0, 1] else !![1, 0; 0, (p : ℤ)]
theorem det_cosetRep (p : ℕ) (j : Fin (p + 1)) : (cosetRep p j).det = p := by
  unfold cosetRep
  split_ifs <;> simp [Matrix.det_fin_two]
theorem cosetRep_of_lt {p : ℕ} {j : Fin (p + 1)} (h : (j : ℕ) < p) :
    cosetRep p j = !![(p : ℤ), (j : ℕ); 0, 1] := ite_eq_left h
theorem cosetRep_last (p : ℕ) : cosetRep p (Fin.last p) = !![1, 0; 0, (p : ℤ)] :=
  ite_eq_right (by simp)
theorem fin_lt_or_last {p : ℕ} (j : Fin (p + 1)) : (j : ℕ) < p ∨ j = Fin.last p := by
  rcases Nat.lt_or_ge (j : ℕ) p with h | h
  · exact Or.inl h
  · right; ext; simp; omega
theorem not_dvd_bottom_row {p : ℕ} (hp : p.Prime) (g : Gam) :
    ¬ ((p : ℤ) ∣ (g : M2) 1 0 ∧ (p : ℤ) ∣ (g : M2) 1 1) := by
  rintro ⟨h0, h1⟩
  have hd := g.2
  rw [Matrix.det_fin_two] at hd
  have : (p : ℤ) ∣ 1 := by
    rw [← hd]; exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h0 _)
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using this))
theorem cosetRep_mul_inj {p : ℕ} (hp : p.Prime) {j k : Fin (p + 1)} {g g' : Gam}
    (h : cosetRep p j * (g : M2) = cosetRep p k * (g' : M2)) : j = k ∧ g = g' := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have e := fun i l => congrFun (congrFun h i) l
  have key : j = k := by
    rcases fin_lt_or_last j with hj | hj <;> rcases fin_lt_or_last k with hk | hk
    · rw [cosetRep_of_lt hj, cosetRep_of_lt hk] at e
      have e00 := e 0 0; have e01 := e 0 1; have e10 := e 1 0; have e11 := e 1 1
      simp only [Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.sum_univ_two, Matrix.cons_val_one,
        zero_mul, one_mul, zero_add] at e00 e01 e10 e11
      by_contra hne
      have hjk : ¬ (p : ℤ) ∣ ((j : ℕ) : ℤ) - ((k : ℕ) : ℤ) := by
        intro hd
        have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
        exact hne (Fin.ext (by omega))
      have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      apply not_dvd_bottom_row hp g
      constructor
      · refine (hpr.dvd_or_dvd ⟨(g' : M2) 0 0 - (g : M2) 0 0, ?_⟩).resolve_left hjk
        rw [e10] at e00 ⊢; linear_combination e00
      · refine (hpr.dvd_or_dvd ⟨(g' : M2) 0 1 - (g : M2) 0 1, ?_⟩).resolve_left hjk
        rw [e11] at e01 ⊢; linear_combination e01
    · subst hk
      rw [cosetRep_of_lt hj, cosetRep_last] at e
      have e10 := e 1 0; have e11 := e 1 1
      simp only [Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one, Matrix.cons_val_one, Fin.sum_univ_two, Matrix.cons_val_zero,
        zero_mul, one_mul, zero_add] at e10 e11
      exact absurd ⟨⟨_, e10⟩, ⟨_, e11⟩⟩ (not_dvd_bottom_row hp g)
    · subst hj
      rw [cosetRep_of_lt hk, cosetRep_last] at e
      have e10 := e 1 0; have e11 := e 1 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at e10 e11
      exact absurd ⟨⟨_, e10.symm⟩, ⟨_, e11.symm⟩⟩ (not_dvd_bottom_row hp g')
    · rw [hj, hk]
  subst key
  refine ⟨rfl, ?_⟩
  have hdet : (cosetRep p j).det ≠ 0 := by rw [det_cosetRep]; exact hp0
  have := congrArg (fun M => (cosetRep p j).adjugate * M) h
  simp only [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at this
  exact Subtype.ext (smul_right_injective _ hdet this)
theorem coset_decomp (p : ℕ) (hp : p.Prime) (X : M2) (hX : X.det = p) :
    ∃! x : Fin (p + 1) × Gam, X = cosetRep p x.1 * (x.2 : M2) := by
  have := Fact.mk hp
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [Matrix.det_fin_two] at hX
  refine existsUnique_of_exists_of_unique ?_ ?_
  swap
  · rintro ⟨j, g⟩ ⟨k, g'⟩ h1 h2
    obtain ⟨rfl, rfl⟩ := cosetRep_mul_inj hp (h1.symm.trans h2)
    rfl
  have hdet0 : ((X 0 0 : ℤ) : ZMod p) * (X 1 1 : ℤ) - (X 0 1 : ℤ) * (X 1 0 : ℤ) = 0 := by
    have := congrArg (fun z : ℤ => (z : ZMod p)) hX
    simpa using this
  by_cases hb : (p : ℤ) ∣ X 1 0 ∧ (p : ℤ) ∣ X 1 1
  · obtain ⟨⟨r0, hr0⟩, ⟨r1, hr1⟩⟩ := hb
    have hd : X 0 0 * r1 - X 0 1 * r0 = 1 := by
      apply mul_left_cancel₀ hp0; rw [hr0, hr1] at hX; linear_combination hX
    refine ⟨(Fin.last p, ⟨!![X 0 0, X 0 1; r0, r1], by simp [Matrix.det_fin_two, hd]⟩), ?_⟩
    rw [cosetRep_last]
    ext i l; fin_cases i <;> fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hr0, hr1]
  · have hex : ∃ t : ZMod p, ((X 0 0 : ℤ) : ZMod p) = t * (X 1 0 : ℤ) ∧
        ((X 0 1 : ℤ) : ZMod p) = t * (X 1 1 : ℤ) := by
      simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, not_and_or] at hb
      rcases hb with h | h
      · refine ⟨(X 0 0 : ZMod p) / (X 1 0 : ZMod p), by field_simp, ?_⟩
        field_simp; linear_combination -hdet0
      · refine ⟨(X 0 1 : ZMod p) / (X 1 1 : ZMod p), ?_, by field_simp⟩
        field_simp; linear_combination hdet0
    obtain ⟨t, ht0, ht1⟩ := hex
    have hlt : t.val < p := ZMod.val_lt t
    set j : Fin (p + 1) := ⟨t.val, by omega⟩ with hj
    have hjt : (((j : ℕ) : ℤ) : ZMod p) = t := by simp [hj]
    have d0 : (p : ℤ) ∣ X 0 0 - (j : ℕ) * X 1 0 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast at hjt ⊢; rw [hjt, ht0]; ring
    have d1 : (p : ℤ) ∣ X 0 1 - (j : ℕ) * X 1 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast at hjt ⊢; rw [hjt, ht1]; ring
    obtain ⟨q0, hq0⟩ := d0
    obtain ⟨q1, hq1⟩ := d1
    have hd : q0 * X 1 1 - q1 * X 1 0 = 1 := by
      apply mul_left_cancel₀ hp0; linear_combination hX - X 1 1 * hq0 + X 1 0 * hq1
    refine ⟨(j, ⟨!![q0, q1; X 1 0, X 1 1], by simp [Matrix.det_fin_two, hd]⟩), ?_⟩
    rw [cosetRep_of_lt (show (j : ℕ) < p from hlt)]
    ext i l; fin_cases i <;> fin_cases l <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_mul, Nat.succ_eq_add_one,
        Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons, Matrix.smul_cons, Int.zsmul_eq_mul,
        Matrix.smul_empty, Matrix.tail_cons, Matrix.empty_vecMul, add_zero, Matrix.add_cons,
        Matrix.empty_add_empty, zero_smul, one_smul, zero_add, Matrix.empty_mul,
        Equiv.symm_apply_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.cons_val_zero] <;>
      first
        | linear_combination hq0 | linear_combination -hq0
        | linear_combination hq1
end RamanujanPetersson
end
end
