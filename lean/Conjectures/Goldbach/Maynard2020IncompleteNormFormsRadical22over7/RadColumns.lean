import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.TruncatedSupport

/-!
Products of primes with a distinguished first factor. The remaining set can
be constrained arbitrarily. Only the prime varying on a fibre is required
to range through an interval, with boundary ties resolved by a rank.
-/

namespace MaynardBilinear
open NumberField Finset Filter CMGold MaynardTruncated
open scoped Classical Topology
noncomputable section
variable {K : Type} [Field K] [NumberField K]
variable {H : ℕ} {τ v : ℝ}

structure PrimeSlices (K : Type) [Field K] [NumberField K] (H : ℕ) (τ v : ℝ) where
  support : Finset (Finset (Ideal (𝓞 K)))
  primes : Finset (Ideal (𝓞 K)) → Finset (Ideal (𝓞 K))
  lo : Finset (Ideal (𝓞 K)) → ℝ
  hi : Finset (Ideal (𝓞 K)) → ℝ
  rank : Ideal (𝓞 K) → ℕ
  supp : support ⊆ smallSets K H ⌊(H:ℝ)^τ⌋₊ v ((H:ℝ)^v)
  lower : ∀ V ∈ support, (H:ℝ)^τ ≤ lo V
  upper : ∀ V ∈ support, 0 < hi V
  bounds : ∀ V ∈ support, ∀ P ∈ primes V, P ∈ pool K H ⌊(H:ℝ)^τ⌋₊ v ∧
    lo V < P.absNorm ∧ (P.absNorm:ℝ) ≤ hi V ∧ ∀ Q ∈ V, rank P < rank Q
  covers : ∀ V ∈ support, ∀ P : Ideal (𝓞 K), Prime P → P.absNorm.Prime →
    lo V < P.absNorm → (P.absNorm:ℝ) < hi V → P ∈ primes V

namespace PrimeSlices
variable (B : PrimeSlices K H τ v)

def columns : Finset (Ideal (𝓞 K)) :=
  (B.support.sigma B.primes).image (fun e => e.2 * modulus e.1)

theorem sub_pool {V} (hV : V ∈ B.support) : V ⊆ pool K H ⌊(H:ℝ)^τ⌋₊ v :=
  mem_powerset.mp (mem_filter.mp (B.supp hV)).1

theorem mem_columns {D : Ideal (𝓞 K)} :
    D ∈ B.columns ↔ ∃ V ∈ B.support, ∃ P ∈ B.primes V, P * modulus V = D := by
  constructor
  · intro h
    obtain ⟨⟨V,P⟩,he,rfl⟩ := mem_image.mp h
    exact ⟨V,(mem_sigma.mp he).1,P,(mem_sigma.mp he).2,rfl⟩
  · rintro ⟨V,hV,P,hP,rfl⟩
    exact mem_image.mpr ⟨⟨V,P⟩,mem_sigma.mpr ⟨hV,hP⟩,rfl⟩

theorem valid {V P} (hV : V ∈ B.support) (hP : P ∈ B.primes V) :
    Prime P ∧ P ∉ V ∧ insert P V ⊆ pool K H ⌊(H:ℝ)^τ⌋₊ v ∧
    modulus (insert P V) = P * modulus V := by
  have h := B.bounds V hV P hP
  have hn : P ∉ V := fun hp => (h.2.2.2 P hp).false
  exact ⟨prime_of_pool h.1,hn,insert_subset h.1 (B.sub_pool hV), prod_insert hn⟩

theorem coprime {D} (hD : D ∈ B.columns) :
    (primorial ⌊(H:ℝ)^τ⌋₊).Coprime D.absNorm := by
  obtain ⟨V,hV,P,hP,rfl⟩ := B.mem_columns.mp hD
  obtain ⟨_,_,hs,he⟩ := B.valid hV hP
  rw [← he]
  exact modulus_coprime hs

theorem ne_zero {D} (hD : D ∈ B.columns) : D ≠ 0 := by
  obtain ⟨V,hV,P,hP,rfl⟩ := B.mem_columns.mp hD
  obtain ⟨_,_,hs,he⟩ := B.valid hV hP
  rw [← he]
  exact modulus_ne_zero hs

theorem column_sum {E : Type*} [AddCommMonoid E] (f : Ideal (𝓞 K) → E) :
    ∑ D ∈ B.columns, f D = ∑ V ∈ B.support, ∑ P ∈ B.primes V, f (P * modulus V) := by
  rw [columns, sum_image, Finset.sum_sigma']
  rintro ⟨V,P⟩ he ⟨W,Q⟩ he' heq
  obtain ⟨hv,hp⟩ := mem_sigma.mp he
  obtain ⟨hw,hq⟩ := mem_sigma.mp he'
  obtain ⟨_,hn,hs,hp'⟩ := B.valid hv hp
  obtain ⟨_,hn',hs',hq'⟩ := B.valid hw hq
  have eq : insert P V = insert Q W :=
    modulus_injective K H ⌊(H:ℝ)^τ⌋₊ v (mem_powerset.mpr hs)
      (mem_powerset.mpr hs') (hp'.trans (heq.trans hq'.symm))
  have hh : P = Q := by
    by_contra h
    have h₁ : P ∈ W := (mem_insert.mp (eq ▸ mem_insert_self P V : P ∈ insert Q W)).resolve_left h
    have h₂ : Q ∈ V := (mem_insert.mp (eq.symm ▸ mem_insert_self Q W : Q ∈ insert P V)).resolve_left (Ne.symm h)
    exact ((B.bounds V hv P hp).2.2.2 Q h₂).not_ge ((B.bounds W hw Q hq).2.2.2 P h₁).le
  subst Q
  have he := congrArg (fun S : Finset (Ideal (𝓞 K)) => S.erase P) eq
  simp only [erase_insert hn,erase_insert hn'] at he
  rw [he]

end PrimeSlices

end
end MaynardBilinear
