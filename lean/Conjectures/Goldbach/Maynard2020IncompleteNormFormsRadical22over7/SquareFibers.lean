import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.OpenTransfer

/-! Removing repeated rational prime factors after the initial sieve.
The construction of a primary divisor uses the argument of QuantitativeEuler
in Maynard2020IncompleteNormFormsAsymptotic4k (commit 2089407, Apache-2.0).
We also track divisibility by the square of a scalar ideal. -/

namespace RadicalSieve
open Finset NumberField Filter MaynardIdealDivisors
open scoped Classical Topology
noncomputable section
variable {K : Type} [Field K] [NumberField K] {H z p : ℕ}
variable {I D : Ideal (𝓞 K)}

def flagged (z : ℕ) (D : Ideal (𝓞 K)) :=
  D ≠ ⊥ ∧ ∃ p : ℕ, p.Prime ∧ z < p ∧ p^2 ∣ D.absNorm ∧
    D ∣ (Ideal.span {(p:𝓞 K)})^2

private theorem over_dvd (P : Ideal (𝓞 K)) [P.LiesOver (Ideal.span {(p:ℤ)})] :
    P ∣ Ideal.span {(p:𝓞 K)} := by
  rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
  have h := Ideal.mem_of_liesOver P (Ideal.span {(p:ℤ)}) (p:ℤ)
  simpa only [map_natCast] using h.mp (Ideal.subset_span (Set.mem_singleton _))

theorem square_witness (hI : I ≠ ⊥) (hi : bad z I) :
    ∃ D : Ideal (𝓞 K), D ∣ I ∧ flagged z D := by
  have hh := hi.2
  rw [Nat.squarefree_iff_prime_squarefree] at hh
  push Not at hh
  obtain ⟨p,hp,hp'⟩ := hh
  have hsq : p^2 ∣ I.absNorm := by simpa only [sq] using hp'
  have hpi := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq
  have hz : z < p := lt_of_not_ge fun h => (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨p,hp,hp.dvd_primorial_iff.mpr h,hpi⟩) hi.1
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨P,hP,ho,A,rfl⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp I hpi
  let _ : P.LiesOver (Ideal.span {(p:ℤ)}) := ⟨ho.symm⟩
  have he := (Ideal.pow_inertiaDeg p P).symm
  by_cases h2 : 2 ≤ P.inertiaDeg ℤ
  · refine ⟨P,dvd_mul_right ..,ne_zero_of_dvd_ne_zero hI (dvd_mul_right ..),
      p,hp,hz,?_,(over_dvd (p:=p) P).trans (dvd_pow_self _ (by decide : 2 ≠ 0))⟩
    rw [he]
    exact pow_dvd_pow _ h2
  have hf : P.inertiaDeg ℤ = 1 := by have := P.inertiaDeg_pos ℤ; omega
  rw [hf,pow_one] at he
  rw [map_mul,he,sq] at hsq
  obtain ⟨Q,hQ,hoQ,hdiv⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp A
    (Nat.dvd_of_mul_dvd_mul_left hp.pos hsq)
  let _ : Q.LiesOver (Ideal.span {(p:ℤ)}) := ⟨hoQ.symm⟩
  have hd := mul_dvd_mul_left P hdiv
  refine ⟨P*Q,hd,ne_zero_of_dvd_ne_zero hI hd,p,hp,hz,?_,?_⟩
  · rw [map_mul,he,←Ideal.pow_inertiaDeg p Q,sq]
    exact mul_dvd_mul_left p (dvd_pow_self p (Q.inertiaDeg_pos ℤ).ne')
  rw [sq]
  exact mul_dvd_mul (over_dvd (p:=p) P) (over_dvd (p:=p) Q)

def fiberSize (K : Type) [Field K] [NumberField K] :=
  (Module.finrank ℚ K * 2 + 1) ^ Module.finrank ℚ K

theorem fiberSize_pos (K : Type) [Field K] [NumberField K] : 0 < fiberSize K := by
  unfold fiberSize
  positivity

theorem square_card (S : Finset (Ideal (𝓞 K))) (hp : p.Prime)
    (hs : ∀ J ∈ S, J ∣ (Ideal.span {(p:𝓞 K)})^2) : S.card ≤ fiberSize K := by
  let L := (Ideal.span {(p:𝓞 K)})^2
  have hL : L ≠ ⊥ := pow_ne_zero _ (Ideal.span_singleton_eq_bot.not.mpr
    (Nat.cast_ne_zero.mpr hp.ne_zero))
  let _ : Finite {J : Ideal (𝓞 K) // J ∣ L} := ideal_divisors_finite K L hL
  let g : ↥S → {J : Ideal (𝓞 K) // J ∣ L} := fun J => ⟨J.val,hs _ J.property⟩
  have hi : Function.Injective g := fun _ _ he =>
    Subtype.ext (congrArg (fun J : {J : Ideal (𝓞 K) // J ∣ L} => J.val) he)
  rw [← Nat.card_eq_finsetCard]
  apply (Nat.card_le_card_of_injective g hi).trans
  apply (ideal_divisors_bound K L hL).trans
  unfold L fiberSize
  rw [map_pow,Ideal.absNorm_span_natCast,NumberField.RingOfIntegers.rank,← pow_mul,
    Nat.divisors_prime_pow hp]
  apply Nat.pow_le_pow_left
  rw [card_map,card_range]

private theorem reciprocal_step {Y p w : ℝ} (hy : 1 ≤ Y) (hp : 0 < p)
    (h₁ : w ≤ 1/Y^2) (h₂ : w ≤ 1/p^2) :
    w ≤ 8 * (1/(Y+p) - 1/(Y+p+1)) := by
  have hy₀ := zero_lt_one.trans_le hy
  have hq : w ≤ 4/(Y+p)^2 := by
    rcases le_total p Y with h|h
    · refine h₁.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
      nlinarith
    refine h₂.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
    nlinarith
  apply hq.trans
  field_simp
  linarith

private theorem telescope {Y : ℝ} (hy : 1 ≤ Y) (S : Finset ℕ) :
    (∑ p ∈ S, (1/(Y+p) - 1/(Y+p+1))) ≤ 1/Y := by
  have hy₀ := zero_lt_one.trans_le hy
  have hs : S ⊆ range (S.sup id + 1) := fun p hp =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hp))
  let f := fun p : ℕ => 1/(Y+p)
  refine (sum_le_sum_of_subset_of_nonneg hs ?_).trans ?_
  · exact fun p _ _ => sub_nonneg.mpr (one_div_le_one_div_of_le
      (by positivity) (by linarith))
  have he : ∀ p : ℕ, 1/(Y+p) - 1/(Y+p+1) = f p - f (p+1) := by
    intro p
    simp [f,add_assoc]
  simp_rw [he]
  rw [sum_range_sub']
  have h₀ : f 0 = 1/Y := by simp [f]
  rw [h₀]
  exact sub_le_self _ (by unfold f;positivity)

theorem square_mass (S : Finset (Ideal (𝓞 K))) {Y : ℝ} (hy : 1 ≤ Y)
    (w : Ideal (𝓞 K) → ℝ) (hS : ∀ D ∈ S, flagged z D)
    (hw : ∀ D ∈ S, ∀ p : ℕ, p.Prime → z < p → p^2 ∣ D.absNorm →
      w D ≤ 1/Y^2 ∧ w D ≤ 1/(p:ℝ)^2) :
    (∑ D ∈ S, w D) ≤ (fiberSize K:ℝ) * 8 / Y := by
  choose! g hg using (show ∀ D ∈ S, ∃ p : ℕ, p.Prime ∧ z < p ∧ p^2 ∣ D.absNorm ∧
    D ∣ (Ideal.span {(p:𝓞 K)})^2 from fun D h => (hS D h).2)
  have hmap : ∀ D ∈ S, g D ∈ S.image g := fun _ h => mem_image_of_mem _ h
  rw [←sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ p ∈ S.image g, ((fiberSize K:ℝ) * 8) * (1/(Y+p) - 1/(Y+p+1)) := by
      apply sum_le_sum
      intro p hp
      have hpr : p.Prime := by
        obtain ⟨D,hD,rfl⟩ := mem_image.mp hp
        exact (hg _ hD).1
      have hc : (S.filter fun D => g D = p).card ≤ fiberSize K := by
        apply square_card _ hpr
        intro D hd
        obtain ⟨h,he⟩ := mem_filter.mp hd
        rw [←he]
        exact (hg _ h).2.2.2
      let r := 1/(Y+p) - 1/(Y+p+1)
      have hr : 0 ≤ r := sub_nonneg.mpr
        (one_div_le_one_div_of_le (by have := zero_lt_one.trans_le hy; positivity) (by linarith))
      apply le_trans (b:=∑ _D ∈ S with g _D = p, (8:ℝ)*r)
      · apply sum_le_sum
        intro D hd
        obtain ⟨h,he⟩ := mem_filter.mp hd
        have e := hg _ h
        rw [he] at e
        have h' := hw D h p e.1 e.2.1 e.2.2.1
        exact reciprocal_step hy (Nat.cast_pos.mpr hpr.pos) h'.1 h'.2
      rw [sum_const,nsmul_eq_mul, mul_assoc (fiberSize K:ℝ)]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)
    _ ≤ _ := by
      rw [←mul_sum,div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (telescope hy _) (by positivity)


end
end RadicalSieve
