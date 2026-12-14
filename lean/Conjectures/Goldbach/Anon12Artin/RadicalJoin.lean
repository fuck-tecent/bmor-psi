import Conjectures.Goldbach.Anon12Artin.Bridge

namespace Conjectures.Goldbach.Anon12Artin_aux

open Module Polynomial OAI.NumberTheory.Transcendence

def quadraticAbelian (A : IntermediateField ℚ ℂ) : Prop :=
  ∃ H : Subgroup GQ, H.index = 2 ∧ ∀ σ ∈ H, ∀ τ ∈ H,
    ∀ x : qbar, (x : ℂ) ∈ A → σ (τ x) = τ (σ x)

lemma stabilizer_simple (z : qbar) (σ : GQ) :
    σ ∈ (IntermediateField.adjoin ℚ {z}).fixingSubgroup ↔ σ z = z := by
  let field := IntermediateField.adjoin ℚ {z}
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h => h _ (IntermediateField.subset_adjoin _ _ (Set.mem_singleton z)),fun hz => ?_⟩
  have he : σ.toAlgHom.comp field.val = field.val := by
    apply IntermediateField.adjoin_algHom_ext
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst y
    exact hz
  exact fun y hy => DFunLike.congr_fun he (⟨y,hy⟩ : field)

lemma index_simple (z : qbar) :
    (IntermediateField.adjoin ℚ {z}).fixingSubgroup.index = (minpoly ℚ z).natDegree := by
  rw [← IntermediateField.finrank_eq_fixingSubgroup_index qbar,
    IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral z)]

lemma index_root {q : ℕ} (hq : q.Prime) {z : qbar} (hz : IsPrimitiveRoot z q) :
    (IntermediateField.adjoin ℚ {z}).fixingSubgroup.index = q-1 := by
  have : NeZero (q : ℚ) := ⟨by exact_mod_cast hq.ne_zero⟩
  rw [index_simple, ← Nat.totient_prime hq, ← natDegree_cyclotomic _ ℚ,
    hz.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hq.pos)]

lemma index_radical {n q : ℕ} (hn : 1 < n) (hq : q.Prime) (hlarge : n < q)
    {x : qbar} (hx : x^q = (n : qbar)) :
    (IntermediateField.adjoin ℚ {x}).fixingSubgroup.index = q := by
  rw [index_simple, ← minpoly.eq_of_irreducible_of_monic (radical_irred hn hq hlarge)
    (by simp [hx] : aeval x ((X : ℚ[X]) ^ q - C (n : ℚ)) = 0)
    (monic_X_pow_sub_C _ hq.ne_zero), natDegree_X_pow_sub_C]

lemma noncommuting {q n : ℕ} (hq : q.Prime) (hn : 1 < n) {x z : qbar}
    (hx : x^q = (n : qbar)) (hz : IsPrimitiveRoot z q) (σ τ : GQ) (hs : σ z = z)
    (hx' : σ x ≠ x) (hz' : τ z ≠ z) : σ (τ x) ≠ τ (σ x) := by
  classical
  have : NeZero q := ⟨hq.ne_zero⟩
  have hx0 : x ≠ 0 := by
    intro he
    rw [he,zero_pow hq.ne_zero,eq_comm,Nat.cast_eq_zero] at hx
    omega
  have hratio (g : GQ) : (g x / x)^q = 1 := by
    rw [div_pow, ← map_pow, hx, map_natCast, div_self (by exact_mod_cast (show n ≠ 0 by omega))]
  have hfix : σ (τ x / x) = τ x / x := by
    obtain ⟨i,_,he⟩ := hz.eq_pow_of_pow_eq_one (hratio τ)
    rw [← he,map_pow,hs]
  have hw : IsPrimitiveRoot (σ x / x) q := isPrimitiveRoot_of_mem_nthRootsFinset hq
    ((mem_nthRootsFinset hq.pos _).mpr (hratio σ)) (mt (div_eq_one_iff_eq hx0).mp hx')
  intro hcomm
  have hfix' : τ (σ x / x) = σ x / x := by
    rw [map_div₀, ← hcomm, div_eq_div_iff (by simpa using hx0 : τ x ≠ 0) hx0]
    rw [map_div₀, div_eq_div_iff (by simpa using hx0 : σ x ≠ 0) hx0] at hfix
    exact hfix.trans (mul_comm _ _)
  obtain ⟨i,_,hi⟩ := hw.eq_pow_of_pow_eq_one hz.pow_eq_one
  exact hz' (by rw [← hi,map_pow,hfix'])

lemma radical_outside {A : IntermediateField ℚ ℂ} (ha : quadraticAbelian A)
    {n q : ℕ} (hn : 1 < n) (hq : q.Prime) (hq5 : 5 ≤ q) (hlarge : n < q)
    {x z : qbar} (hx : x^q = (n : qbar)) (hz : IsPrimitiveRoot z q) : (x : ℂ) ∉ A := by
  obtain ⟨H,hH,hab⟩ := ha
  let R := (IntermediateField.adjoin ℚ {x}).fixingSubgroup
  let S := (IntermediateField.adjoin ℚ {z}).fixingSubgroup
  have hr : R.index = q := index_radical hn hq hlarge hx
  have hs : S.index = q-1 := index_root hq hz
  have ht : ¬ H ≤ S := by
    intro h
    have hd := Subgroup.index_dvd_of_le h
    rw [hs,hH] at hd
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) hd
  have hσ : ¬ H ⊓ S ≤ R := by
    intro h
    have hd := Subgroup.index_dvd_of_le h
    rw [hr, ← Subgroup.relIndex_mul_index (inf_le_right : H ⊓ S ≤ S),
      Subgroup.inf_relIndex_right, hs] at hd
    have hd' := (hq.dvd_mul.mp hd).resolve_right (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have hi : (H ⊓ S).index ≠ 0 := Subgroup.index_inf_ne_zero (by omega) (by omega)
    have hcomp : (H ⊓ S).index ≤ H.index * S.index := Subgroup.index_inf_le
    rw [← Subgroup.relIndex_mul_index (inf_le_right : H ⊓ S ≤ S), Subgroup.inf_relIndex_right,
      hs] at hi hcomp
    rw [hH] at hcomp
    have hle := Nat.le_of_mul_le_mul_right hcomp (by omega : 0 < q-1)
    have hpos := Nat.pos_of_ne_zero (left_ne_zero_of_mul hi)
    exact Nat.not_dvd_of_pos_of_lt hpos (by omega) hd'
  obtain ⟨σ,hσ,hσ'⟩ := Set.not_subset.mp hσ
  obtain ⟨τ,hτ,hτ'⟩ := Set.not_subset.mp ht
  exact fun h => noncommuting hq hn hx hz σ τ ((stabilizer_simple z _).mp hσ.2)
    (mt (stabilizer_simple x _).mpr hσ') (mt (stabilizer_simple z _).mpr hτ') (hab σ hσ.1 τ hτ x h)

lemma index_joint {G : Type*} [Group G] {U V S : Subgroup G} [V.Normal]
    {q : ℕ} (hq : q.Prime) (hu : U ≤ S) (hv : V ≤ S) (hne : ¬ U ≤ V)
    (hs : S.index = q-1) (hsize : V.index = q*(q-1)) :
    (U ⊓ V).index = q * U.index := by
  have hle : U ⊔ V ≤ S := sup_le hu hv
  have h₁ := Subgroup.relIndex_mul_relIndex V (U ⊔ V) S (le_sup_right : V ≤ U ⊔ V) hle
  rw [Subgroup.relIndex_sup_right] at h₁
  have h₂ := Subgroup.relIndex_mul_index hv
  rw [hs,hsize] at h₂
  have he := Nat.eq_of_mul_eq_mul_right (by have := hq.one_lt; omega : 0 < q-1) h₂
  rw [← Subgroup.relIndex_mul_index (inf_le_left : U ⊓ V ≤ U), Subgroup.inf_relIndex_left]
  have hd : V.relIndex U ∣ q := dvd_of_mul_right_eq _ (h₁.trans he)
  rw [(Nat.dvd_prime hq).mp hd |>.resolve_left (mt Subgroup.relIndex_eq_one.mp hne)]

lemma radical_join_degree {A K : IntermediateField ℚ ℂ} [NumberField A] [NumberField K]
    [IsGalois ℚ K] {n q : ℕ} (hn : 1 < n) (hq : q.Prime) (hq5 : 5 ≤ q) (hlarge : n < q)
    {z x : K} (hz : IsPrimitiveRoot z q) (hx : x^q = (n : K)) (hd : finrank ℚ K = q*(q-1))
    (ha : quadraticAbelian A) (hroot : ∀ w : ℂ, IsPrimitiveRoot w q → w ∈ A) :
    finrank ℚ ↥(A ⊔ K) = q * finrank ℚ A := by
  let root := inclQbar K z
  have hprim : IsPrimitiveRoot root q := hz.map_of_injective (inclQbar_injective K)
  have hrad : (inclQbar K x)^q = (n : qbar) := by rw [← map_pow,hx,map_natCast]
  have hout := radical_outside ha hn hq hq5 hlarge hrad hprim
  rw [← index_GK, GK_sup, ← index_GK]
  refine index_joint hq (S := (IntermediateField.adjoin ℚ {root}).fixingSubgroup) ?_ ?_ ?_
    (index_root hq hprim) ((index_GK K).trans hd)
  · intro σ hσ
    exact (stabilizer_simple _ _).mpr ((mem_GK A).mp hσ _ (hroot _ (hz.map_of_injective K.val.injective)))
  · intro σ hσ
    exact (stabilizer_simple _ _).mpr ((mem_GK_iff_incl K).mp hσ z)
  · intro h
    exact hout ((GK_le_iff A K).mp h x.prop)

end Conjectures.Goldbach.Anon12Artin_aux
