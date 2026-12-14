import Mathlib.RingTheory.ClassGroup.Basic
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.D07

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- RamanujanPetersson.Modular.Deuring.Lower.FreeActionSS.EndEmb
section
noncomputable section
namespace RamanujanPetersson
namespace FSS
open TauCeti
open TauCeti.Isogeny (Hom)
variable {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [ExpChar F p]
section Aux
variable {W W' : WeierstrassCurve.Affine F} [W.IsElliptic] [W'.IsElliptic]
  (φ : Isogeny W W')
def sandwich (β : Hom W' W') : Hom W W :=
  (Hom.ofIsogeny φ).dual.comp (β.comp (Hom.ofIsogeny φ))
theorem sandwich_add (β β' : Hom W' W') : sandwich φ (β + β') = sandwich φ β + sandwich φ β' := by
  unfold sandwich
  rw [Hom.add_comp, Hom.comp_add]
theorem sandwich_one : sandwich φ 1 = (φ.degree : ℤ) • (1 : Hom W W) := by
  unfold sandwich
  rw [Hom.one_def, Hom.id_comp, Hom.dual_comp_self, Hom.degree_ofIsogeny, Hom.one_def,
    natCast_zsmul]
theorem sandwich_mul (β β' : Hom W' W') :
    sandwich φ β * sandwich φ β' = (φ.degree : ℤ) • sandwich φ (β * β') := by
  unfold sandwich
  have hc : (Hom.ofIsogeny φ).comp (Hom.ofIsogeny φ).dual = (φ.degree : ℤ) • Hom.id W' := by
    rw [Hom.comp_dual_self, Hom.degree_ofIsogeny, natCast_zsmul]
  rw [Hom.mul_def, Hom.mul_def, Hom.comp_assoc, Hom.comp_assoc, ← Hom.comp_assoc (Hom.ofIsogeny φ),
    hc, Hom.zsmul_comp, Hom.id_comp, Hom.comp_zsmul, Hom.comp_zsmul, ← Hom.comp_assoc β]
theorem sandwich_eq_zero (β : Hom W' W') : sandwich φ β = 0 ↔ β = 0 := by
  unfold sandwich
  rw [Hom.comp_eq_zero_iff, Hom.comp_eq_zero_iff]
  have h1 : (Hom.ofIsogeny φ).dual ≠ 0 := by
    rw [Ne, Hom.dual_eq_zero_iff]; exact Hom.ofIsogeny_ne_zero φ
  simp [Hom.ofIsogeny_ne_zero φ]
end Aux
variable [Fintype F]
theorem exists_endEmbedding (x y : F × F) [(shortW x.1 x.2).IsElliptic]
    [(shortW y.1 y.2).IsElliptic] (hW : SSHyp x)
    (φ : Isogeny (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine) :
    ∃ ι : Isogeny.Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine →+*
        FractionRing (SSEnd x hW),
      Function.Injective ι ∧
      (∀ β, algebraMap (SSEnd x hW) (FractionRing (SSEnd x hW))
          ((SSEnd.ringEquiv x hW).symm
            ((Isogeny.Hom.ofIsogeny φ.dual).comp (β.comp (Isogeny.Hom.ofIsogeny φ)))) =
          (φ.degree : FractionRing (SSEnd x hW)) * ι β) ∧
      ι (Isogeny.Hom.ofIsogeny (Isogeny.frobeniusIsogeny (shortW y.1 y.2).toAffine)) =
        algebraMap (SSEnd x hW) (FractionRing (SSEnd x hW))
          ((SSEnd.ringEquiv x hW).symm (frobEnd x)) := by
  classical
  set e := SSEnd.ringEquiv x hW with he
  set K := FractionRing (SSEnd x hW) with hK
  let T : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine →+ K :=
    { toFun := fun β => algebraMap (SSEnd x hW) K (e.symm (sandwich φ β))
      map_zero' := by
        have : sandwich φ 0 = 0 := (sandwich_eq_zero φ 0).2 rfl
        simp [this]
      map_add' := fun β β' => by simp [sandwich_add] }
  have hN : (φ.degree : K) ≠ 0 := Nat.cast_ne_zero.mpr φ.degree_ne_zero
  have hTmul : ∀ β β', T β * T β' = (φ.degree : K) * T (β * β') := by
    intro β β'
    change algebraMap _ K (e.symm (sandwich φ β)) * algebraMap _ K (e.symm (sandwich φ β')) =
      (φ.degree : K) * algebraMap _ K (e.symm (sandwich φ (β * β')))
    rw [← map_mul, ← map_mul, sandwich_mul, map_zsmul, map_zsmul]
    simp
  have hT1 : T 1 = (φ.degree : K) := by
    change algebraMap _ K (e.symm (sandwich φ 1)) = _
    rw [sandwich_one, map_zsmul, map_one, map_zsmul, map_one]
    simp
  let ι : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine →+* K :=
    { toFun := fun β => T β / (φ.degree : K)
      map_one' := by rw [hT1, div_self hN]
      map_mul' := fun β β' => by
        change T (β * β') / (φ.degree : K) = T β / (φ.degree : K) * (T β' / (φ.degree : K))
        rw [div_mul_div_comm, hTmul]
        exact (mul_div_mul_left _ _ hN).symm
      map_zero' := by simp
      map_add' := fun β β' => by simp [add_div] }
  refine ⟨ι, ?_, ?_, ?_⟩
  · intro β β' h
    have h1 : T β = T β' := by
      have := congrArg (fun z => z * (φ.degree : K)) h
      simpa [ι, hN] using this
    have h2 : T (β - β') = 0 := by rw [map_sub, h1, sub_self]
    have h3 : sandwich φ (β - β') = 0 := by
      have : algebraMap (SSEnd x hW) K (e.symm (sandwich φ (β - β'))) = 0 := h2
      rw [map_eq_zero_iff _ (IsFractionRing.injective _ K), EmbeddingLike.map_eq_zero_iff] at this
      exact this
    exact sub_eq_zero.mp ((sandwich_eq_zero φ _).1 h3)
  · intro β
    change algebraMap _ K (e.symm _) = _
    have : (Hom.ofIsogeny φ.dual) = (Hom.ofIsogeny φ).dual := (Hom.dual_ofIsogeny φ).symm
    rw [this]
    change T β = (φ.degree : K) * (T β / (φ.degree : K))
    rw [mul_comm]; exact (div_mul_cancel₀ _ hN).symm
  · have hfr : sandwich φ (Hom.ofIsogeny (Isogeny.frobeniusIsogeny (shortW y.1 y.2).toAffine)) =
        (φ.degree : ℤ) • frobEnd x := by
      unfold sandwich frobEnd
      rw [Hom.ofIsogeny_comp_ofIsogeny, Isogeny.frobeniusIsogeny_comp,
        ← Hom.ofIsogeny_comp_ofIsogeny, ← Hom.comp_assoc, Hom.dual_comp_self,
        Hom.degree_ofIsogeny, ← natCast_zsmul, Hom.zsmul_comp, Hom.id_comp]
    change T _ / (φ.degree : K) = _
    change algebraMap _ K (e.symm (sandwich φ _)) / (φ.degree : K) = _
    rw [hfr, map_zsmul, map_zsmul]
    simp only [zsmul_eq_mul]
    rw [Int.cast_natCast, mul_div_cancel_left₀ _ hN]
end FSS
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.FreeActionSS.EndRing
section
noncomputable section
namespace RamanujanPetersson
namespace FSS
open TauCeti Waterhouse
open TauCeti.Isogeny (Hom)
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]
omit [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)] in
theorem zsmul_cancel {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
    {n : ℤ} (hn : n ≠ 0) {u v : Hom W₁ W₂} (h : n • u = n • v) : u = v := by
  have h1 : n • (u - v) = 0 := by rw [smul_sub, h, sub_self]
  have h2 := QuadraticMap.map_smul (Hom.degreeForm W₁ W₂) n (u - v)
  rw [h1] at h2
  simp only [map_zero, Hom.degreeForm_apply, smul_eq_mul] at h2
  have h3 : ((u - v).degree : ℤ) = 0 := by
    rcases mul_eq_zero.1 h2.symm with h | h
    · exact absurd (mul_self_eq_zero.1 h) hn
    · exact h
  have h4 : (u - v).degree = 0 := by exact_mod_cast h3
  exact sub_eq_zero.mp ((Hom.degree_eq_zero_iff _).1 h4)
section Intertwine
variable (x y : F × F) [(shortW x.1 x.2).IsElliptic] [(shortW y.1 y.2).IsElliptic]
  (hW : SSHyp x) (𝔞 : Ideal (SSEnd x hW))
  (φ : Isogeny (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine)
  (hker : geomKer φ = torsionIdeal x hW 𝔞) (hcop : Nat.Coprime φ.degree p)
include hker hcop
omit [DecidableEq F] in
theorem exists_intertwiner_sep (α : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)
    (hα : Nat.Coprime α.degree p) :
    ∃ β : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine,
      β.comp (Hom.ofIsogeny φ) = (Hom.ofIsogeny φ).comp α := by
  classical
  have := charP_of_expChar (F := F) (p := p)
  have hz : α ≠ 0 := by
    rintro rfl
    rw [Hom.degree_zero, Nat.coprime_zero_left] at hα
    exact (Fact.out : p.Prime).one_lt.ne' hα
  set α' := Hom.toIsogeny hz with hα'
  have hαα : Hom.ofIsogeny α' = α := Hom.ofIsogeny_toIsogeny hz
  have hdeg : Nat.Coprime (φ.comp α').degree p := by
    rw [Isogeny.degree_comp]
    refine Nat.Coprime.mul_left hcop ?_
    rw [← Hom.degree_ofIsogeny, hαα]; exact hα
  have hle : geomKer φ ≤ geomKer (φ.comp α') := by
    intro P hP
    have hP' : act α P ∈ geomKer φ := by
      rw [hker] at hP ⊢; exact act_mem_torsionIdeal x hW 𝔞 α hP
    change act (Hom.ofIsogeny (φ.comp α')) P = 0
    rw [act_ofIsogeny_comp, hαα]
    exact hP'
  obtain ⟨θ, hθ⟩ := exists_comp_of_geomKer_le (p := p) φ (φ.comp α') hcop hdeg hle
  refine ⟨Hom.ofIsogeny θ, ?_⟩
  rw [Hom.ofIsogeny_comp_ofIsogeny, hθ, ← Hom.ofIsogeny_comp_ofIsogeny, hαα]
omit [DecidableEq F] in
theorem exists_intertwiner (hp5 : 5 ≤ p)
    (α : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine) :
    ∃ β : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine,
      β.comp (Hom.ofIsogeny φ) = (Hom.ofIsogeny φ).comp α := by
  classical
  obtain ⟨k, -, hk⟩ := exists_degree_translate (p := p) hp5 α 1 (by
    intro h
    have := Int.le_of_dvd (by norm_num) h
    omega)
  set f := α + (((k : ℤ) * 1)) • (1 : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)
    with hf
  have hcf : Nat.Coprime f.degree p := by
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 ?_)
    intro h
    exact hk (by exact_mod_cast h)
  obtain ⟨βf, hβf⟩ := exists_intertwiner_sep x y hW 𝔞 φ hker hcop f hcf
  refine ⟨βf - (((k : ℤ) * 1)) • (1 : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine), ?_⟩
  have hα : α = f - (((k : ℤ) * 1)) •
      (1 : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine) := by
    rw [hf, add_sub_cancel_right]
  rw [Hom.sub_comp, Hom.zsmul_comp, hβf, hα, Hom.comp_sub, Hom.comp_zsmul, Hom.one_def,
    Hom.one_def, Hom.id_comp, Hom.comp_id]
omit [DecidableEq F] hker in
theorem exists_comp_of_kills (hp5 : 5 ≤ p)
    (a : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)
    (ha : ∀ P ∈ geomKer φ, act a P = 0) :
    ∃ χ : Hom (shortW y.1 y.2).toAffine (shortW x.1 x.2).toAffine,
      a = χ.comp (Hom.ofIsogeny φ) := by
  classical
  have := charP_of_expChar (F := F) (p := p)
  set N : ℤ := (φ.degree : ℤ) with hN
  have hpN : ¬ (p : ℤ) ∣ N := by
    intro h
    have h' : p ∣ φ.degree := Int.natCast_dvd_natCast.mp (by simpa [hN] using h)
    have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm hcop) h'
    exact (Fact.out : p.Prime).one_lt.ne' this
  obtain ⟨k, -, hk⟩ := exists_degree_translate (p := p) hp5 a N hpN
  set f := a + (((k : ℤ) * N)) • (1 : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)
    with hf
  have hN1 : (N • (1 : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)) =
      (Hom.ofIsogeny φ).dual.comp (Hom.ofIsogeny φ) := by
    rw [Hom.dual_comp_self, Hom.degree_ofIsogeny, hN, natCast_zsmul, Hom.one_def]
  have hkN : (((k : ℤ) * N)) • (1 : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine) =
      ((k : ℤ) • (Hom.ofIsogeny φ).dual).comp (Hom.ofIsogeny φ) := by
    rw [Hom.zsmul_comp, ← hN1, mul_smul]
  have hcf : Nat.Coprime f.degree p := by
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 ?_)
    intro h
    exact hk (by exact_mod_cast h)
  have hz : f ≠ 0 := by
    rintro h0
    rw [h0, Hom.degree_zero, Nat.coprime_zero_left] at hcf
    exact (Fact.out : p.Prime).one_lt.ne' hcf
  set f' := Hom.toIsogeny hz
  have hff : Hom.ofIsogeny f' = f := Hom.ofIsogeny_toIsogeny hz
  have hle : geomKer φ ≤ geomKer f' := by
    intro P hP
    change act (Hom.ofIsogeny f') P = 0
    rw [hff, hf, act_add, ha P hP, zero_add, hkN, act_comp]
    have h0 : act (Hom.ofIsogeny φ) P = 0 := hP
    rw [h0, map_zero]
  obtain ⟨θ, hθ⟩ := exists_comp_of_geomKer_le (p := p) φ f' hcop (by
    rw [← Hom.degree_ofIsogeny, hff]; exact hcf) hle
  refine ⟨Hom.ofIsogeny θ - (k : ℤ) • (Hom.ofIsogeny φ).dual, ?_⟩
  rw [Hom.sub_comp, Hom.ofIsogeny_comp_ofIsogeny, hθ, hff, ← hkN, hf, add_sub_cancel_right]
omit [DecidableEq F] in
theorem exists_intertwiner_of_end (hp5 : 5 ≤ p)
    (h𝔞 : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (SSEnd x hW))
      (FractionRing (SSEnd x hW))))
    (hc𝔞 : (Nat.card (SSEnd x hW ⧸ 𝔞)).Coprime p)
    (β : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine) :
    ∃ α : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine,
      β.comp (Hom.ofIsogeny φ) = (Hom.ofIsogeny φ).comp α := by
  classical
  set e := SSEnd.ringEquiv x hW with he
  set φ' := Hom.ofIsogeny φ with hφ'
  set N : ℕ := φ.degree with hN
  have hN0 : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr φ.degree_ne_zero
  set D : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine :=
    φ'.dual.comp (β.comp φ') with hD
  have hφφd : φ'.comp φ'.dual = (N : ℤ) • Hom.id (shortW y.1 y.2).toAffine := by
    rw [Hom.comp_dual_self, hφ', Hom.degree_ofIsogeny, hN, natCast_zsmul]
  have hann : ∀ s : SSEnd x hW, s ∈ 𝔞 →
      ∃ χ : Hom (shortW y.1 y.2).toAffine (shortW x.1 x.2).toAffine, e s = χ.comp φ' := by
    intro s hs
    have h1 : s ∈ annOf x hW (torsionIdeal x hW 𝔞) := by
      rw [annOf_torsionIdeal hp5 x hW 𝔞 h𝔞 hc𝔞]; exact hs
    rw [← hker] at h1
    exact exists_comp_of_kills x y φ hcop hp5 (e s) (fun P hP => h1 P hP)
  have hmem : ∀ χ : Hom (shortW y.1 y.2).toAffine (shortW x.1 x.2).toAffine,
      e.symm (χ.comp φ') ∈ 𝔞 := by
    intro χ
    rw [← annOf_torsionIdeal hp5 x hW 𝔞 h𝔞 hc𝔞, ← hker]
    intro P hP
    change act (e (e.symm (χ.comp φ'))) P = 0
    rw [RingEquiv.apply_symm_apply, act_comp]
    have h0 : act φ' P = 0 := hP
    rw [h0, map_zero]
  have hle : Ideal.span {e.symm D} * 𝔞 ≤ Ideal.span {(N : SSEnd x hW)} * 𝔞 := by
    rw [Ideal.span_singleton_mul_le_iff]
    intro s hs
    obtain ⟨χ, hχ⟩ := hann s hs
    have key : s * e.symm D = (N : SSEnd x hW) * e.symm ((χ.comp β).comp φ') := by
      apply e.injective
      rw [map_mul, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, hχ,
        map_natCast, Hom.mul_def, hD, Hom.comp_assoc, ← Hom.comp_assoc φ', hφφd, Hom.zsmul_comp,
        Hom.id_comp, Hom.comp_zsmul, ← Hom.comp_assoc χ, ← nsmul_eq_mul, natCast_zsmul]
    rw [mul_comm (e.symm D) s, key]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (hmem _)
  obtain ⟨α₀, hα₀⟩ := dvd_of_span_mul_le 𝔞 h𝔞 _ _ hle
  refine ⟨e α₀, ?_⟩
  refine zsmul_cancel hN0 ?_
  have hD2 : D = (N : ℤ) • e α₀ := by
    have := congrArg e hα₀
    rw [RingEquiv.apply_symm_apply, map_mul, map_natCast] at this
    rw [this, ← nsmul_eq_mul, natCast_zsmul]
  have hφD : φ'.comp D = (N : ℤ) • β.comp φ' := by
    rw [hD, ← Hom.comp_assoc, hφφd, Hom.zsmul_comp, Hom.id_comp]
  calc (N : ℤ) • β.comp φ' = φ'.comp D := hφD.symm
    _ = φ'.comp ((N : ℤ) • e α₀) := by rw [hD2]
    _ = (N : ℤ) • φ'.comp (e α₀) := Hom.comp_zsmul _ _ _
end Intertwine
omit [DecidableEq F] in
theorem endIndex_quotient (hp5 : 5 ≤ p) (x y : F × F)
    [(shortW x.1 x.2).IsElliptic] [(shortW y.1 y.2).IsElliptic]
    (hW : SSHyp x) (𝔞 : Ideal (SSEnd x hW))
    (h : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (SSEnd x hW))
        (FractionRing (SSEnd x hW))))
    (hc𝔞 : (Nat.card (SSEnd x hW ⧸ 𝔞)).Coprime p)
    (φ : Isogeny (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine)
    (hker : geomKer φ = torsionIdeal x hW 𝔞) (hcop : Nat.Coprime φ.degree p) :
    endIndex y = endIndex x := by
  classical
  set φ' := Hom.ofIsogeny φ with hφ'
  have huniq : ∀ β₁ β₂ : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine,
      β₁.comp φ' = β₂.comp φ' → β₁ = β₂ := by
    intro β₁ β₂ hh
    have : (β₁ - β₂).comp φ' = 0 := by rw [Hom.sub_comp, hh, sub_self]
    rcases Hom.comp_eq_zero_iff.1 this with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 (Hom.ofIsogeny_ne_zero φ)
  choose c hc using exists_intertwiner x y hW 𝔞 φ hker hcop hp5
  let cH : EndF x →+* EndF y :=
    { toFun := c
      map_one' := huniq _ _ (by rw [hc, Hom.one_def, Hom.one_def, Hom.id_comp, Hom.comp_id])
      map_mul' := fun a b => huniq _ _ (by
        rw [hc, Hom.mul_def, Hom.mul_def, Hom.comp_assoc (c a) (c b) φ', hc b,
          ← Hom.comp_assoc (c a) φ' b, hc a, Hom.comp_assoc φ' a b])
      map_zero' := huniq _ _ (by rw [hc, Hom.comp_zero, Hom.zero_comp])
      map_add' := fun a b => huniq _ _ (by
        rw [hc, Hom.add_comp, hc, hc, Hom.comp_add]) }
  have hcH : ∀ a, cH a = c a := fun a => rfl
  have hbij : Function.Bijective cH := by
    constructor
    · intro a b hab
      have : (c a).comp φ' = (c b).comp φ' := by rw [show c a = c b from hab]
      rw [hc, hc] at this
      have h0 : φ'.comp (a - b) = 0 := by rw [Hom.comp_sub, this, sub_self]
      rcases Hom.comp_eq_zero_iff.1 h0 with h1 | h1
      · exact absurd h1 (Hom.ofIsogeny_ne_zero φ)
      · exact sub_eq_zero.mp h1
    · intro β
      obtain ⟨a, ha⟩ := exists_intertwiner_of_end x y hW 𝔞 φ hker hcop hp5 h hc𝔞 β
      exact ⟨a, huniq _ _ (by rw [hcH, hc, ha])⟩
  have hfrob : cH (frobEnd x) = frobEnd y := by
    refine huniq _ _ ?_
    change (c (frobEnd x)).comp φ' = _
    rw [hc]
    unfold frobEnd
    rw [hφ', Hom.ofIsogeny_comp_ofIsogeny, Hom.ofIsogeny_comp_ofIsogeny,
      Isogeny.frobeniusIsogeny_comp]
  have hx : endIndex x = (Subalgebra.toSubmodule
      (Algebra.adjoin ℤ ({frobEnd x} : Set (EndF x)))).toAddSubgroup.index := by
    unfold endIndex; rw [dite_eq_left (inferInstance : (shortW x.1 x.2).IsElliptic)]
  have hy' : endIndex y = (Subalgebra.toSubmodule
      (Algebra.adjoin ℤ ({frobEnd y} : Set (EndF y)))).toAddSubgroup.index := by
    unfold endIndex; rw [dite_eq_left (inferInstance : (shortW y.1 y.2).IsElliptic)]
  rw [hx, hy']
  let eqv : EndF x ≃+* EndF y := RingEquiv.ofBijective cH hbij
  have hfrob' : eqv (frobEnd x) = frobEnd y := hfrob
  have := index_adjoin_ringEquiv eqv (frobEnd x)
  rw [hfrob'] at this
  exact this
end FSS
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.FreeActionSS.Iso
section
noncomputable section
namespace RamanujanPetersson
namespace FSS
open TauCeti Waterhouse
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]
omit [DecidableEq F] in
theorem mem_iff_exists_comp (hp5 : 5 ≤ p) (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : SSHyp x) (𝔞 : Ideal (SSEnd x hW))
    (h𝔞 : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (SSEnd x hW))
        (FractionRing (SSEnd x hW))))
    (hc𝔞 : (Nat.card (SSEnd x hW ⧸ 𝔞)).Coprime p)
    {V : WeierstrassCurve F} [V.IsElliptic]
    (φ : Isogeny (shortW x.1 x.2).toAffine V.toAffine)
    (hk : geomKer φ = torsionIdeal x hW 𝔞) (hd : φ.degree = Nat.card (SSEnd x hW ⧸ 𝔞))
    (α : SSEnd x hW) :
    α ∈ 𝔞 ↔ ∃ g : Isogeny.Hom V.toAffine (shortW x.1 x.2).toAffine,
      SSEnd.ringEquiv x hW α = g.comp (Isogeny.Hom.ofIsogeny φ) := by
  classical
  have : CharP F p := charP_of_expChar
  have hN0 : Nat.card (SSEnd x hW ⧸ 𝔞) ≠ 0 := by
    intro h0
    rw [h0] at hc𝔞
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.coprime_zero_left p |>.1 hc𝔞)
  have : Finite (SSEnd x hW ⧸ 𝔞) := Nat.finite_of_card_ne_zero hN0
  set N := Nat.card (SSEnd x hW ⧸ 𝔞) with hNdef
  have hN𝔞 : (N : SSEnd x hW) ∈ 𝔞 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact natCard_cast_quot_eq_zero 𝔞
  have hNF : (N : F) ≠ 0 := by
    intro h0
    rw [CharP.cast_eq_zero_iff F p] at h0
    exact (Fact.out : p.Prime).one_lt.ne' (hc𝔞.symm.eq_one_of_dvd h0)
  have hφp : Nat.Coprime φ.degree p := by rw [hd]; exact hc𝔞
  have hnat : ∀ (n : ℕ) (R : GeomPt (shortW x.1 x.2)), actO x hW (n : SSEnd x hW) R = n • R :=
    fun n R => by
      simp only [actO, map_natCast]; rfl
  constructor
  · intro hα
    refine factor_end (p := p) φ hφp N hNF (fun P hP => ?_) _ (fun P hP => ?_)
    · rw [hk] at hP
      rw [← hnat]
      exact hP _ hN𝔞
    · rw [hk] at hP
      exact hP α hα
  · rintro ⟨g, hg⟩
    have h2 := annOf_torsionIdeal hp5 x hW 𝔞 h𝔞 hc𝔞
    rw [← h2]
    intro P hP
    rw [← hk] at hP
    have hP0 : act (Isogeny.Hom.ofIsogeny φ) P = 0 := hP
    change actO x hW α P = 0
    have : actO x hW α P = act (SSEnd.ringEquiv x hW α) P := rfl
    rw [this, hg, act_comp, hP0]
    exact (act g).map_zero
omit [DecidableEq F] in
theorem invClass_eq_of_iso (hp5 : 5 ≤ p) (_h2 : (2 : F) ≠ 0) (x y₁ y₂ : F × F)
    [(shortW x.1 x.2).IsElliptic] [(shortW y₁.1 y₁.2).IsElliptic] [(shortW y₂.1 y₂.2).IsElliptic]
    (hW : SSHyp x) (𝔞 𝔟 : Ideal (SSEnd x hW))
    (h𝔞 : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (SSEnd x hW))
        (FractionRing (SSEnd x hW))))
    (h𝔟 : IsUnit (𝔟 : FractionalIdeal (nonZeroDivisors (SSEnd x hW))
        (FractionRing (SSEnd x hW))))
    (hc𝔞 : (Nat.card (SSEnd x hW ⧸ 𝔞)).Coprime p)
    (hc𝔟 : (Nat.card (SSEnd x hW ⧸ 𝔟)).Coprime p)
    (φ₁ : Isogeny (shortW x.1 x.2).toAffine (shortW y₁.1 y₁.2).toAffine)
    (φ₂ : Isogeny (shortW x.1 x.2).toAffine (shortW y₂.1 y₂.2).toAffine)
    (hk₁ : geomKer φ₁ = torsionIdeal x hW 𝔞) (hk₂ : geomKer φ₂ = torsionIdeal x hW 𝔟)
    (hd₁ : φ₁.degree = Nat.card (SSEnd x hW ⧸ 𝔞))
    (hd₂ : φ₂.degree = Nat.card (SSEnd x hW ⧸ 𝔟))
    (θ : Isogeny (shortW y₁.1 y₁.2).toAffine (shortW y₂.1 y₂.2).toAffine) (hθ : θ.degree = 1) :
    invClass 𝔞 h𝔞 = invClass 𝔟 h𝔟 := by
  classical
  set O := SSEnd x hW
  set e := SSEnd.ringEquiv x hW with he
  set N₂ := Nat.card (O ⧸ 𝔟) with hN₂
  have hA := mem_iff_exists_comp hp5 x hW 𝔞 h𝔞 hc𝔞 φ₁ hk₁ hd₁
  have hB := mem_iff_exists_comp hp5 x hW 𝔟 h𝔟 hc𝔟 φ₂ hk₂ hd₂
  obtain ⟨c, hct, htc⟩ := exists_inverse_hom θ hθ
  set t := Isogeny.Hom.ofIsogeny θ with ht
  set f₁ := Isogeny.Hom.ofIsogeny φ₁
  set f₂ := Isogeny.Hom.ofIsogeny φ₂
  set ψ' : Isogeny.Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine :=
    f₂.dual.comp (t.comp f₁) with hψ'
  have key : ∀ g' : Isogeny.Hom (shortW y₂.1 y₂.2).toAffine (shortW x.1 x.2).toAffine,
      (g'.comp f₂).comp ψ' = (N₂ : ℕ) • ((g'.comp t).comp f₁) := by
    intro g'
    rw [hψ', Isogeny.Hom.comp_assoc g' f₂, ← Isogeny.Hom.comp_assoc f₂ f₂.dual,
      Isogeny.Hom.comp_dual_self, Isogeny.Hom.degree_ofIsogeny, hd₂, ← natCast_zsmul,
      Isogeny.Hom.zsmul_comp, Isogeny.Hom.id_comp, Isogeny.Hom.comp_zsmul, natCast_zsmul,
      Isogeny.Hom.comp_assoc]
  have hE : ∀ (n : ℕ) (a : O), e ((n : O) * a) = n • e a := fun n a => by
    rw [map_mul, map_natCast, nsmul_eq_mul]
  set ψO : O := e.symm ψ' with hψO
  have heψ : e ψO = ψ' := e.apply_symm_apply _
  have hmain : Ideal.span {ψO} * 𝔟 = Ideal.span {(N₂ : O)} * 𝔞 := by
    apply le_antisymm
    · intro y hy
      obtain ⟨b, hb, rfl⟩ := Ideal.mem_span_singleton_mul.1 hy
      obtain ⟨g', hg'⟩ := (hB b).1 hb
      have ha : e.symm ((g'.comp t).comp f₁) ∈ 𝔞 :=
        (hA _).2 ⟨g'.comp t, by rw [e.apply_symm_apply]⟩
      refine Ideal.mem_span_singleton_mul.2 ⟨_, ha, e.injective ?_⟩
      rw [hE, e.apply_symm_apply, mul_comm, map_mul, heψ, hg', ← key g']
      rfl
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := Ideal.mem_span_singleton_mul.1 hy
      obtain ⟨g, hg⟩ := (hA a).1 ha
      have hb : e.symm ((g.comp c).comp f₂) ∈ 𝔟 :=
        (hB _).2 ⟨g.comp c, by rw [e.apply_symm_apply]⟩
      refine Ideal.mem_span_singleton_mul.2 ⟨_, hb, e.injective ?_⟩
      rw [hE, hg, mul_comm, map_mul, heψ, e.apply_symm_apply]
      have := key (g.comp c)
      rw [Isogeny.Hom.comp_assoc g c t, hct, Isogeny.Hom.comp_id] at this
      exact this
  have hψ0 : ψO ≠ 0 := by
    intro h0
    have : ψ' = 0 := by rw [← heψ, h0, map_zero]
    rw [hψ'] at this
    rcases Isogeny.Hom.comp_eq_zero_iff.1 this with h | h
    · exact Isogeny.Hom.ofIsogeny_ne_zero _ ((Isogeny.Hom.dual_eq_zero_iff).1 h)
    · rcases Isogeny.Hom.comp_eq_zero_iff.1 h with h' | h'
      · exact Isogeny.Hom.ofIsogeny_ne_zero _ h'
      · exact Isogeny.Hom.ofIsogeny_ne_zero _ h'
  have hN0 : (N₂ : O) ≠ 0 := by
    have : N₂ ≠ 0 := by
      intro h0
      rw [h0] at hc𝔟
      exact (Fact.out : p.Prime).one_lt.ne' (Nat.coprime_zero_left p |>.1 hc𝔟)
    exact_mod_cast this
  unfold invClass
  rw [ClassGroup.mk_eq_mk_of_coe_ideal (I' := 𝔞) (J' := 𝔟) h𝔞.unit_spec h𝔟.unit_spec]
  exact ⟨N₂, ψO, hN0, hψ0, hmain.symm⟩
end FSS
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.FreeActionSS
section
noncomputable section
namespace RamanujanPetersson
open Finset
theorem nonsing_of_scaleAB {F : Type*} [Field F] (z y : F × F) (u : Fˣ) (h : scaleAB u z = y)
    (hy : 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0) : 4 * z.1 ^ 3 + 27 * z.2 ^ 2 ≠ 0 := by
  intro h0
  apply hy
  rw [← h]
  simp only [scaleAB]
  linear_combination ((u : F) ^ 12) * h0
theorem card_classGroup_le_of_sq_lt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p : ℕ} [Fact p.Prime] [CharP F p] (hp5 : 5 ≤ p) (x : F × F)
    (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0) [(shortW x.1 x.2).IsElliptic]
    (ht : (shortW x.1 x.2).frobeniusTrace ^ 2 < 4 * (Fintype.card F : ℤ))
    (X : Finset (F × F))
    (hcomplete : ∀ y : F × F, 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0 →
      traceFrob (shortW y.1 y.2) = traceFrob (shortW x.1 x.2) →
      ∃ z ∈ X, ∃ u : Fˣ, scaleAB u z = y)
    (_hdist : ∀ z ∈ X, ∀ w ∈ X, ∀ u : Fˣ, scaleAB u z = w → z = w) :
    letI := commEnd (shortW x.1 x.2) ht
    Nat.card (ClassGroup (TauCeti.Isogeny.Hom (shortW x.1 x.2).toAffine
        (shortW x.1 x.2).toAffine)) ≤
      Finset.card (X.filter fun z => endIndex z = endIndex x) := by
  classical
  have hW : SSHyp x := by unfold SSHyp; rwa [Nat.card_eq_fintype_card]
  have : ExpChar F p := ExpChar.prime Fact.out
  have hp2 : 2 < p := by omega
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : F) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) ((CharP.cast_eq_zero_iff F p 2).1 h2)
    omega
  have h3 : (3 : F) ≠ 0 := by
    intro h
    have h2 : ((3 : ℕ) : F) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) ((CharP.cast_eq_zero_iff F p 3).1 h2)
    omega
  choose 𝔞 h𝔞 hcl hcop using fun c => FSS.exists_rep_coprime (p := p) x hW c
  have hcard : ∀ c, Nat.card (FSS.torsionIdeal x hW (𝔞 c)) = Nat.card (SSEnd x hW ⧸ 𝔞 c) :=
    fun c => FSS.card_torsionIdeal hp5 x hW (𝔞 c) (h𝔞 c) (hcop c)
  have hfin : ∀ c, Finite (FSS.torsionIdeal x hW (𝔞 c)) := fun c => by
    refine Nat.finite_of_card_ne_zero ?_
    rw [hcard c]
    intro h0
    have := hcop c
    rw [h0, Nat.coprime_zero_left] at this
    exact (Fact.out : p.Prime).one_lt.ne' this
  choose y hy φ hker using fun c =>
    exists_quotient hp5 h2 x hx (FSS.torsionIdeal x hW (𝔞 c)) (hfin c)
      (by rw [hcard c]; exact hcop c)
      (fun P hP => FSS.act_mem_torsionIdeal x hW (𝔞 c) _ hP)
  have hell : ∀ c, (shortW (y c).1 (y c).2).IsElliptic := fun c =>
    shortW_isElliptic h2 _ _ (hy c)
  have hrep : ∀ c, ∃ z ∈ X, ∃ u : Fˣ, scaleAB u z = y c := fun c =>
    hcomplete (y c) (hy c) (traceFrob_eq_of_isogeny x (y c) (φ c))
  choose z hzX u hu using hrep
  have hidx : ∀ c, endIndex (z c) = endIndex x := fun c =>
    (endIndex_eq_of_scaleAB (z c) (y c) (u c) (hu c)
      (nonsing_of_scaleAB _ _ _ (hu c) (hy c))).trans
      (FSS.endIndex_quotient hp5 x (y c) hW (𝔞 c) (h𝔞 c) (hcop c) (φ c) (hker c).1
        (by rw [(hker c).2, hcard c]; exact hcop c))
  let Φ : ClassGroup (SSEnd x hW) → {w // w ∈ X.filter fun w => endIndex w = endIndex x} :=
    fun c => ⟨z c, Finset.mem_filter.2 ⟨hzX c, hidx c⟩⟩
  have hinj : Function.Injective Φ := by
    intro c₁ c₂ h
    have hz : z c₁ = z c₂ := congrArg Subtype.val h
    have hs : scaleAB (u c₂ * (u c₁)⁻¹) (y c₁) = y c₂ := by
      rw [← hu c₁, ← hu c₂, hz]
      simp only [scaleAB, Units.val_mul, Units.val_inv_eq_inv_val, Prod.mk.injEq]
      have h1 : ((u c₁ : F)) ≠ 0 := (u c₁).ne_zero
      constructor <;> field_simp
    obtain ⟨θ, hθ⟩ := exists_degree_one_of_scaleAB (y c₁) (y c₂) _ hs
    have := FSS.invClass_eq_of_iso hp5 h2 x (y c₁) (y c₂) hW (𝔞 c₁) (𝔞 c₂) (h𝔞 c₁) (h𝔞 c₂)
      (hcop c₁) (hcop c₂) (φ c₁) (φ c₂) (hker c₁).1 (hker c₂).1
      ((hker c₁).2.trans (hcard c₁)) ((hker c₂).2.trans (hcard c₂)) θ hθ
    rw [hcl c₁, hcl c₂] at this
    exact this
  calc Nat.card (ClassGroup (SSEnd x hW))
      ≤ Nat.card {w // w ∈ X.filter fun w => endIndex w = endIndex x} :=
        Nat.card_le_card_of_injective Φ hinj
    _ = Finset.card (X.filter fun z => endIndex z = endIndex x) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.SS.Odd
section
section
namespace RamanujanPetersson
open Finset
lemma card_filter_endIndex_ge (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ)
    (X : Finset (GaloisField p n × GaloisField p n))
    (hcomplete : ∀ y : GaloisField p n × GaloisField p n, 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0 →
      traceFrob (shortW y.1 y.2) = 0 → ∃ z ∈ X, ∃ u : (GaloisField p n)ˣ, scaleAB u z = y)
    (hdist : ∀ z ∈ X, ∀ w ∈ X, ∀ u : (GaloisField p n)ˣ, scaleAB u z = w → z = w)
    (x : GaloisField p n × GaloisField p n) (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0)
    [(shortW x.1 x.2).IsElliptic] (h0 : traceFrob (shortW x.1 x.2) = 0) (hn : 1 ≤ n)
    (ω : EndF x) (s m : ℤ)
    (hbasis : ∀ z : EndF x, ∃! uv : ℤ × ℤ, z = (uv.1 : EndF x) + (uv.2 : EndF x) * ω)
    (hω : ω ^ 2 = (s : EndF x) * ω - (m : EndF x)) (hd : s ^ 2 - 4 * m < 0) :
    primFormCount (4 * m - s ^ 2) ≤ #{z ∈ X | endIndex z = endIndex x} := by
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p n (by omega)
  have ht : (shortW x.1 x.2).frobeniusTrace ^ 2 < 4 * (Fintype.card (GaloisField p n) : ℤ) := by
    rw [← traceFrob_eq_frobeniusTrace, h0, hcard]
    have hp0 : 0 < p := by omega
    have : (0 : ℤ) < (p : ℤ) ^ n := by positivity
    push_cast; nlinarith
  have h := card_classGroup_le_of_sq_lt (p := p) hp5 x hx ht X
    (fun y hy hty => hcomplete y hy (by rw [hty, h0])) hdist
  let := commEnd (shortW x.1 x.2) ht
  have hL := card_classGroup_eq_primFormCount (EndF x) ω s m hbasis hω hd
  rw [hL] at h
  exact h
lemma autCard_pos {F : Type*} [Field F] [Fintype F] [DecidableEq F] (x : F × F) : 0 < autCard x := by
  unfold autCard
  refine Finset.card_pos.2 ⟨1, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [scaleAB]⟩⟩
lemma bc_nonsing (p n : ℕ) [Fact p.Prime] (x : ZMod p × ZMod p)
    (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0) :
    4 * (bcAB p n x).1 ^ 3 + 27 * (bcAB p n x).2 ^ 2 ≠ 0 := by
  intro h
  apply hx
  apply (algebraMap (ZMod p) (GaloisField p n)).injective
  simpa only [map_add, map_mul, map_pow, map_ofNat, map_zero] using h
lemma not_isSquare_neg_one (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) : ¬ IsSquare (-1 : ZMod p) := by
  intro h
  have := (ZMod.exists_sq_eq_neg_one_iff (p := p)).1 h
  omega
lemma ringChar_ne_two (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; omega
lemma disjoint_filter_ne {α : Type*} [DecidableEq α] (X : Finset α) (f : α → ℕ) (e₁ e₂ : ℕ)
    (h : e₁ ≠ e₂) : Disjoint (X.filter fun z => f z = e₁) (X.filter fun z => f z = e₂) := by
  rw [Finset.disjoint_filter]; intro z _ h1 h2; exact h (h1.symm.trans h2)
set_option maxHeartbeats 600000 in
theorem traceCount_zero_ge_odd (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : Odd n) :
    ((p : ℚ) ^ n - 1) / 2 * hurwitzP p (4 * (p : ℤ) ^ n) ≤ (traceCount (GaloisField p n) 0 : ℚ) := by
  have hn1 : 1 ≤ n := hn.pos
  obtain ⟨k, rfl⟩ := hn
  have hc : ∀ m : ℕ, 0 < m → m < p → ((m : ℕ) : GaloisField p (2 * k + 1)) ≠ 0 := fun m hm hmp h0 => by
    rw [CharP.cast_eq_zero_iff (GaloisField p (2 * k + 1)) p] at h0
    exact absurd (Nat.le_of_dvd hm h0) (by omega)
  have h2 : (2 : GaloisField p (2 * k + 1)) ≠ 0 := by simpa using hc 2 (by norm_num) (by omega)
  have h3 : (3 : GaloisField p (2 * k + 1)) ≠ 0 := by simpa using hc 3 (by norm_num) (by omega)
  obtain ⟨X, hX, hdist, hcomplete, hTC⟩ := exists_complete_reps_traceCount h2 h3 0
  have hcard : Fintype.card (GaloisField p (2 * k + 1)) = p ^ (2 * k + 1) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p _ (by omega)
  rw [hurwitzP_four_pow_odd p hp5 k]
  have key : ∀ S ⊆ X, ((p : ℚ) ^ (2 * k + 1) - 1) / 2 * (S.card : ℚ) ≤
      (traceCount (GaloisField p (2 * k + 1)) 0 : ℚ) := by
    intro S hS
    rw [hTC, hcard]
    push_cast
    have hq : (1 : ℚ) ≤ (p : ℚ) ^ (2 * k + 1) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p))
    have : (S.card : ℚ) / 2 ≤ ∑ x ∈ X, 1 / (autCard x : ℚ) := by
      calc (S.card : ℚ) / 2 = ∑ x ∈ S, (1 / 2 : ℚ) := by simp [Finset.sum_const]; ring
        _ ≤ ∑ x ∈ S, 1 / (autCard x : ℚ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          obtain ⟨hx1, hx2⟩ := hX x (hS hx)
          have := autCard_le_two_of_traceFrob_zero p hp5 _ ⟨k, rfl⟩ x hx1 hx2
          have hp := autCard_pos x
          exact one_div_le_one_div_of_le (by exact_mod_cast hp) (by exact_mod_cast this)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)
    nlinarith
  have hX' : ∀ x : ZMod p × ZMod p, 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 → traceFrob (shortW x.1 x.2) = 0 →
      traceFrob (shortW (bcAB p (2 * k + 1) x).1 (bcAB p (2 * k + 1) x).2) = 0 := by
    intro x hx h0
    have := traceFrob_baseChange_of_traceFrob_eq_zero p hp5 x.1 x.2 hx h0 (2 * k + 1) (by omega)
    simpa using this
  have hell : ∀ x : ZMod p × ZMod p, 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 →
      (shortW (bcAB p (2 * k + 1) x).1 (bcAB p (2 * k + 1) x).2).IsElliptic := fun x hx =>
    shortW_isElliptic h2 _ _ (bc_nonsing p _ x hx)
  have hpow : (0 : ℤ) < (p : ℤ) ^ (2 * k + 1) := by
    have : 0 < p := by omega
    positivity
  by_cases hp4 : p % 4 = 3
  · rw [ite_eq_left hp4]
    have hc1 : traceFrob (shortW (1 : ZMod p) 0) = 0 :=
      traceFrob_shortW_a_zero_of_not_isSquare (ringChar_ne_two p hp5) (not_isSquare_neg_one p hp4) 1 one_ne_zero
    have hc2 : traceFrob (shortW (-1 : ZMod p) 0) = 0 :=
      traceFrob_shortW_a_zero_of_not_isSquare (ringChar_ne_two p hp5) (not_isSquare_neg_one p hp4) (-1) (neg_ne_zero.2 one_ne_zero)
    have hz2 : (2 : ZMod p) ≠ 0 := by
      have := ZMod.natCast_eq_zero_iff 2 p |>.not
      simpa using this.2 (by intro h; have := Nat.le_of_dvd (by norm_num) h; omega)
    have hn1 : 4 * (1 : ZMod p) ^ 3 + 27 * (0 : ZMod p) ^ 2 ≠ 0 := by
      simp only [one_pow, zero_pow two_ne_zero, mul_zero, add_zero, mul_one]
      have : (4 : ZMod p) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero hz2 hz2
    have hn2 : 4 * (-1 : ZMod p) ^ 3 + 27 * (0 : ZMod p) ^ 2 ≠ 0 := by
      simpa using hn1
    let x₁ : ZMod p × ZMod p := (1, 0)
    let x₂ : ZMod p × ZMod p := (-1, 0)
    have := hell x₁ hn1
    have := hell x₂ hn2
    have hnon1 : ¬ ∃ e₁ e₂ e₃ : ZMod p, ∀ X : ZMod p,
        X ^ 3 + x₁.1 * X + x₁.2 = (X - e₁) * (X - e₂) * (X - e₃) := by
      rintro ⟨e₁, e₂, e₃, he⟩
      have hr : ∀ e, (e = e₁ ∨ e = e₂ ∨ e = e₃) → e = 0 := by
        intro e hee
        have h0 : e ^ 3 + 1 * e + 0 = 0 := by
          have := he e
          rcases hee with rfl | rfl | rfl <;> simpa [x₁] using this
        have : e * (e ^ 2 + 1) = 0 := by linear_combination h0
        rcases mul_eq_zero.1 this with h | h
        · exact h
        · exact absurd ⟨e, by linear_combination -h⟩ (not_isSquare_neg_one p hp4)
      have := he 1
      rw [hr e₁ (Or.inl rfl), hr e₂ (Or.inr (Or.inl rfl)), hr e₃ (Or.inr (Or.inr rfl))] at this
      simp [x₁] at this
    have hsp2 : ∃ e₁ e₂ e₃ : ZMod p, ∀ X : ZMod p,
        X ^ 3 + x₂.1 * X + x₂.2 = (X - e₁) * (X - e₂) * (X - e₃) :=
      ⟨0, 1, -1, fun X => by simp [x₂]; ring⟩
    obtain ⟨ω₁, hb₁, hω₁, hi₁⟩ := exists_endBasis_sqrt p hp5 (2 * k + 1) ⟨k, rfl⟩ x₁ hn1 hc1 (Or.inr hnon1)
    obtain ⟨ω₂, hb₂, hω₂, hi₂⟩ := exists_endBasis_half p hp5 hp4 (2 * k + 1) ⟨k, rfl⟩ x₂ hn2 hc2 hsp2
    have hF₁ := card_filter_endIndex_ge p hp5 (2 * k + 1) X hcomplete hdist (bcAB p _ x₁)
      (bc_nonsing p _ x₁ hn1) (hX' x₁ hn1 hc1) (by omega) ω₁ 0 p hb₁ (by simpa using hω₁) (by norm_num; omega)
    have hF₂ := card_filter_endIndex_ge p hp5 (2 * k + 1) X hcomplete hdist (bcAB p _ x₂)
      (bc_nonsing p _ x₂ hn2) (hX' x₂ hn2 hc2) (by omega) ω₂ 1 ((p + 1) / 4) hb₂ (by simpa using hω₂) (by omega)
    have hne : endIndex (bcAB p (2 * k + 1) x₁) ≠ endIndex (bcAB p (2 * k + 1) x₂) := by
      intro h
      rw [h] at hi₁
      have e1 : ((endIndex (bcAB p (2 * k + 1) x₂) : ℕ) : ℤ) ^ 2 * (4 * p) = 4 * (p : ℤ) ^ (2 * k + 1) := hi₁
      have e2 : ((endIndex (bcAB p (2 * k + 1) x₂) : ℕ) : ℤ) ^ 2 * p = 4 * (p : ℤ) ^ (2 * k + 1) := hi₂
      linarith only [e1, e2, hpow]
    have hdisj := disjoint_filter_ne X endIndex _ _ hne
    have hm4 : 4 * (((p + 1) / 4 : ℤ)) - 1 ^ 2 = p := by omega
    rw [hm4] at hF₂
    have hm0 : 4 * (p : ℤ) - 0 ^ 2 = 4 * p := by ring
    rw [hm0] at hF₁
    have hk := key _ (Finset.union_subset (Finset.filter_subset _ X) (Finset.filter_subset _ X)
      : X.filter (fun z => endIndex z = endIndex (bcAB p (2 * k + 1) x₁)) ∪
        X.filter (fun z => endIndex z = endIndex (bcAB p (2 * k + 1) x₂)) ⊆ X)
    rw [Finset.card_union_of_disjoint hdisj] at hk
    refine le_trans ?_ hk
    have hq : (0 : ℚ) ≤ ((p : ℚ) ^ (2 * k + 1) - 1) / 2 := by
      have : (1 : ℚ) ≤ (p : ℚ) ^ (2 * k + 1) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p))
      linarith
    apply mul_le_mul_of_nonneg_left _ hq
    push_cast
    have := (Nat.cast_le (α := ℚ)).2 (Nat.add_le_add hF₁ hF₂)
    push_cast at this
    exact this
  · rw [ite_eq_right hp4]
    obtain ⟨x₀, hx₀, h0₀⟩ := exists_traceFrob_zero_zmod p hp5
    have := hell x₀ hx₀
    obtain ⟨ω, hb, hω, hi⟩ := exists_endBasis_sqrt p hp5 (2 * k + 1) ⟨k, rfl⟩ x₀ hx₀ h0₀ (Or.inl (by
      rcases (Fact.out : p.Prime).eq_two_or_odd with h | h <;> omega))
    have hF := card_filter_endIndex_ge p hp5 (2 * k + 1) X hcomplete hdist (bcAB p _ x₀)
      (bc_nonsing p _ x₀ hx₀) (hX' x₀ hx₀ h0₀) (by omega) ω 0 p hb (by simpa using hω) (by norm_num; omega)
    have hm0 : 4 * (p : ℤ) - 0 ^ 2 = 4 * p := by ring
    rw [hm0] at hF
    have hk := key _ (Finset.filter_subset (fun z => endIndex z = endIndex (bcAB p (2 * k + 1) x₀)) X)
    refine le_trans ?_ hk
    have hq : (0 : ℚ) ≤ ((p : ℚ) ^ (2 * k + 1) - 1) / 2 := by
      have : (1 : ℚ) ≤ (p : ℚ) ^ (2 * k + 1) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p))
      linarith
    rw [add_zero]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hF) hq
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.Supersingular
section
section
namespace RamanujanPetersson
theorem even_of_sq_eq_pow (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (t : ℤ) (ht : t ^ 2 = (p : ℤ) ^ n) :
    Even n := by
  have hN : t.natAbs ^ 2 = p ^ n := by
    have := congrArg Int.natAbs ht
    rwa [Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast] at this
  have h := congrArg (multiplicity p) hN
  rw [Nat.multiplicity_pow t.natAbs 2, Nat.multiplicity_prime_pow] at h
  exact ⟨multiplicity p t.natAbs, by omega⟩
theorem traceCount_zero_ge (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n) :
    ((p : ℚ) ^ n - 1) / 2 * hurwitzP p (4 * (p : ℤ) ^ n) ≤ (traceCount (GaloisField p n) 0 : ℚ) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
  · rw [← two_mul]
    exact traceCount_zero_ge_even p hp5 m (by omega)
  · exact traceCount_zero_ge_odd p hp5 n hodd
theorem traceCount_ge_of_sq_eq (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ)
    (hn : 1 ≤ n) (t : ℤ) (ht : t ^ 2 = (p : ℤ) ^ n) :
    ((p : ℚ) ^ n - 1) / 2 * hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) ≤
      (traceCount (GaloisField p n) t : ℚ) := by
  obtain ⟨m, rfl⟩ := even_of_sq_eq_pow p n t ht
  rw [← two_mul] at ht ⊢
  exact traceCount_ge_of_sq_eq_even p hp5 m (by omega) t ht
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.Assembly
section
section
namespace RamanujanPetersson
theorem hurwitzP_le_traceCount (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n)
    (t : ℤ) :
    ((p : ℚ) ^ n - 1) / 2 * hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) ≤
      (traceCount (GaloisField p n) t : ℚ) := by
  by_cases hlt : 4 * (p : ℤ) ^ n < t ^ 2
  · rw [hurwitzP_of_neg p Fact.out _ (by omega)]
    simp
  push Not at hlt
  by_cases hpt : (p : ℤ) ∣ t
  · by_cases h0 : t = 0
    · subst h0
      have := traceCount_zero_ge p hp5 n hn
      simpa using this
    by_cases h1 : t ^ 2 = (p : ℤ) ^ n
    · exact traceCount_ge_of_sq_eq p hp5 n hn t h1
    by_cases h2 : t ^ 2 = 4 * (p : ℤ) ^ n
    · have := traceCount_ge_of_sq_eq_four_mul p hp5 n hn t h2
      rwa [show 4 * (p : ℤ) ^ n - t ^ 2 = 0 by omega]
    rw [hurwitzP_eq_zero_of_dvd p Fact.out hp5 n hn t hpt hlt h0 h1 h2]
    simp
  · have hne : t ^ 2 ≠ 4 * (p : ℤ) ^ n := by
      intro h
      apply hpt
      have : (p : ℤ) ∣ t ^ 2 := by
        rw [h]; exact Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
      exact Int.Prime.dvd_pow' (p := p) Fact.out this
    have hlt' : t ^ 2 < 4 * (p : ℤ) ^ n := lt_of_le_of_ne hlt hne
    have hnd : ¬ (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 := by
      intro hd
      apply hpt
      have h1 : (p : ℤ) ∣ 4 * (p : ℤ) ^ n - t ^ 2 := (dvd_pow_self (p : ℤ) (by norm_num)).trans hd
      have h2 : (p : ℤ) ∣ 4 * (p : ℤ) ^ n := Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
      have : (p : ℤ) ∣ t ^ 2 := by
        have := dvd_sub h2 h1
        simpa using this
      exact Int.Prime.dvd_pow' (p := p) Fact.out this
    have := traceCount_ge_ordinary p hp5 n hn t hpt hlt'
    unfold hurwitzP
    rwa [ite_eq_right hnd, sub_zero]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring
section
section
namespace RamanujanPetersson
open Finset
theorem traceCount_eq_hurwitzP (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n)
    (t : ℤ) :
    (traceCount (GaloisField p n) t : ℚ) =
      ((p : ℚ) ^ n - 1) / 2 * hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) := by
  classical
  have hp : p.Prime := Fact.out
  have hn0 : n ≠ 0 := by omega
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [Fintype.card_eq_nat_card]; exact GaloisField.card p n hn0
  have h2 : (2 : GaloisField p n) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff (GaloisField p n) p 2).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this; omega
  have h3 : (3 : GaloisField p n) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff (GaloisField p n) p 3).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this; omega
  by_cases ht : t ∈ Icc (-(2 * (p : ℤ) ^ n)) (2 * (p : ℤ) ^ n)
  · have hle : ∀ s ∈ Icc (-(2 * (p : ℤ) ^ n)) (2 * (p : ℤ) ^ n),
        ((p : ℚ) ^ n - 1) / 2 * hurwitzP p (4 * (p : ℤ) ^ n - s ^ 2) ≤
          (traceCount (GaloisField p n) s : ℚ) :=
      fun s _ => hurwitzP_le_traceCount p hp5 n hn s
    have hsum : ∑ s ∈ Icc (-(2 * (p : ℤ) ^ n)) (2 * (p : ℤ) ^ n),
        ((p : ℚ) ^ n - 1) / 2 * hurwitzP p (4 * (p : ℤ) ^ n - s ^ 2) =
        ∑ s ∈ Icc (-(2 * (p : ℤ) ^ n)) (2 * (p : ℤ) ^ n),
          (traceCount (GaloisField p n) s : ℚ) := by
      rw [← Finset.mul_sum, sum_hurwitzP p hp hp5 n hn]
      have h := sum_traceCount (F := GaloisField p n) h2 h3
      simp only [hcard, Nat.cast_pow] at h
      have h' := congrArg (Int.cast : ℤ → ℚ) h
      push_cast at h'
      rw [h']; ring
    exact ((Finset.sum_eq_sum_iff_of_le hle).1 hsum t ht).symm
  · have hq : (1 : ℤ) ≤ (p : ℤ) ^ n := one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
    have hlt : 2 * (p : ℤ) ^ n < |t| := by
      simp only [mem_Icc, not_and_or, not_le] at ht
      rcases ht with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have h0 : traceCount (GaloisField p n) t = 0 := by
      unfold traceCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro x - ⟨-, hx⟩
      have := abs_traceFrob_le (shortW x.1 x.2)
      rw [hx, hcard] at this
      push_cast at this
      linarith
    rw [h0, hurwitzP_of_neg p hp _ (by nlinarith [abs_mul_abs_self t, abs_nonneg t])]
    simp
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ModularSide
section
section
namespace RamanujanPetersson
theorem ellSum_symTrace_ten (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n)
    (α β : ℂ) (hs : α + β = tau p) (hprod : α * β = (p : ℂ) ^ 11) :
    (ellSum (GaloisField p n) (fun W => symTrace 10 (traceFrob W) (p ^ n)) : ℂ) =
      -(variableChangeCard (p ^ n) : ℂ) * (α ^ n + β ^ n + 1) := by
  have hn0 : n ≠ 0 := by omega
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [Fintype.card_eq_nat_card]; exact GaloisField.card p n hn0
  have hchar : ringChar (GaloisField p n) = p := ringChar.eq (GaloisField p n) p
  have h2 : (2 : GaloisField p n) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff (GaloisField p n) p 2).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this; omega
  have h3 : (3 : GaloisField p n) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff (GaloisField p n) p 3).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this; omega
  have key := sum_symTrace_hurwitzP p hp.out hp5 n hn α β hs hprod
  have e : (ellSum (GaloisField p n) (fun W => (symTrace 10 (traceFrob W) (p ^ n) : ℂ))) =
      ((ellSum (GaloisField p n) (fun W => symTrace 10 (traceFrob W) (p ^ n)) : ℤ) : ℂ) := by
    simp [ellSum, Int.cast_sum]
  have e2 := shortSum_eq_sum_traceCount (F := GaloisField p n) (fun a => symTrace 10 a (p ^ n))
  rw [e, ellSum_eq_shortSum h2 h3 (fun a => symTrace 10 a (p ^ n))]
  rw [e2, hcard]
  have hq : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp.out.pos
  have hC : ∀ t : ℤ, (traceCount (GaloisField p n) t : ℂ) =
      (((p : ℂ) ^ n - 1) / 2) * (hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) : ℂ) := by
    intro t
    have := traceCount_eq_hurwitzP p hp5 n hn t
    have h' := congrArg (fun x : ℚ => (x : ℂ)) this
    push_cast at h' ⊢
    exact h'
  push_cast
  simp_rw [hC]
  have : ∀ t ∈ Finset.Icc (-(2 * (p : ℤ) ^ n)) (2 * (p : ℤ) ^ n),
      ((p : ℂ) ^ n - 1) / 2 * (hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) : ℂ) *
        (symTrace 10 t (p ^ n) : ℂ) = ((p : ℂ) ^ n - 1) / 2 *
        ((symTrace 10 t (p ^ n) : ℂ) * (hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) : ℂ)) :=
    fun t _ => by ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
  have key' := key
  rw [key']
  simp only [variableChangeCard]
  push_cast [Nat.cast_sub hq]
  ring
end RamanujanPetersson
end
end
