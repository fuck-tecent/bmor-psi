import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.D04
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.M12

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- RamanujanPetersson.Modular.Deuring.Lower.Volcano.Lines
section
noncomputable section
namespace RamanujanPetersson
open TauCeti TauCeti.Isogeny Waterhouse
variable {p : ℕ} [Fact p.Prime] {n : ℕ} [DecidableEq (AlgebraicClosure (GaloisField p n))]
  [ExpChar (GaloisField p n) p]
def UpCond (x : GaloisField p n × GaloisField p n) (ℓ : ℕ) : Prop :=
  ((ℓ * endIndex x : ℕ) : ℤ) ^ 2 ∣ 4 * (Nat.card (GaloisField p n) : ℤ) - traceFrob (shortW x.1 x.2) ^ 2 ∧
    IsDiscMod ((4 * (Nat.card (GaloisField p n) : ℤ) - traceFrob (shortW x.1 x.2) ^ 2) /
      ((ℓ * endIndex x : ℕ) : ℤ) ^ 2)
theorem exists_endStable_line (hp5 : 5 ≤ p) (hn : 1 ≤ n) (x : GaloisField p n × GaloisField p n) [(shortW x.1 x.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (hup : UpCond x ℓ) :
    ∃ G : AddSubgroup (GeomPt (shortW x.1 x.2)), Nat.card G = ℓ ∧ EndStable x G := by
  have hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 := nonsing_of_isElliptic x
  obtain ⟨ω, s, m, huniq, hω, hdisc⟩ := exists_basis_endF p hp5 n hn x hx hW
  have hb : Function.Bijective (coordMap ω) := by
    refine ⟨fun a b hab => ?_, fun z => ?_⟩
    · exact (huniq (coordMap ω a)).unique (y₁ := a) (y₂ := b) rfl hab
    · obtain ⟨uv, h, -⟩ := huniq z
      exact ⟨uv, h.symm⟩
  have hpt : ¬ (p : ℤ) ∣ traceFrob (shortW x.1 x.2) := by
    rw [traceFrob_eq_frobeniusTrace]
    exact (WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace p _).1 hW
  obtain ⟨hpos, -, -⟩ := endIndex_spec p hp5 n hn x hx hpt
  have hcard : Nat.card (GaloisField p n) = p ^ n := GaloisField.card p n (by omega)
  obtain ⟨h1, h2⟩ := hup
  rw [hcard] at h1 h2
  push_cast at h1 h2
  obtain ⟨D, hD, hDmod⟩ := Up.disc_of_upcond ℓ (endIndex x) hℓ.pos hpos s m _ hdisc h1 h2
  obtain ⟨r, ⟨c, hc⟩, ⟨d, hd⟩⟩ := Up.exists_root_of_disc ℓ hℓ s m D hD hDmod
  exact Up.exists_stable_line_core hp5 x hW ℓ hℓ hℓp ω hb s m r c d hω hc hd
theorem endIndex_eq_mul_of_endStable (hp5 : 5 ≤ p) (hn : 1 ≤ n) (x y : GaloisField p n × GaloisField p n)
    [(shortW x.1 x.2).IsElliptic] [(shortW y.1 y.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (hup : UpCond x ℓ)
    (φ : Isogeny (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine) (hφ : φ.degree = ℓ)
    (hker : Nat.card (geomKer φ) = ℓ) (hstab : EndStable x (geomKer φ)) :
    endIndex y = ℓ * endIndex x := by
  have hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 := nonsing_of_isElliptic x
  have hy : 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0 := nonsing_of_isElliptic y
  have hdiv := endIndex_dvd_of_stable p hp5 n hn x y hx hy hW φ ℓ hℓ hℓp hφ hstab
  obtain ⟨ω, s, m, huniq, hω, hdisc⟩ := exists_basis_endF p hp5 n hn x hx hW
  have hb : Function.Bijective (coordMap ω) := by
    refine ⟨fun a b hab => ?_, fun z => ?_⟩
    · exact (huniq (coordMap ω a)).unique (y₁ := a) (y₂ := b) rfl hab
    · obtain ⟨uv, h, -⟩ := huniq z
      exact ⟨uv, h.symm⟩
  have hpt : ¬ (p : ℤ) ∣ traceFrob (shortW x.1 x.2) := by
    rw [traceFrob_eq_frobeniusTrace]
    exact (WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace p _).1 hW
  obtain ⟨hpos, -, -⟩ := endIndex_spec p hp5 n hn x hx hpt
  have hcard : Nat.card (GaloisField p n) = p ^ n := GaloisField.card p n (by omega)
  obtain ⟨h1, h2⟩ := hup
  rw [hcard] at h1 h2
  push_cast at h1 h2
  obtain ⟨D, hD, hDmod⟩ := Up.disc_of_upcond ℓ (endIndex x) hℓ.pos hpos s m _ hdisc h1 h2
  obtain ⟨r, ⟨c, hc⟩, ⟨d, hd⟩⟩ := Up.exists_root_of_disc ℓ hℓ s m D hD hDmod
  exact endIndex_eq_mul_core hp5 hn x y hW ℓ hℓ hℓp φ hφ hker hstab hdiv ω hb s m r c d hω hdisc hc hd
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.Volcano.Unstable
section
noncomputable section
namespace RamanujanPetersson
open TauCeti TauCeti.Isogeny Waterhouse
open scoped WeierstrassCurve
variable {p : ℕ} [Fact p.Prime] {n : ℕ} [DecidableEq (AlgebraicClosure (GaloisField p n))]
  [ExpChar (GaloisField p n) p]
theorem exists_unstable_line (hp5 : 5 ≤ p) (hn : 1 ≤ n) (x : GaloisField p n × GaloisField p n)
    (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0) [(shortW x.1 x.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (hdvd : ℓ ∣ endIndex x) :
    ∃ G : AddSubgroup (GeomPt (shortW x.1 x.2)), Nat.card G = ℓ ∧
      (∀ P ∈ G, act (Isogeny.Hom.ofIsogeny
        (Isogeny.frobeniusIsogeny (shortW x.1 x.2).toAffine)) P ∈ G) ∧ ¬ EndStable x G := by
  classical
  have hcop : ℓ.Coprime p := (Nat.coprime_primes hℓ Fact.out).2 hℓp
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨P, hP, hgen⟩ := exists_generator_torsion hp5 (shortW x.1 x.2) hW ℓ hℓ.pos hcop
  obtain ⟨a, c, s, m, ω0, hb, hω0, hπ0, hc⟩ := exists_endData p hp5 n hn x hx hW
  set εx := OrdinaryEnd.ringEquiv hW with hεx
  set α0 : EndF x := εx ω0 with hα0def
  have hα0 : εx.symm α0 = ω0 := by simp [hα0def]
  have hℓc : (ℓ : ℤ) ∣ c := by
    have : ℓ ∣ c.natAbs := hc ▸ hdvd
    exact Int.natCast_dvd.2 this
  let S : Set (GeomPt (shortW x.1 x.2)) := {Q | (ℓ : ℤ) • Q = 0}
  have hΩ : (((ℓ : ℤ)) : AlgebraicClosure (GaloisField p n)) ≠ 0 := by
    intro h
    have : CharP (GaloisField p n) p :=
      (TauCeti.CompatE.expChar_prime_iff _ (Fact.out : p.Prime)).1 ‹_›
    have : CharP (AlgebraicClosure (GaloisField p n)) p :=
      charP_of_injective_algebraMap (algebraMap (GaloisField p n) _).injective p
    have h' : ((ℓ : ℕ) : AlgebraicClosure (GaloisField p n)) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (AlgebraicClosure (GaloisField p n)) p] at h'
    exact hℓp ((Nat.prime_dvd_prime_iff_eq Fact.out hℓ).1 h').symm
  have hScard : Nat.card S = ℓ ^ 2 := by
    have h := WeierstrassCurve.Affine.natCard_setOf_zsmul_eq_zero
      ((shortW x.1 x.2)⁄(AlgebraicClosure (GaloisField p n))).toAffine (n := (ℓ : ℤ)) hΩ
    rw [Int.natAbs_natCast] at h
    exact h
  have hSle : ∀ H : AddSubgroup (GeomPt (shortW x.1 x.2)), Finite H →
      (∀ Q ∈ S, Q ∈ H) → ℓ ^ 2 ≤ Nat.card H := by
    intro H hH hSH
    rw [← hScard]
    have := hH
    exact Nat.card_le_card_of_injective (fun Q : S => (⟨Q.1, hSH Q.1 Q.2⟩ : H))
      (fun Q Q' h => by
        have h' := congrArg Subtype.val h
        exact Subtype.ext h')
  have hα : ∀ α : EndF x, ∃ u v : ℤ, α = u • Hom.id (shortW x.1 x.2).toAffine + v • α0 := by
    intro α
    obtain ⟨⟨u, v⟩, hz⟩ := hb.2 (εx.symm α)
    refine ⟨u, v, ?_⟩
    have hid : εx.symm (Hom.id (shortW x.1 x.2).toAffine) = 1 := by
      rw [← Hom.one_def]; exact map_one _
    apply εx.symm.injective
    rw [map_add, map_zsmul, map_zsmul, hid, hα0, ← hz]
    simp [coordMap]
  have hSgen : ∀ Q ∈ S, ∃ α : EndF x, act α P = Q := by
    intro Q hQ
    have hQ' : ℓ • Q = 0 := by rw [← natCast_zsmul]; exact hQ
    obtain ⟨α, hα'⟩ := hgen Q hQ'
    exact ⟨α, by rw [act, Hom.pointMapHom_apply]; exact hα'⟩
  have hP0 : P ≠ 0 := by
    intro h0
    have := hSle ⊥ inferInstance (fun Q hQ => by
      obtain ⟨α, hα'⟩ := hSgen Q hQ
      rw [← hα', h0]
      simp)
    have h1 : Nat.card (⊥ : AddSubgroup (GeomPt (shortW x.1 x.2))) = 1 := by simp
    rw [h1] at this
    have : 1 < ℓ ^ 2 := by nlinarith [hℓ.two_le]
    omega
  have hord : addOrderOf P = ℓ := addOrderOf_eq_prime hP hP0
  set G : AddSubgroup (GeomPt (shortW x.1 x.2)) := AddSubgroup.zmultiples P with hG
  have hGcard : Nat.card G = ℓ := by
    rw [hG, Nat.card_zmultiples, hord]
  have hGfin : Finite G := Nat.finite_of_card_ne_zero (by rw [hGcard]; exact hℓ.ne_zero)
  refine ⟨G, hGcard, ?_, ?_⟩
  · have hfrob : Isogeny.Hom.ofIsogeny (Isogeny.frobeniusIsogeny (shortW x.1 x.2).toAffine) =
        a • Hom.id (shortW x.1 x.2).toAffine + c • α0 := by
      have hid : εx.symm (Hom.id (shortW x.1 x.2).toAffine) = 1 := by
        rw [← Hom.one_def]; exact map_one _
      apply εx.symm.injective
      change εx.symm (frobEnd x) = _
      rw [hπ0, map_add, map_zsmul, map_zsmul, hid, hα0]
      simp
    have hfP : act (Isogeny.Hom.ofIsogeny
        (Isogeny.frobeniusIsogeny (shortW x.1 x.2).toAffine)) P = a • P := by
      rw [hfrob, act_add, act_zsmul, act_zsmul, act_id]
      obtain ⟨c1, hc1⟩ := hℓc
      have : c • act α0 P = 0 := by
        rw [hc1, mul_comm, mul_smul]
        have : (ℓ : ℤ) • act α0 P = 0 := by
          have h := (map_nsmul (act α0) ℓ P).symm
          rw [hP, map_zero] at h
          simpa using h
        rw [this, zsmul_zero]
      rw [this, add_zero]
    intro Q hQ
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hQ
    rw [map_zsmul, hfP, smul_comm]
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples P) _) _
  · intro hst
    have := hSle G hGfin (fun Q hQ => by
      obtain ⟨α, hα'⟩ := hSgen Q hQ
      obtain ⟨u, v, hαuv⟩ := hα α
      rw [← hα', hαuv, act_add, act_zsmul, act_zsmul, act_id]
      refine AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples P) _)
        (AddSubgroup.zsmul_mem _ (hst α0 P (AddSubgroup.mem_zmultiples P)) _))
    rw [hGcard] at this
    nlinarith [hℓ.two_le]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.Volcano.Ops
section
noncomputable section
namespace RamanujanPetersson
open TauCeti TauCeti.Isogeny Waterhouse
variable {p : ℕ} [Fact p.Prime] {n : ℕ} [DecidableEq (AlgebraicClosure (GaloisField p n))]
  [ExpChar (GaloisField p n) p]
omit [DecidableEq (AlgebraicClosure (GaloisField p n))] [ExpChar (GaloisField p n) p] in
theorem two_ne_zero_gf (hp5 : 5 ≤ p) : (2 : GaloisField p n) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : GaloisField p n) = 0 := by exact_mod_cast h
  have := (CharP.cast_eq_zero_iff (GaloisField p n) p 2).1 h2
  have := Nat.le_of_dvd (by norm_num) this
  omega
theorem exists_step_down (hp5 : 5 ≤ p) (hn : 1 ≤ n) (x : GaloisField p n × GaloisField p n)
    (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0) [(shortW x.1 x.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (hdvd : ℓ ∣ endIndex x) :
    ∃ y : GaloisField p n × GaloisField p n, 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0 ∧
      traceFrob (shortW y.1 y.2) = traceFrob (shortW x.1 x.2) ∧ ℓ * endIndex y = endIndex x := by
  have h2 := two_ne_zero_gf (n := n) hp5
  obtain ⟨G, hGcard, hGfrob, hns⟩ := exists_unstable_line hp5 hn x hx hW ℓ hℓ hℓp hdvd
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hGcard]; exact hℓ.ne_zero)
  have hcop : (Nat.card G).Coprime p := by
    rw [hGcard]; exact (Nat.coprime_primes hℓ Fact.out).2 hℓp
  obtain ⟨y, hy, φ, hker, hdeg⟩ := exists_quotient hp5 h2 x hx G inferInstance hcop hGfrob
  let := shortW_isElliptic (F := GaloisField p n) h2 y.1 y.2 hy
  refine ⟨y, hy, traceFrob_eq_of_isogeny x y φ, ?_⟩
  exact endIndex_eq_of_unstable p hp5 n hn x y hx hy hW φ ℓ hℓ hℓp (by rw [hdeg, hGcard])
    (by rw [hker]; exact hns)
theorem exists_step_up (hp5 : 5 ≤ p) (hn : 1 ≤ n) (x : GaloisField p n × GaloisField p n)
    (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0) [(shortW x.1 x.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (hup : UpCond x ℓ) :
    ∃ y : GaloisField p n × GaloisField p n, 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0 ∧
      traceFrob (shortW y.1 y.2) = traceFrob (shortW x.1 x.2) ∧ endIndex y = ℓ * endIndex x := by
  have h2 := two_ne_zero_gf (n := n) hp5
  obtain ⟨G, hGcard, hst⟩ := exists_endStable_line hp5 hn x hW ℓ hℓ hℓp hup
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hGcard]; exact hℓ.ne_zero)
  have hcop : (Nat.card G).Coprime p := by
    rw [hGcard]; exact (Nat.coprime_primes hℓ Fact.out).2 hℓp
  obtain ⟨y, hy, φ, hker, hdeg⟩ :=
    exists_quotient hp5 h2 x hx G inferInstance hcop (frob_mem_of_endStable x G hst)
  let := shortW_isElliptic (F := GaloisField p n) h2 y.1 y.2 hy
  refine ⟨y, hy, traceFrob_eq_of_isogeny x y φ, ?_⟩
  exact endIndex_eq_mul_of_endStable hp5 hn x y hW ℓ hℓ hℓp hup φ (by rw [hdeg, hGcard])
    (by rw [hker]; exact hGcard) (by rw [hker]; exact hst)
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.Volcano
section
noncomputable section
namespace RamanujanPetersson
theorem exists_endIndex_eq (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n)
    (x : GaloisField p n × GaloisField p n) (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0)
    (hpt : ¬ (p : ℤ) ∣ traceFrob (shortW x.1 x.2)) (f : ℕ) (hf : 0 < f)
    (hdvd : (f : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - traceFrob (shortW x.1 x.2) ^ 2)
    (hdisc : ((4 * (p : ℤ) ^ n - traceFrob (shortW x.1 x.2) ^ 2) / (f : ℤ) ^ 2) % 4 = 0 ∨
      ((4 * (p : ℤ) ^ n - traceFrob (shortW x.1 x.2) ^ 2) / (f : ℤ) ^ 2) % 4 = 3) :
    ∃ y : GaloisField p n × GaloisField p n, 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0 ∧
      traceFrob (shortW y.1 y.2) = traceFrob (shortW x.1 x.2) ∧ endIndex y = f := by
  classical
  set t := traceFrob (shortW x.1 x.2) with ht
  have : ExpChar (GaloisField p n) p := ExpChar.prime Fact.out
  have hcard : Nat.card (GaloisField p n) = p ^ n := GaloisField.card p n (by omega)
  have h2 : (2 : GaloisField p n) ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : GaloisField p n) = 0 := by exact_mod_cast h
    have := (CharP.cast_eq_zero_iff (GaloisField p n) p 2).1 h2
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hord : ∀ y : GaloisField p n × GaloisField p n, 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0 →
      traceFrob (shortW y.1 y.2) = t → ∃ _ : (shortW y.1 y.2).IsElliptic,
        (shortW y.1 y.2).IsOrdinary p := by
    intro y hy hty
    have := shortW_isElliptic (F := GaloisField p n) h2 y.1 y.2 hy
    refine ⟨this, ?_⟩
    rw [WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace, ← traceFrob_eq_frobeniusTrace, hty]
    exact hpt
  have hNp : ∀ ℓ : ℕ, ℓ.Prime → ∀ g : ℕ, ℓ ∣ g → (g : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 → ℓ ≠ p := by
    rintro ℓ hℓ g hg hgN rfl
    have h1 : (ℓ : ℤ) ∣ 4 * (ℓ : ℤ) ^ n - t ^ 2 :=
      (Dvd.dvd.pow (Int.natCast_dvd_natCast.2 hg) two_ne_zero).trans hgN
    have h3 : (ℓ : ℤ) ∣ 4 * (ℓ : ℤ) ^ n := Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
    have h4 : (ℓ : ℤ) ∣ t ^ 2 := by simpa using dvd_sub h3 h1
    exact hpt (Prime.dvd_of_dvd_pow (Nat.prime_iff_prime_int.1 hℓ) h4)
  have hdown : ∀ m : ℕ, ∀ y : GaloisField p n × GaloisField p n,
      4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0 → traceFrob (shortW y.1 y.2) = t → endIndex y = m →
      ∃ z : GaloisField p n × GaloisField p n, 4 * z.1 ^ 3 + 27 * z.2 ^ 2 ≠ 0 ∧
        traceFrob (shortW z.1 z.2) = t ∧ endIndex z = 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro y hy hty hm
      obtain ⟨hyE, hyO⟩ := hord y hy hty
      obtain ⟨hpos, hdv, -⟩ := endIndex_spec p hp5 n hn y hy (by rw [hty]; exact hpt)
      rw [hty] at hdv
      by_cases hm1 : m = 1
      · exact ⟨y, hy, hty, by rw [hm, hm1]⟩
      obtain ⟨ℓ, hℓ, hℓm⟩ := Nat.exists_prime_and_dvd hm1
      have hℓp : ℓ ≠ p := hNp ℓ hℓ m hℓm (by rw [← hm]; exact hdv)
      obtain ⟨z, hz, htz, hzi⟩ := exists_step_down hp5 hn y hy hyO ℓ hℓ hℓp (by rw [hm]; exact hℓm)
      have hlt : endIndex z < m := by
        have : ℓ * endIndex z = m := by rw [hzi, hm]
        have hz0 : 0 < endIndex z := by
          rcases Nat.eq_zero_or_pos (endIndex z) with h0 | h0
          · rw [h0, mul_zero] at this; omega
          · exact h0
        nlinarith [hℓ.two_le]
      exact ih _ hlt z hz (htz.trans hty) rfl
  have hup : ∀ g : ℕ, 0 < g → (g : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 →
      IsDiscMod ((4 * (p : ℤ) ^ n - t ^ 2) / (g : ℤ) ^ 2) →
      ∀ y : GaloisField p n × GaloisField p n, 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0 →
      traceFrob (shortW y.1 y.2) = t → endIndex y = 1 →
      ∃ z : GaloisField p n × GaloisField p n, 4 * z.1 ^ 3 + 27 * z.2 ^ 2 ≠ 0 ∧
        traceFrob (shortW z.1 z.2) = t ∧ endIndex z = g := by
    intro g
    induction g using Nat.strong_induction_on with
    | _ g ih =>
      intro hgpos hgd hgD y hy hty hy1
      by_cases hg1 : g = 1
      · exact ⟨y, hy, hty, by rw [hy1, hg1]⟩
      obtain ⟨ℓ, hℓ, hℓg⟩ := Nat.exists_prime_and_dvd hg1
      obtain ⟨h, rfl⟩ := hℓg
      have hgd0 := hgd
      have hgD0 := hgD
      have hℓp : ℓ ≠ p := hNp ℓ hℓ (ℓ * h) (dvd_mul_right _ _) hgd
      have hh0 : 0 < h := Nat.pos_of_ne_zero (by rintro rfl; simp at hgpos)
      have hhd : (h : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 :=
        (Dvd.intro_left _ (by push_cast; ring : (ℓ : ℤ) ^ 2 * (h : ℤ) ^ 2 = ((ℓ * h : ℕ) : ℤ) ^ 2)).trans hgd
      obtain ⟨k, hk⟩ := hgd
      have hk' : (4 * (p : ℤ) ^ n - t ^ 2) = (h : ℤ) ^ 2 * ((ℓ : ℤ) ^ 2 * k) := by
        rw [hk]; push_cast; ring
      have hℓ0 : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
      have hh0' : (h : ℤ) ≠ 0 := by exact_mod_cast hh0.ne'
      have hq1 : (4 * (p : ℤ) ^ n - t ^ 2) / ((ℓ * h : ℕ) : ℤ) ^ 2 = k := by
        rw [hk]; push_cast
        exact Int.mul_ediv_cancel_left _ (pow_ne_zero 2 (mul_ne_zero hℓ0 hh0'))
      have hq2 : (4 * (p : ℤ) ^ n - t ^ 2) / (h : ℤ) ^ 2 = (ℓ : ℤ) ^ 2 * k := by
        rw [hk']; exact Int.mul_ediv_cancel_left _ (pow_ne_zero 2 hh0')
      have hhD : IsDiscMod ((4 * (p : ℤ) ^ n - t ^ 2) / (h : ℤ) ^ 2) := by
        rw [hq2, mul_comm]
        rw [hk, ← hk] at hgD0
        rw [hq1] at hgD
        exact isDiscMod_mul_sq _ hgD
      obtain ⟨z, hz, htz, hzi⟩ := ih h (by nlinarith [hℓ.two_le]) hh0 ⟨_, hk'⟩ hhD y hy hty hy1
      obtain ⟨hzE, hzO⟩ := hord z hz htz
      obtain ⟨w, hw, htw, hwi⟩ := exists_step_up hp5 hn z hz hzO ℓ hℓ hℓp (by
        unfold UpCond
        rw [hzi, htz, hcard]
        push_cast
        exact ⟨hgd0, hgD0⟩)
      exact ⟨w, hw, htw.trans htz, by rw [hwi, hzi]⟩
  obtain ⟨z, hz, htz, hz1⟩ := hdown _ x hx rfl rfl
  exact hup f hf hdvd hdisc z hz htz hz1
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.FreeAction.RepsAux
section
noncomputable section
namespace RamanujanPetersson
open TauCeti.Isogeny
theorem disc_neg_of_not_int {F : Type*} [Field F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (s m : ℤ) (u : Hom W W) (hu : u * u = s • u - m • (1 : Hom W W))
    (hnot : u ∉ Set.range (Int.cast : ℤ → Hom W W)) : s ^ 2 - 4 * m < 0 := by
  have hsat : ∀ (N : ℤ) (z : ℤ), N ≠ 0 → N • u = (z : Hom W W) → False := by
    intro N z hN h
    exact hnot (Hom.mem_range_of_zsmul_mem_range (ι := Int.castRingHom (Hom W W))
      Int.cast_injective hN ⟨z, by simpa using h.symm⟩)
  set t := QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) u 1 with ht
  set d : ℤ := (u.degree : ℤ) with hd
  have h1 := Hom.mul_self_eq_polar_smul_sub_degree u
  have h2 : s • u - m • (1 : Hom W W) = t • u - d • 1 := hu.symm.trans h1
  have hst : s = t := by
    by_contra hne
    have h3 := sub_eq_sub_iff_sub_eq_sub.1 h2
    rw [← sub_smul, ← sub_smul, zsmul_one] at h3
    exact hsat (s - t) (m - d) (sub_ne_zero.2 hne) (by simpa using h3)
  rw [hst] at h2
  have hmd : m = d := by
    have h3 : m • (1 : Hom W W) = d • 1 := sub_right_inj.1 h2
    exact (smul_left_injective ℤ (one_ne_zero : (1 : Hom W W) ≠ 0)) h3
  rw [hst, hmd]
  set U : Hom W W := 2 • u - t • 1 with hU
  have hdual : U.dual = -U := Hom.dual_two_nsmul_sub_polar_smul_one u
  have hUU := Hom.mul_self_eq_neg_degree_of_dual_eq_neg hdual
  have hUU' : U * U = (t ^ 2 - 4 * d) • (1 : Hom W W) := by
    have e : U * U = 4 • (u * u) - (4 * t) • u + (t * t) • (1 : Hom W W) := by
      simp only [hU, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    rw [e, h1]
    module
  have hU0 : U ≠ 0 := by
    intro h0
    refine hsat 2 t two_ne_zero ?_
    have h5 : (2 • u : Hom W W) = t • 1 := sub_eq_zero.1 h0
    simpa using h5
  have hdeg : 0 < (U.degree : ℤ) := by
    have := (Hom.degree_eq_zero_iff U).not.2 hU0
    omega
  have h6 : (t ^ 2 - 4 * d) • (1 : Hom W W) = (-(U.degree : ℤ)) • (1 : Hom W W) := by
    rw [← hUU', hUU]; simp
  have := (smul_left_injective ℤ (one_ne_zero : (1 : Hom W W) ≠ 0)) h6
  omega
variable {F : Type*} [Field F] [Finite F] {p : ℕ} [ExpChar F p]
theorem qord_ordinaryEnd (W : WeierstrassCurve F) [W.IsElliptic] (hW : W.IsOrdinary p) :
    Nonempty (QOrd (TauCeti.OrdinaryEnd hW)) := by
  set e := TauCeti.OrdinaryEnd.ringEquiv hW with he
  let eℤ : TauCeti.OrdinaryEnd hW ≃ₗ[ℤ] Hom W.toAffine W.toAffine := e.toAddEquiv.toIntLinearEquiv
  have : Module.Finite ℤ (Hom W.toAffine W.toAffine) :=
    WeierstrassCurve.module_finite_hom_of_isOrdinary hW
  have : Module.Finite ℤ (TauCeti.OrdinaryEnd hW) := Module.Finite.equiv eℤ.symm
  have hrange : ∀ r : TauCeti.OrdinaryEnd hW,
      e r ∈ Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine) ↔
        r ∈ Set.range (Int.cast : ℤ → TauCeti.OrdinaryEnd hW) := by
    intro r
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, e.injective (by rw [map_intCast, hk])⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, (map_intCast e k).symm⟩
  refine exists_qord (TauCeti.OrdinaryEnd hW) (by
    rw [eℤ.finrank_eq]; exact WeierstrassCurve.finrank_hom_of_isOrdinary hW) ?_ ?_
  · intro n r hn h
    have : n • e r ∈ Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine) := by
      have := (hrange (n • r)).2 h
      rwa [map_zsmul] at this
    exact (hrange r).1 (Hom.mem_range_of_zsmul_mem_range
      (ι := Int.castRingHom (Hom W.toAffine W.toAffine)) Int.cast_injective hn this)
  · intro s m u hu hnot
    refine disc_neg_of_not_int W.toAffine s m (e u) ?_ (fun h => hnot ((hrange u).1 h))
    have h1 := congrArg e hu
    simp only [map_pow, map_sub, map_mul, map_intCast] at h1
    simpa [sq, zsmul_eq_mul] using h1
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.FreeAction.Reps
section
noncomputable section
namespace RamanujanPetersson
open TauCeti
variable {F : Type*} [Field F] [Finite F] {p : ℕ} [Fact p.Prime] [ExpChar F p]
theorem exists_rep_coprime (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (c : ClassGroup (OrdinaryEnd hW)) :
    ∃ (𝔞 : Ideal (OrdinaryEnd hW))
      (h : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (OrdinaryEnd hW))
        (FractionRing (OrdinaryEnd hW)))),
      invClass 𝔞 h = c ∧ (Nat.card (OrdinaryEnd hW ⧸ 𝔞)).Coprime p := by
  obtain ⟨Q⟩ := qord_ordinaryEnd (shortW x.1 x.2) hW
  obtain ⟨I, hI, hcls, hcop⟩ := Q.exists_invt_coprime p (Fact.out : p.Prime).pos c
  exact ⟨I, hI.isUnit, hcls, hcop⟩
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.FreeAction
section
noncomputable section
namespace RamanujanPetersson
open Finset
theorem card_classGroup_le (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (_hn : 1 ≤ n)
    (x : GaloisField p n × GaloisField p n) (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0)
    [(shortW x.1 x.2).IsElliptic] (hW : (shortW x.1 x.2).IsOrdinary p)
    (X : Finset (GaloisField p n × GaloisField p n))
    (hcomplete : ∀ y : GaloisField p n × GaloisField p n, 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0 →
      traceFrob (shortW y.1 y.2) = traceFrob (shortW x.1 x.2) →
      ∃ z ∈ X, ∃ u : (GaloisField p n)ˣ, scaleAB u z = y)
    (hX : ∀ z ∈ X, 4 * z.1 ^ 3 + 27 * z.2 ^ 2 ≠ 0 ∧
      traceFrob (shortW z.1 z.2) = traceFrob (shortW x.1 x.2))
    (_hdist : ∀ z ∈ X, ∀ w ∈ X, ∀ u : (GaloisField p n)ˣ, scaleAB u z = w → z = w) :
    Nat.card (ClassGroup (TauCeti.OrdinaryEnd hW)) ≤ #{z ∈ X | endIndex z = endIndex x} := by
  classical
  have : ExpChar (GaloisField p n) p := ExpChar.prime Fact.out
  have hp2 : 2 < p := by omega
  have h2 : (2 : GaloisField p n) ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : GaloisField p n) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) ((CharP.cast_eq_zero_iff (GaloisField p n) p 2).1 h2)
    omega
  have h3 : (3 : GaloisField p n) ≠ 0 := by
    intro h
    have h2 : ((3 : ℕ) : GaloisField p n) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) ((CharP.cast_eq_zero_iff (GaloisField p n) p 3).1 h2)
    omega
  choose 𝔞 h𝔞 hcl hcop using fun c => exists_rep_coprime x hW c
  have hcard : ∀ c, Nat.card (torsionIdeal x hW (𝔞 c)) = Nat.card (TauCeti.OrdinaryEnd hW ⧸ 𝔞 c) :=
    fun c => card_torsionIdeal hp5 x hW (𝔞 c) (h𝔞 c) (hcop c)
  have hfin : ∀ c, Finite (torsionIdeal x hW (𝔞 c)) := fun c => by
    refine Nat.finite_of_card_ne_zero ?_
    rw [hcard c]
    intro h0
    have := hcop c
    rw [h0, Nat.coprime_zero_left] at this
    exact (Fact.out : p.Prime).one_lt.ne' this
  choose y hy φ hker using fun c =>
    exists_quotient hp5 h2 x hx (torsionIdeal x hW (𝔞 c)) (hfin c)
      (by rw [hcard c]; exact hcop c)
      (fun P hP => act_mem_torsionIdeal x hW (𝔞 c) _ hP)
  have hell : ∀ c, (shortW (y c).1 (y c).2).IsElliptic := fun c =>
    shortW_isElliptic h2 _ _ (hy c)
  have hrep : ∀ c, ∃ z ∈ X, ∃ u : (GaloisField p n)ˣ, scaleAB u z = y c := fun c =>
    hcomplete (y c) (hy c) (traceFrob_eq_of_isogeny x (y c) (φ c))
  choose z hzX u hu using hrep
  have hidx : ∀ c, endIndex (z c) = endIndex x := fun c =>
    (endIndex_eq_of_scaleAB (z c) (y c) (u c) (hu c) (hX _ (hzX c)).1).trans
      (endIndex_quotient hp5 x (y c) hW (𝔞 c) (h𝔞 c) (hcop c) (φ c) (hker c).1
        (by rw [(hker c).2, hcard c]; exact hcop c))
  let Φ : ClassGroup (TauCeti.OrdinaryEnd hW) →
      {w // w ∈ X.filter fun w => endIndex w = endIndex x} :=
    fun c => ⟨z c, Finset.mem_filter.2 ⟨hzX c, hidx c⟩⟩
  have hinj : Function.Injective Φ := by
    intro c₁ c₂ h
    have hz : z c₁ = z c₂ := congrArg Subtype.val h
    have hs : scaleAB (u c₂ * (u c₁)⁻¹) (y c₁) = y c₂ := by
      rw [← hu c₁, ← hu c₂, hz]
      simp only [scaleAB, Units.val_mul, Units.val_inv_eq_inv_val, Prod.mk.injEq]
      have h1 : ((u c₁ : GaloisField p n)) ≠ 0 := (u c₁).ne_zero
      constructor <;> field_simp
    obtain ⟨θ, hθ⟩ := exists_degree_one_of_scaleAB (y c₁) (y c₂) _ hs
    have := invClass_eq_of_iso hp5 h2 x (y c₁) (y c₂) hW (𝔞 c₁) (𝔞 c₂) (h𝔞 c₁) (h𝔞 c₂)
      (hcop c₁) (hcop c₂) (φ c₁) (φ c₂) (hker c₁).1 (hker c₂).1
      ((hker c₁).2.trans (hcard c₁)) ((hker c₂).2.trans (hcard c₂)) θ hθ
    rw [hcl c₁, hcl c₂] at this
    exact this
  calc Nat.card (ClassGroup (TauCeti.OrdinaryEnd hW))
      ≤ Nat.card {w // w ∈ X.filter fun w => endIndex w = endIndex x} :=
        Nat.card_le_card_of_injective Φ hinj
    _ = #{z ∈ X | endIndex z = endIndex x} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.ClassGroup.Forms
section
noncomputable section
namespace RamanujanPetersson
theorem card_classGroup_eq_primFormCount (O : Type*) [CommRing O] [IsDomain O] (ω : O)
    (s m : ℤ) (hbasis : ∀ z : O, ∃! uv : ℤ × ℤ, z = (uv.1 : O) + (uv.2 : O) * ω)
    (hω : ω ^ 2 = (s : O) * ω - (m : O)) (hd : s ^ 2 - 4 * m < 0) :
    Nat.card (ClassGroup O) = primFormCount (4 * m - s ^ 2) := by
  let Q : QOrd O := ⟨ω, s, m, hbasis, hω, hd⟩
  have h1 := Q.card_classGroup_eq_redPrim
  rw [h1]
  unfold QOrd.redPrim primFormCount redForms_hz
  rw [Finset.filter_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter, and_assoc]
  exact Iff.rfl
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Bridge.EndIndexScale
section
noncomputable section
namespace RamanujanPetersson
open TauCeti.Isogeny
def endConj {F : Type*} [Field F] [Finite F] {W₁ W₂ : WeierstrassCurve.Affine F}
    [W₁.IsElliptic] [W₂.IsElliptic] (φ : Hom W₁ W₂) (ψ : Hom W₂ W₁)
    (h1 : ψ.comp φ = Hom.id W₁) (h2 : φ.comp ψ = Hom.id W₂) : Hom W₁ W₁ ≃+* Hom W₂ W₂ where
  toFun f := φ.comp (f.comp ψ)
  invFun g := ψ.comp (g.comp φ)
  left_inv f := by
    simp only [Hom.comp_assoc]
    rw [← Hom.comp_assoc ψ, h1, Hom.id_comp, Hom.comp_id]
  right_inv g := by
    simp only [Hom.comp_assoc]
    rw [← Hom.comp_assoc φ, h2, Hom.id_comp, Hom.comp_id]
  map_mul' f g := by
    rw [Hom.mul_def, Hom.mul_def]
    simp only [Hom.comp_assoc]
    rw [← Hom.comp_assoc ψ φ, h1, Hom.id_comp]
  map_add' f g := by
    rw [Hom.add_comp, Hom.comp_add]
theorem endConj_apply {F : Type*} [Field F] [Finite F] {W₁ W₂ : WeierstrassCurve.Affine F}
    [W₁.IsElliptic] [W₂.IsElliptic] (φ : Hom W₁ W₂) (ψ : Hom W₂ W₁)
    (h1 : ψ.comp φ = Hom.id W₁) (h2 : φ.comp ψ = Hom.id W₂) (f : Hom W₁ W₁) :
    endConj φ ψ h1 h2 f = φ.comp (f.comp ψ) := rfl
theorem endConj_frobenius {F : Type*} [Field F] [Finite F] {W₁ W₂ : WeierstrassCurve.Affine F}
    [W₁.IsElliptic] [W₂.IsElliptic] (φ : Hom W₁ W₂) (ψ : Hom W₂ W₁)
    (h1 : ψ.comp φ = Hom.id W₁) (h2 : φ.comp ψ = Hom.id W₂) :
    endConj φ ψ h1 h2 (Hom.ofIsogeny (frobeniusIsogeny W₁)) =
      Hom.ofIsogeny (frobeniusIsogeny W₂) := by
  rw [endConj_apply, ← Hom.comp_assoc, ← Hom.frobenius_comp, Hom.comp_assoc, h2, Hom.comp_id]
theorem endIndex_scaleAB {F : Type*} [Field F] [Finite F] (h2 : (2 : F) ≠ 0)
    (u : Fˣ) (x : F × F) (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0) :
    endIndex (scaleAB u x) = endIndex x := by
  classical
  have := Fintype.ofFinite F
  have := shortW_isElliptic h2 x.1 x.2 hx
  have := shortW_isElliptic h2 (scaleAB u x).1 (scaleAB u x).2 ((nonsing_scale u x).2 hx)
  set C : WeierstrassCurve.VariableChange F := ⟨u⁻¹, 0, 0, 0⟩ with hC
  have e : C • shortW x.1 x.2 = shortW (scaleAB u x).1 (scaleAB u x).2 := by
    ext <;> simp [hC, WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆, shortW, scaleAB]
  have e' : C⁻¹ • shortW (scaleAB u x).1 (scaleAB u x).2 = shortW x.1 x.2 := by
    rw [← e, inv_smul_smul]
  have hφ1 : (Hom.ofIsogeny (variableChangeIsogeny C⁻¹ e')).comp
      (Hom.ofIsogeny (variableChangeIsogeny C e)) = Hom.id (shortW x.1 x.2).toAffine := by
    rw [Hom.ofIsogeny_comp_ofIsogeny, variableChangeIsogeny_inv_comp, Hom.id_def]
  have hφ2 : (Hom.ofIsogeny (variableChangeIsogeny C e)).comp
      (Hom.ofIsogeny (variableChangeIsogeny C⁻¹ e')) =
        Hom.id (shortW (scaleAB u x).1 (scaleAB u x).2).toAffine := by
    have : (variableChangeIsogeny C e).comp (variableChangeIsogeny C⁻¹ e') =
        TauCeti.Isogeny.id (shortW (scaleAB u x).1 (scaleAB u x).2).toAffine := by
      rw [variableChangeIsogeny_comp]
      convert variableChangeIsogeny_one
        (one_smul _ (shortW (scaleAB u x).1 (scaleAB u x).2).toAffine) using 2
      exact mul_inv_cancel C
    rw [Hom.ofIsogeny_comp_ofIsogeny, this, Hom.id_def]
  have key := index_adjoin_ringEquiv
    (endConj _ _ hφ1 hφ2) (Hom.ofIsogeny (frobeniusIsogeny (shortW x.1 x.2).toAffine))
  rw [endConj_frobenius] at key
  unfold endIndex
  rw [dite_eq_left (inferInstance : (shortW x.1 x.2).IsElliptic),
    dite_eq_left (inferInstance : (shortW (scaleAB u x).1 (scaleAB u x).2).IsElliptic)]
  exact key
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.Ordinary
section
noncomputable section
namespace RamanujanPetersson
open Finset
lemma primFormCount_eq_zero_of_mod (N : ℤ) (h : ¬ (N % 4 = 0 ∨ N % 4 = 3)) :
    primFormCount N = 0 := by
  unfold primFormCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨a, b, c⟩ - ⟨-, hd, -⟩
  apply h
  simp only at hd
  have hN : N = 4 * (a * c) - b ^ 2 := by rw [← hd]; ring
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' b
  · subst hk
    have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  · subst hk
    have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    omega
theorem exists_complete_reps_traceCount {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (_h3 : (3 : F) ≠ 0) (t : ℤ) :
    ∃ X : Finset (F × F),
      (∀ x ∈ X, 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ traceFrob (shortW x.1 x.2) = t) ∧
      (∀ x ∈ X, ∀ y ∈ X, ∀ u : Fˣ, scaleAB u x = y → x = y) ∧
      (∀ y : F × F, 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0 → traceFrob (shortW y.1 y.2) = t →
        ∃ x ∈ X, ∃ u : Fˣ, scaleAB u x = y) ∧
      (traceCount F t : ℚ) = ((Fintype.card F : ℚ) - 1) * ∑ x ∈ X, 1 / (autCard x : ℚ) := by
  exact exists_reps_traceCount_complete h2 t
theorem card_endIndex_eq_ge (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n)
    (t : ℤ) (hpt : ¬ (p : ℤ) ∣ t) (ht : t ^ 2 < 4 * (p : ℤ) ^ n)
    (X : Finset (GaloisField p n × GaloisField p n))
    (hX : ∀ x ∈ X, 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ traceFrob (shortW x.1 x.2) = t)
    (hdist : ∀ x ∈ X, ∀ y ∈ X, ∀ u : (GaloisField p n)ˣ, scaleAB u x = y → x = y)
    (hcomplete : ∀ y : GaloisField p n × GaloisField p n, 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0 →
      traceFrob (shortW y.1 y.2) = t → ∃ x ∈ X, ∃ u : (GaloisField p n)ˣ, scaleAB u x = y)
    (f : ℕ) (hf : 0 < f) (hdvd : (f : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2) :
    primFormCount ((4 * (p : ℤ) ^ n - t ^ 2) / (f : ℤ) ^ 2) ≤ #{x ∈ X | endIndex x = f} := by
  by_cases hmod : ((4 * (p : ℤ) ^ n - t ^ 2) / (f : ℤ) ^ 2) % 4 = 0 ∨
      ((4 * (p : ℤ) ^ n - t ^ 2) / (f : ℤ) ^ 2) % 4 = 3
  swap
  · rw [primFormCount_eq_zero_of_mod _ hmod]; exact Nat.zero_le _
  have h2 : (2 : GaloisField p n) ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : GaloisField p n) = 0 := by exact_mod_cast h
    have := (CharP.cast_eq_zero_iff (GaloisField p n) p 2).1 h2
    have := Nat.le_of_dvd (by norm_num) this
    omega
  obtain ⟨x₀, hx₀, hxt⟩ := exists_traceFrob_eq_of_ordinary p hp5 n hn t hpt ht
  obtain ⟨y, hy, hyt, hyf⟩ := exists_endIndex_eq p hp5 n hn x₀ hx₀ (by rw [hxt]; exact hpt) f hf
    (by rw [hxt]; exact hdvd) (by rw [hxt]; exact hmod)
  rw [hxt] at hyt
  obtain ⟨z, hzX, u, hu⟩ := hcomplete y hy hyt
  have hz := (hX z hzX).1
  have hzt := (hX z hzX).2
  have := shortW_isElliptic h2 z.1 z.2 hz
  have hzf : endIndex z = f := by
    rw [← hyf, ← hu]; exact (endIndex_scaleAB h2 u z hz).symm
  have hpz : ¬ (p : ℤ) ∣ traceFrob (shortW z.1 z.2) := by rw [hzt]; exact hpt
  have : ExpChar (GaloisField p n) p := ExpChar.prime Fact.out
  have htr : traceFrob (shortW z.1 z.2) = (shortW z.1 z.2).frobeniusTrace :=
    traceFrob_eq_frobeniusTrace _
  have hW : (shortW z.1 z.2).IsOrdinary p := by
    rw [WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace, ← htr]; exact hpz
  have hP := card_classGroup_le p hp5 n hn z hz hW X
    (fun y' hy' hty' => hcomplete y' hy' (hty'.trans hzt))
    (fun w hw => ⟨(hX w hw).1, (hX w hw).2.trans hzt.symm⟩) hdist
  rw [hzf] at hP
  obtain ⟨ω, s, m, hbasis, hω, hrel⟩ := exists_basis_endF p hp5 n hn z hz hW
  rw [hzf, hzt] at hrel
  have hpos : 0 < 4 * (p : ℤ) ^ n - t ^ 2 := by linarith
  have hN : 0 < 4 * m - s ^ 2 := by
    by_contra hneg
    push Not at hneg
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (f : ℤ)) hneg
    linarith
  have hf0 : (f : ℤ) ≠ 0 := by exact_mod_cast hf.ne'
  have hdiv : (4 * (p : ℤ) ^ n - t ^ 2) / (f : ℤ) ^ 2 = 4 * m - s ^ 2 := by
    rw [← hrel, Int.mul_ediv_cancel_left _ (pow_ne_zero 2 hf0)]
  rw [hdiv]
  calc _ = _ := (card_classGroup_eq_primFormCount (TauCeti.OrdinaryEnd hW) ω s m hbasis hω
        (by linarith)).symm
    _ ≤ _ := hP
theorem traceCount_ge_ordinary (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n)
    (t : ℤ) (hpt : ¬ (p : ℤ) ∣ t) (ht : t ^ 2 < 4 * (p : ℤ) ^ n) :
    ((p : ℚ) ^ n - 1) / 2 * hurwitz (4 * (p : ℤ) ^ n - t ^ 2) ≤
      (traceCount (GaloisField p n) t : ℚ) := by
  have h2 : (2 : GaloisField p n) ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : GaloisField p n) = 0 := by exact_mod_cast h
    have := (CharP.cast_eq_zero_iff (GaloisField p n) p 2).1 h2
    have := Nat.le_of_dvd (by norm_num) this
    omega
  obtain ⟨X, hX, hdist, hcomplete, hcount⟩ := exists_complete_reps_traceCount (F := GaloisField p n) h2
    (by
      intro h
      have h3 : ((3 : ℕ) : GaloisField p n) = 0 := by exact_mod_cast h
      have := (CharP.cast_eq_zero_iff (GaloisField p n) p 3).1 h3
      have := Nat.le_of_dvd (by norm_num) this
      omega) t
  have h3 : (3 : GaloisField p n) ≠ 0 := by
    intro h
    have h3 : ((3 : ℕ) : GaloisField p n) = 0 := by exact_mod_cast h
    have := (CharP.cast_eq_zero_iff (GaloisField p n) p 3).1 h3
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hNpos : 0 < 4 * (p : ℤ) ^ n - t ^ 2 := by linarith
  have hx_eq : ∀ x ∈ X, 1 / (autCard x : ℚ) =
      1 / (unitCount ((4 * (p : ℤ) ^ n - t ^ 2) / (endIndex x : ℤ) ^ 2) : ℚ) ∧ 0 < endIndex x ∧
      ((endIndex x : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2) := by
    intro x hxX
    obtain ⟨hx1, hx2⟩ := hX x hxX
    have hpt' : ¬ (p : ℤ) ∣ traceFrob (shortW x.1 x.2) := by rw [hx2]; exact hpt
    have := isElliptic_shortW h2 x.1 x.2 hx1
    obtain ⟨hpos, hdvd, hcard⟩ := endIndex_spec p hp5 n hn x hx1 hpt'
    rw [hx2] at hdvd hcard
    refine ⟨?_, hpos, hdvd⟩
    rw [autCard_eq_card_units h2 h3 x hx1]
    have : Nat.card (TauCeti.Isogeny.Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)ˣ =
        Nat.card (EndF x)ˣ := rfl
    rw [this, hcard]
  let T : Finset ℤ := (Finset.Icc (1 : ℤ) (4 * (p : ℤ) ^ n - t ^ 2)).filter
    (fun f => f ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2)
  have hmaps : ∀ x ∈ X, (endIndex x : ℤ) ∈ T := by
    intro x hxX
    obtain ⟨-, hpos, hdvd⟩ := hx_eq x hxX
    simp only [T, Finset.mem_filter, Finset.mem_Icc]
    have hle : (endIndex x : ℤ) ^ 2 ≤ 4 * (p : ℤ) ^ n - t ^ 2 := Int.le_of_dvd hNpos hdvd
    have h1 : (1 : ℤ) ≤ endIndex x := by exact_mod_cast hpos
    exact ⟨⟨h1, by nlinarith⟩, hdvd⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (s := X) (t := T) (g := fun x => (endIndex x : ℤ))
    hmaps (fun x => 1 / (autCard x : ℚ))
  have hcardp : (Fintype.card (GaloisField p n) : ℚ) = (p : ℚ) ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n (by omega)]; push_cast; rfl
  have hq : (0 : ℚ) ≤ (p : ℚ) ^ n - 1 := by
    have : (1 : ℚ) ≤ (p : ℚ) ^ n := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p))
    linarith
  have hsum : hurwitz (4 * (p : ℤ) ^ n - t ^ 2) / 2 ≤ ∑ x ∈ X, 1 / (autCard x : ℚ) := by
    rw [← hfib, hurwitz_eq_sum_prim _ hNpos, Finset.sum_div]
    refine Finset.sum_le_sum fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    obtain ⟨⟨hj1, hjN⟩, hjd⟩ := hj
    have hjpos : 0 < j := hj1
    have hMpos : 0 < (4 * (p : ℤ) ^ n - t ^ 2) / j ^ 2 :=
      Int.ediv_pos_of_pos_of_dvd hNpos (by positivity) hjd
    have hcongr : ∀ x ∈ Finset.filter (fun x => (endIndex x : ℤ) = j) X,
        1 / (autCard x : ℚ) = 1 / (unitCount ((4 * (p : ℤ) ^ n - t ^ 2) / j ^ 2) : ℚ) := by
      intro x hxm
      rw [Finset.mem_filter] at hxm
      rw [(hx_eq x hxm.1).1, hxm.2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    have hjt : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg hjpos.le
    have hcardge := card_endIndex_eq_ge p hp5 n hn t hpt ht X hX hdist hcomplete j.toNat
      (by omega) (by rw [hjt]; exact hjd)
    rw [hjt] at hcardge
    have hfilt : Finset.filter (fun x => (endIndex x : ℤ) = j) X =
        Finset.filter (fun x => endIndex x = j.toNat) X := by
      refine Finset.filter_congr fun x _ => ?_
      omega
    rw [hfilt, hurwitzPrim_eq _ hMpos]
    have hu : (0 : ℚ) < unitCount ((4 * (p : ℤ) ^ n - t ^ 2) / j ^ 2) := by
      unfold unitCount; split_ifs <;> norm_num
    calc 2 * (primFormCount ((4 * (p : ℤ) ^ n - t ^ 2) / j ^ 2) : ℚ) /
          unitCount ((4 * (p : ℤ) ^ n - t ^ 2) / j ^ 2) / 2
        = (primFormCount ((4 * (p : ℤ) ^ n - t ^ 2) / j ^ 2) : ℚ) *
          (1 / (unitCount ((4 * (p : ℤ) ^ n - t ^ 2) / j ^ 2) : ℚ)) := by field_simp
      _ ≤ (#(Finset.filter (fun x => endIndex x = j.toNat) X) : ℚ) *
          (1 / (unitCount ((4 * (p : ℤ) ^ n - t ^ 2) / j ^ 2) : ℚ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcardge) (by positivity)
  rw [hcount, hcardp]
  calc ((p : ℚ) ^ n - 1) / 2 * hurwitz (4 * (p : ℤ) ^ n - t ^ 2)
      = ((p : ℚ) ^ n - 1) * (hurwitz (4 * (p : ℤ) ^ n - t ^ 2) / 2) := by ring
    _ ≤ ((p : ℚ) ^ n - 1) * ∑ x ∈ X, 1 / (autCard x : ℚ) :=
        mul_le_mul_of_nonneg_left hsum hq
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.SupersingularMass.J
section
section
namespace RamanujanPetersson.SS3
variable {K : Type*} [Field K]
def jShort (a b : K) : K := 6912 * a ^ 3 / (4 * a ^ 3 + 27 * b ^ 2)
theorem shortW_j (a b : K) [(shortW a b).IsElliptic] :
    (shortW a b).j = jShort a b := by
  unfold jShort
  have hΔ : (shortW a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
    simp only [shortW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hc4 : (shortW a b).c₄ = -48 * a := by
    simp only [shortW, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  have hne : (shortW a b).Δ ≠ 0 := (WeierstrassCurve.IsElliptic.isUnit (W := shortW a b)).ne_zero
  have hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
    intro h; apply hne; rw [hΔ, h, mul_zero]
  have h16 : (-16 : K) ≠ 0 := by
    intro h; apply hne; rw [hΔ, h, zero_mul]
  have h16' : (16 : K) ≠ 0 := fun h => h16 (by linear_combination -h)
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', hΔ, hc4]
  field_simp
  ring
variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
include h2 h3
private lemma numerals : (6912 : K) ≠ 0 ∧ (1728 : K) ≠ 0 ∧ (27 : K) ≠ 0 := by
  have e1 : (6912 : K) = 2 ^ 8 * 3 ^ 3 := by norm_num
  have e2 : (1728 : K) = 2 ^ 6 * 3 ^ 3 := by norm_num
  have e3 : (27 : K) = 3 ^ 3 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  · rw [e2]; exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  · rw [e3]; exact pow_ne_zero _ h3
theorem jShort_eq_zero_iff (a b : K) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    jShort a b = 0 ↔ a = 0 := by
  obtain ⟨n1, -, -⟩ := numerals h2 h3
  rw [jShort, div_eq_zero_iff]
  simp [n1, h]
theorem jShort_eq_1728_iff (a b : K) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    jShort a b = 1728 ↔ b = 0 := by
  obtain ⟨-, n2, n3⟩ := numerals h2 h3
  rw [jShort, div_eq_iff h]
  constructor
  · intro e
    have : 1728 * 27 * b ^ 2 = 0 := by linear_combination -e
    have := (mul_eq_zero.1 this).resolve_left (mul_ne_zero n2 n3)
    exact pow_eq_zero_iff (by norm_num) |>.1 this
  · rintro rfl; ring
theorem jShort_eq_iff (a b a' b' : K) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (h' : 4 * a' ^ 3 + 27 * b' ^ 2 ≠ 0) :
    jShort a b = jShort a' b' ↔ a ^ 3 * b' ^ 2 = a' ^ 3 * b ^ 2 := by
  obtain ⟨n1, -, n3⟩ := numerals h2 h3
  rw [jShort, jShort, div_eq_div_iff h h']
  constructor
  · intro e
    have : 6912 * 27 * (a ^ 3 * b' ^ 2 - a' ^ 3 * b ^ 2) = 0 := by linear_combination e
    have := (mul_eq_zero.1 this).resolve_left (mul_ne_zero n1 n3)
    linear_combination this
  · intro e
    linear_combination 6912 * 27 * e
omit h2 h3 in
theorem jShort_scale (a b u : K) (hu : u ≠ 0) : jShort (u ^ 4 * a) (u ^ 6 * b) = jShort a b := by
  unfold jShort
  have e : 6912 * (u ^ 4 * a) ^ 3 = u ^ 12 * (6912 * a ^ 3) := by ring
  have e' : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 = u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by
    ring
  rw [e, e', mul_div_mul_left _ _ (pow_ne_zero 12 hu)]
omit h2 h3 in
theorem jShort_map {L : Type*} [Field L] (f : K →+* L) (a b : K) :
    f (jShort a b) = jShort (f a) (f b) := by
  simp [jShort, map_div₀, map_add, map_mul, map_pow, map_ofNat]
omit h2 h3 in
theorem jShort_b_zero (h4 : (4 : K) ≠ 0) (a : K) (ha : a ≠ 0) : jShort a 0 = 1728 := by
  unfold jShort
  rw [div_eq_iff (by simpa using mul_ne_zero h4 (pow_ne_zero 3 ha))]
  ring
end RamanujanPetersson.SS3
end
end

-- RamanujanPetersson.Modular.Deuring.SupersingularMass.Frob
section
section
namespace RamanujanPetersson.SS3
open TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine
theorem frob_pt_eq {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F)
    [W.IsElliptic] (r : ℤ) (hq : (Fintype.card F : ℤ) = r ^ 2) (ht : traceFrob W = 2 * r)
    {K : Type*} [Field K] [Algebra F K] [DecidableEq K] (P : (W.toAffine⁄K).toAffine.Point) :
    Point.map (FiniteField.frobeniusAlgHom F K) P = r • P := by
  have h := ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny W.toAffine
  have hT : W.toAffine.frobeniusTrace = 2 * r := by
    rw [← traceFrob_eq_frobeniusTrace W]; exact ht
  set π := Hom.ofIsogeny (frobeniusIsogeny W.toAffine) with hπ
  have hcard : (Nat.card F : ℤ) = r ^ 2 := by rw [Nat.card_eq_fintype_card]; exact hq
  have h' : π * π = ((2 * r : ℤ) : Hom W.toAffine W.toAffine) * π -
      ((Nat.card F : ℕ) : Hom W.toAffine W.toAffine) := by
    rw [Hom.mul_def, h, hT, zsmul_eq_mul, nsmul_eq_mul, show Hom.id W.toAffine = 1 from rfl,
      mul_one]
  have hn :
      ((Nat.card F : ℕ) : Hom W.toAffine W.toAffine) = ((r : Hom W.toAffine W.toAffine)) ^ 2 := by
    have : ((Nat.card F : ℤ) : Hom W.toAffine W.toAffine) =
        ((r ^ 2 : ℤ) : Hom W.toAffine W.toAffine) := by
      rw [hcard]
    simpa using this
  have h0 : (π - (r : Hom W.toAffine W.toAffine)) * (π - (r : Hom W.toAffine W.toAffine)) = 0 := by
    have hc : π * (r : Hom W.toAffine W.toAffine) = (r : Hom W.toAffine W.toAffine) * π :=
      ((Int.cast_commute r π)).symm
    rw [hn] at h'
    push_cast at h'
    simp only [sub_mul, mul_sub, hc, h']
    noncomm_ring
  have hπr : π = (r : Hom W.toAffine W.toAffine) := sub_eq_zero.1 (mul_self_eq_zero.1 h0)
  have hm := congrArg (fun f => Hom.map f (algebraMap F K)) hπr
  have hrr : (r : Hom W.toAffine W.toAffine) = r • Hom.id W.toAffine := by
    rw [zsmul_eq_mul, show Hom.id W.toAffine = 1 from rfl, mul_one]
  rw [hrr] at hm
  simp only [hπ, Hom.ofIsogeny_map, Hom.map_zsmul, Hom.id_map] at hm
  rw [← baseChangeFrobenius_def (K := K)] at hm
  have hP := congrArg (fun f => Hom.pointMap f P) hm
  have e1 := Hom.pointMap_ofIsogeny_baseChangeFrobenius (K := K) W.toAffine P
  have e2 := Hom.zsmul_pointMap r (Hom.id (W.toAffine.map (algebraMap F K))) P
  have e3 := Hom.id_pointMap P
  refine e1.symm.trans (hP.trans (e2.trans ?_))
  exact congrArg (r • ·) e3
end RamanujanPetersson.SS3
end
end

-- RamanujanPetersson.Modular.Deuring.SupersingularMass.Inj
section
section
namespace RamanujanPetersson.SS3
open WeierstrassCurve WeierstrassCurve.Affine
theorem unit_pow_sub_one_eq_one {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve K)
    (u : Kˣ) (n : ℤ) (q : ℕ) (hq : 0 < q)
    (hW : ∀ x y (h : W.toAffine.Nonsingular x y),
      ∃ h', n • (Point.some x y h : W.toAffine.Point) = Point.some (x ^ q) (y ^ q) h')
    (hV : ∀ x y (h : ((⟨u, 0, 0, 0⟩ : VariableChange K) • W).toAffine.Nonsingular x y),
      ∃ h', n • (Point.some x y h : ((⟨u, 0, 0, 0⟩ : VariableChange K) • W).toAffine.Point) =
        Point.some (x ^ q) (y ^ q) h')
    (x y : K) (h : ((⟨u, 0, 0, 0⟩ : VariableChange K) • W).toAffine.Nonsingular x y)
    (hx : x ≠ 0) (hy : y ≠ 0) : (u : K) ^ (q - 1) = 1 := by
  set C : VariableChange K := ⟨u, 0, 0, 0⟩ with hC
  obtain ⟨h1, e1⟩ := hV x y h
  have e2 : n • (Point.addEquivVariableChange W C (Point.some x y h)) =
      Point.addEquivVariableChange W C (Point.some (x ^ q) (y ^ q) h1) := by
    rw [← e1, map_zsmul]
  rw [Point.coe_addEquivVariableChange] at e2
  simp only [Point.equivVariableChange_some] at e2
  obtain ⟨h3, e4⟩ := hW _ _ ((variableChange_nonsingular W C x y).mpr h)
  have e5 := e4.symm.trans e2
  injection e5 with e6 e7
  have hu : (u : K) ≠ 0 := u.ne_zero
  simp only [hC, mul_zero, add_zero, zero_mul] at e6 e7
  have a2 : (u : K) ^ q = u := by
    have hxq : x ^ q ≠ 0 := pow_ne_zero _ hx
    have hyq : y ^ q ≠ 0 := pow_ne_zero _ hy
    have b2 : ((u : K) ^ q) ^ 2 = (u : K) ^ 2 := by
      apply mul_right_cancel₀ hxq
      calc ((u : K) ^ q) ^ 2 * x ^ q = ((u : K) ^ 2 * x) ^ q := by ring
        _ = _ := e6
    have b3 : ((u : K) ^ q) ^ 3 = (u : K) ^ 3 := by
      apply mul_right_cancel₀ hyq
      calc ((u : K) ^ q) ^ 3 * y ^ q = ((u : K) ^ 3 * y) ^ q := by ring
        _ = _ := e7
    apply mul_right_cancel₀ (pow_ne_zero 2 hu)
    calc (u : K) ^ q * (u : K) ^ 2 = (u : K) ^ q * ((u : K) ^ q) ^ 2 := by rw [b2]
      _ = ((u : K) ^ q) ^ 3 := by ring
      _ = (u : K) ^ 3 := b3
      _ = (u : K) * (u : K) ^ 2 := by ring
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [pow_succ] at a2
  have := mul_right_cancel₀ hu (a2.trans (one_mul _).symm)
  exact this
end RamanujanPetersson.SS3
end
end

-- RamanujanPetersson.Modular.Deuring.SupersingularMass.Same
section
section
namespace RamanujanPetersson.SS3
open WeierstrassCurve WeierstrassCurve.Affine
theorem frob_coords {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F)
    [W.IsElliptic] (s : ℤ) (hq : (Fintype.card F : ℤ) = s ^ 2) (ht : traceFrob W = 2 * s)
    {K : Type*} [Field K] [Algebra F K] [DecidableEq K] (x y : K)
    (h : (W.map (algebraMap F K)).toAffine.Nonsingular x y) :
    ∃ h', s • (Point.some x y h : (W.map (algebraMap F K)).toAffine.Point) =
      Point.some (x ^ Fintype.card F) (y ^ Fintype.card F) h' := by
  classical
  have := frob_pt_eq W s hq ht (K := K) (Point.some x y h)
  exact ⟨_, this.symm⟩
open Polynomial in
theorem mem_range_algebraMap_of_pow_card {F K : Type*} [Field F] [Fintype F] [Field K]
    [Algebra F K] (l : K) (hl : l ^ Fintype.card F = l) :
    l ∈ Set.range (algebraMap F K) := by
  classical
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  set f : K[X] := X ^ Fintype.card F - X with hf
  have hf0 : f ≠ 0 := X_pow_sub_X_ne_zero hq
  have hdeg : f.natDegree = Fintype.card F := by
    rw [hf, natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hq]
  let S : Finset K := Finset.univ.image (algebraMap F K)
  have hSc : S.card = Fintype.card F := by
    rw [Finset.card_image_of_injective _ (algebraMap F K).injective, Finset.card_univ]
  have hSsub : S ⊆ f.roots.toFinset := by
    intro z hz
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hz
    rw [Multiset.mem_toFinset, mem_roots hf0, IsRoot, hf]
    simp [← map_pow, FiniteField.pow_card]
  have hle : f.roots.toFinset.card ≤ Fintype.card F :=
    (Multiset.toFinset_card_le _).trans (hdeg ▸ card_roots' f)
  have heq : S = f.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hSsub (by rw [hSc]; exact hle)
  have : l ∈ f.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hf0, IsRoot, hf]
    simp [hl]
  rw [← heq] at this
  obtain ⟨c, -, hc⟩ := Finset.mem_image.1 this
  exact ⟨c, hc⟩
theorem exists_scaling {K : Type*} [Field K] [IsAlgClosed K] (a b a' b' : K)
    (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (h' : 4 * a' ^ 3 + 27 * b' ^ 2 ≠ 0)
    (hj : a ^ 3 * b' ^ 2 = a' ^ 3 * b ^ 2) :
    ∃ l : K, l ≠ 0 ∧ a' = l ^ 4 * a ∧ b' = l ^ 6 * b := by
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := by rintro rfl; simp at h
    have ha' : a' = 0 := by
      have : a' ^ 3 * b ^ 2 = 0 := by rw [← hj]; simp
      simpa [hb] using this
    obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (b' / b) (by norm_num : 0 < 6)
    have hb' : b' ≠ 0 := by rintro rfl; simp [ha'] at h'
    have hl0 : l ≠ 0 := by
      rintro rfl
      simp [eq_comm, div_eq_zero_iff, hb, hb'] at hl
    exact ⟨l, hl0, by simp [ha'], by rw [hl]; field_simp⟩
  by_cases hb : b = 0
  · subst hb
    have ha0 : a ≠ 0 := ha
    have hb' : b' = 0 := by
      have : a ^ 3 * b' ^ 2 = 0 := by rw [hj]; simp
      simpa [ha0] using this
    have ha' : a' ≠ 0 := by rintro rfl; simp [hb'] at h'
    obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (a' / a) (by norm_num : 0 < 4)
    have hl0 : l ≠ 0 := by
      rintro rfl
      simp [eq_comm, div_eq_zero_iff, ha0, ha'] at hl
    exact ⟨l, hl0, by rw [hl]; field_simp, by simp [hb']⟩
  · have ha' : a' ≠ 0 := by
      rintro rfl
      have : a ^ 3 * b' ^ 2 = 0 := by rw [hj]; simp
      have hb'0 : b' = 0 := by simpa [ha] using this
      simp [hb'0] at h'
    have hb' : b' ≠ 0 := by
      rintro rfl
      have : a' ^ 3 * b ^ 2 = 0 := by rw [← hj]; simp
      simp [ha', hb] at this
    obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (b' * a / (b * a')) (by norm_num : 0 < 2)
    have hl0 : l ≠ 0 := by
      rintro rfl
      simp [eq_comm, div_eq_zero_iff, ha, ha', hb, hb'] at hl
    have h4 : l ^ 4 = a' / a := by
      have : l ^ 4 = (l ^ 2) ^ 2 := by ring
      rw [this, hl]
      field_simp
      linear_combination hj
    refine ⟨l, hl0, ?_, ?_⟩
    · rw [h4]; field_simp
    · have h6 : l ^ 6 = b' / b := by
        have : l ^ 6 = l ^ 4 * l ^ 2 := by ring
        rw [this, h4, hl]
        field_simp
      rw [h6]; field_simp
open Polynomial in
theorem exists_point_ne_zero {K : Type*} [Field K] [IsAlgClosed K] (h2 : (2 : K) ≠ 0) (a b : K)
    (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    ∃ (x y : K) (_hxy : (shortW a b).toAffine.Nonsingular x y), x ≠ 0 ∧ y ≠ 0 := by
  have : (shortW a b).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
    have hΔ : (shortW a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
      simp only [shortW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    have h16 : (16 : K) ≠ 0 := by
      have : (16 : K) = 2 ^ 4 := by norm_num
      rw [this]; exact pow_ne_zero 4 h2
    rw [hΔ]
    exact mul_ne_zero (neg_ne_zero.mpr h16) h
  set g : K[X] := X * (X ^ 3 + C a * X + C b) with hg
  have hg0 : g ≠ 0 := by
    rw [hg]
    refine mul_ne_zero X_ne_zero ?_
    intro h0
    have := congrArg (fun p => p.coeff 3) h0
    simp [] at this
  have : ∃ x0, g.eval x0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hg0 (Polynomial.funext fun x => by simpa using hcon x)
  obtain ⟨x0, hx0⟩ := this
  have hx : x0 ≠ 0 := by rintro rfl; simp [hg] at hx0
  have hf : x0 ^ 3 + a * x0 + b ≠ 0 := by
    intro h0; apply hx0; simp [hg, h0]
  obtain ⟨y0, hy0⟩ := IsAlgClosed.exists_pow_nat_eq (x0 ^ 3 + a * x0 + b) (by norm_num : 0 < 2)
  have hy : y0 ≠ 0 := by rintro rfl; simp at hy0; exact hf hy0.symm
  have heq : (shortW a b).toAffine.Equation x0 y0 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp [shortW]
    linear_combination hy0
  exact ⟨x0, y0, (WeierstrassCurve.Affine.equation_iff_nonsingular).1 heq, hx, hy⟩
theorem exists_scaleAB_of_same_j {F : Type*} [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) (s : ℤ) (hq : (Fintype.card F : ℤ) = s ^ 2)
    (x y : F × F) (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0) (hy : 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0)
    (tx : traceFrob (shortW x.1 x.2) = 2 * s) (ty : traceFrob (shortW y.1 y.2) = 2 * s)
    (hj : x.1 ^ 3 * y.2 ^ 2 = y.1 ^ 3 * x.2 ^ 2) : ∃ μ : Fˣ, scaleAB μ x = y := by
  classical
  obtain ⟨a, b⟩ := x
  obtain ⟨a', b'⟩ := y
  simp only at hx hy tx ty hj
  let K := AlgebraicClosure F
  let f : F →+* K := algebraMap F K
  have hfi : Function.Injective f := f.injective
  have h2K : (2 : K) ≠ 0 := by
    have := (map_ne_zero_iff f hfi).2 h2
    rwa [map_ofNat f 2] at this
  have : (shortW a b).IsElliptic := shortW_isElliptic h2 a b hx
  have : (shortW a' b').IsElliptic := shortW_isElliptic h2 a' b' hy
  have hxK : 4 * f a ^ 3 + 27 * f b ^ 2 ≠ 0 := by
    have := (map_ne_zero_iff f hfi).2 hx
    rwa [map_add, map_mul, map_mul, map_pow, map_pow, map_ofNat f 4, map_ofNat f 27] at this
  have hyK : 4 * f a' ^ 3 + 27 * f b' ^ 2 ≠ 0 := by
    have := (map_ne_zero_iff f hfi).2 hy
    rwa [map_add, map_mul, map_mul, map_pow, map_pow, map_ofNat f 4, map_ofNat f 27] at this
  have hjK : f a ^ 3 * f b' ^ 2 = f a' ^ 3 * f b ^ 2 := by
    simpa using congrArg f hj
  obtain ⟨l, hl0, hl4, hl6⟩ := exists_scaling _ _ _ _ hxK hyK hjK
  set u : Kˣ := (Units.mk0 l hl0)⁻¹ with hu
  set C : VariableChange K := ⟨u, 0, 0, 0⟩ with hC
  set W : WeierstrassCurve K := (shortW a b).map (algebraMap F K) with hW
  set V : WeierstrassCurve K := (shortW a' b').map (algebraMap F K) with hV
  have hCV : C • W = V := by
    ext <;> simp only [hC, hu, hW, hV, shortW, variableChange_a₁, variableChange_a₂,
      variableChange_a₃, variableChange_a₄, variableChange_a₆, inv_inv, Units.val_mk0, map_a₁,
      map_a₂, map_a₃, map_a₄, map_a₆, map_zero, mul_zero, zero_mul, add_zero, sub_zero, sub_self,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] <;>
      first | exact hl4.symm | exact hl6.symm
  have hVs : V = shortW (f a') (f b') := by
    ext <;> simp [hV, shortW, f]
  have hWf := frob_coords (shortW a b) s hq tx (K := K)
  have hVf : ∀ x y (h : (C • W).toAffine.Nonsingular x y),
      ∃ h', s • (Point.some x y h : (C • W).toAffine.Point) =
        Point.some (x ^ Fintype.card F) (y ^ Fintype.card F) h' := by
    rw [hCV]
    exact frob_coords (shortW a' b') s hq ty
  obtain ⟨x0, y0, hxy, hx0, hy0⟩ := exists_point_ne_zero h2K (f a') (f b') hyK
  have hxy' : (C • W).toAffine.Nonsingular x0 y0 := by rw [hCV, hVs]; exact hxy
  have hq0 : 0 < Fintype.card F := Fintype.card_pos
  have hupow := unit_pow_sub_one_eq_one W u s (Fintype.card F) hq0 hWf hVf x0 y0 hxy' hx0 hy0
  have hlq : l ^ Fintype.card F = l := by
    have hu' : ((u : Kˣ) : K) = l⁻¹ := by simp [hu]
    rw [hu', inv_pow] at hupow
    have : l ^ (Fintype.card F - 1) = 1 := by simpa using hupow
    obtain ⟨q', hq'⟩ : ∃ q', Fintype.card F = q' + 1 := ⟨Fintype.card F - 1, by omega⟩
    rw [hq', pow_succ]
    rw [hq'] at this
    simp only [Nat.add_sub_cancel] at this
    rw [this, one_mul]
  obtain ⟨m, hm⟩ := mem_range_algebraMap_of_pow_card l hlq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact hl0 hm.symm
  refine ⟨Units.mk0 m hm0, ?_⟩
  simp only [scaleAB, Units.val_mk0, Prod.mk.injEq]
  constructor
  · apply hfi
    simp only [map_mul, map_pow, f, hm]
    exact hl4.symm
  · apply hfi
    simp only [map_mul, map_pow, f, hm]
    exact hl6.symm
end RamanujanPetersson.SS3
end
end

-- RamanujanPetersson.EllipticCurve.Supersingular.HasseInvariant
section
noncomputable section
open Polynomial
namespace RamanujanPetersson
def deuringPolynomial (m : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range (m + 1), C ((m.choose i : ℤ) ^ 2) * X ^ i
end RamanujanPetersson
namespace WeierstrassCurve
variable {R : Type*} [CommRing R]
def hasseInvariant (p : ℕ) (W : WeierstrassCurve R) : R :=
  (W.Ψ₂Sq ^ ((p - 1) / 2)).coeff (p - 1)
abbrev legendre (l : R) : WeierstrassCurve R :=
  TauCeti.freyCurve 1 (-l)
theorem coeff_pred_comp_X_add_C {p : ℕ} [Fact p.Prime] [CharP R p] (g : R[X])
    (hg : g.natDegree < 2 * p - 1) (r : R) :
    (g.comp (X + C r)).coeff (p - 1) = g.coeff (p - 1) := by
  have hp := (Fact.out : p.Prime)
  have hp2 := hp.two_le
  conv_lhs => rw [g.as_sum_range' _ hg]
  simp only [← C_mul_X_pow_eq_monomial, sum_comp, mul_comp, C_comp, X_pow_comp,
    finsetSum_coeff, coeff_C_mul, coeff_X_add_C_pow]
  rw [Finset.sum_eq_single (p - 1)]
  · simp
  · intro i hi hne
    rcases lt_or_gt_of_ne hne with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    · have hd : p ∣ i.choose (p - 1) := by
        apply hp.dvd_choose (by omega) (by simp at hi; omega) (by omega)
      have : ((i.choose (p - 1) : ℕ) : R) = 0 := (CharP.cast_eq_zero_iff R p _).2 hd
      simp [this]
  · intro h; simp at h; omega
theorem Ψ₂Sq_variableChange (W : WeierstrassCurve R) (C : VariableChange R) :
    (C • W).Ψ₂Sq = Polynomial.C (((C.u⁻¹ : Rˣ) : R) ^ 6) *
      W.Ψ₂Sq.comp (Polynomial.C (((C.u : Rˣ) : R) ^ 2) * X + Polynomial.C C.r) := by
  have h : Polynomial.C (((C.u⁻¹ : Rˣ) : R)) * Polynomial.C (((C.u : Rˣ) : R)) = 1 := by
    rw [← map_mul]; simp
  simp only [Ψ₂Sq, variableChange_b₂, variableChange_b₄, variableChange_b₆, add_comp, mul_comp,
    C_comp, X_comp, pow_comp, ofNat_comp, map_mul, map_add, map_pow, map_ofNat]
  generalize Polynomial.C (((C.u⁻¹ : Rˣ) : R)) = V at h
  generalize Polynomial.C (((C.u : Rˣ) : R)) = U at h
  linear_combination (V * U + 1) * (-4 * X ^ 3 * (V^4 * U^4 + V^2 * U^2 + 1)
    - (Polynomial.C W.b₂ + 12 * Polynomial.C C.r) * X ^ 2 * V ^ 2 * (V^2 * U^2 + 1)
    - 2 * V ^ 4 * (Polynomial.C W.b₄ + Polynomial.C C.r * Polynomial.C W.b₂ +
      6 * Polynomial.C C.r ^ 2) * X) * h
theorem hasseInvariant_variableChange {p : ℕ} [Fact p.Prime] [CharP R p]
    (W : WeierstrassCurve R) (C : VariableChange R) :
    (C • W).hasseInvariant p = ((C.u⁻¹ : Rˣ) : R) ^ (p - 1) * W.hasseInvariant p := by
  have hp := (Fact.out : p.Prime)
  rcases hp.eq_two_or_odd' with rfl | ⟨k, hk⟩
  · simp [hasseInvariant, coeff_one]
  have hdeg : (W.Ψ₂Sq ^ ((p - 1) / 2)).natDegree < 2 * p - 1 := by
    have h3 : W.Ψ₂Sq.natDegree ≤ 3 := by unfold Ψ₂Sq; compute_degree
    have := natDegree_pow_le (p := W.Ψ₂Sq) (n := (p - 1) / 2)
    have := Nat.mul_le_mul_left ((p - 1) / 2) h3
    omega
  have hm : (C • W).Ψ₂Sq ^ ((p - 1) / 2) =
      Polynomial.C (((C.u⁻¹ : Rˣ) : R) ^ (6 * ((p - 1) / 2))) *
        ((W.Ψ₂Sq ^ ((p - 1) / 2)).comp (X + Polynomial.C C.r)).comp
          (Polynomial.C (((C.u : Rˣ) : R) ^ 2) * X) := by
    rw [Ψ₂Sq_variableChange, mul_pow, ← C_pow, ← pow_mul, ← pow_comp, comp_assoc]
    congr 2
    simp
  have hv : ((C.u⁻¹ : Rˣ) : R) * (C.u : Rˣ) = 1 := by simp
  unfold hasseInvariant
  rw [hm, coeff_C_mul, comp_C_mul_X_coeff, coeff_pred_comp_X_add_C _ hdeg]
  have e : p - 1 = 2 * k := by omega
  have e2 : (p - 1) / 2 = k := by omega
  rw [e2, e]
  calc _ = ((C.u⁻¹ : Rˣ) : R) ^ (2 * k) * (((C.u⁻¹ : Rˣ) : R) * (C.u : Rˣ)) ^ (4 * k) *
        (W.Ψ₂Sq ^ k).coeff (2 * k) := by ring
    _ = _ := by rw [hv]; simp
theorem Ψ₂Sq_legendre (l : R) :
    (legendre l).Ψ₂Sq =
      Polynomial.C 4 * (X * ((X + Polynomial.C (-1)) * (X + Polynomial.C (-l)))) := by
  simp [Ψ₂Sq, b₂, b₄, b₆, map_ofNat]
  ring
theorem coeff_legendre_pow (l : R) (m : ℕ) :
    (((X + Polynomial.C (-1 : R)) * (X + Polynomial.C (-l))) ^ m).coeff m =
      (-1) ^ m * ∑ i ∈ Finset.range (m + 1), ((m.choose i : ℕ) : R) ^ 2 * l ^ i := by
  rw [mul_pow, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ m := by simpa [Nat.lt_succ_iff] using hi
  simp only [coeff_X_add_C_pow]
  have h1 : m - (m - i) = i := by omega
  rw [h1, Nat.choose_symm hi]
  have : (-1 : R) ^ (m - i) * (-l) ^ i = (-1) ^ m * l ^ i := by
    have : (-1 : R) ^ m = (-1) ^ (m - i) * (-1) ^ i := by rw [← pow_add]; congr 1; omega
    rw [this, neg_pow l i]; ring
  linear_combination (((m.choose i : ℕ) : R) ^ 2) * this
theorem hasseInvariant_legendre {p : ℕ} (hp : Odd p) (l : R) :
    (legendre l).hasseInvariant p =
      (-4) ^ ((p - 1) / 2) *
        ((RamanujanPetersson.deuringPolynomial ((p - 1) / 2)).map (Int.castRingHom R)).eval l := by
  obtain ⟨k, hk⟩ := hp
  have e : p - 1 = 2 * k := by omega
  have e2 : (p - 1) / 2 = k := by omega
  rw [e2]
  unfold hasseInvariant
  rw [e2, e, Ψ₂Sq_legendre, mul_pow, mul_pow, ← C_pow, coeff_C_mul, show 2 * k = k + k by ring,
    coeff_X_pow_mul, coeff_legendre_pow]
  simp [RamanujanPetersson.deuringPolynomial, Polynomial.map_sum, eval_finsetSum, neg_pow (4 : R)]
  ring
end WeierstrassCurve
end
end

-- RamanujanPetersson.EllipticCurve.Supersingular.Deuring
section
noncomputable section
open Polynomial
namespace RamanujanPetersson
theorem coeff_deuringPolynomial (m k : ℕ) :
    (deuringPolynomial m).coeff k = ((m.choose k : ℤ)) ^ 2 := by
  simp only [deuringPolynomial, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  by_cases hk : k ≤ m
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · rw [Nat.choose_eq_zero_of_lt (by omega), Finset.sum_eq_zero]
    · simp
    · intro b hb
      have : k ≠ b := by have := Finset.mem_range.1 hb; omega
      simp [this]
theorem deuringPolynomial_eval_zero (m : ℕ) : (deuringPolynomial m).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_deuringPolynomial]; simp
theorem deuringPolynomial_eval_one (m : ℕ) :
    (deuringPolynomial m).eval 1 = ((2 * m).choose m : ℤ) := by
  have := Nat.sum_range_choose_sq m
  simp only [deuringPolynomial, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow,
    mul_one]
  rw [two_mul] at this ⊢
  exact_mod_cast this
theorem deuringPolynomial_natDegree (m : ℕ) : (deuringPolynomial m).natDegree = m := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_deuringPolynomial, Nat.choose_eq_zero_of_lt hN]; simp
  · rw [coeff_deuringPolynomial]; simp
theorem deuringPolynomial_monic (m : ℕ) : (deuringPolynomial m).Monic := by
  rw [Monic, leadingCoeff, deuringPolynomial_natDegree, coeff_deuringPolynomial]; simp
theorem deuringPolynomial_map_eval_zero {K : Type*} [Field K] (m : ℕ) :
    ((deuringPolynomial m).map (Int.castRingHom K)).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_map, coeff_deuringPolynomial]; simp
theorem deuringPolynomial_map_eval_one_ne_zero {K : Type*} [Field K] (m : ℕ)
    [Fact (2 * m + 1).Prime] [CharP K (2 * m + 1)] :
    ((deuringPolynomial m).map (Int.castRingHom K)).eval 1 ≠ 0 := by
  have h : ((deuringPolynomial m).map (Int.castRingHom K)).eval 1 =
      (((2 * m).choose m : ℕ) : K) := by
    rw [eval_map, ← map_one (Int.castRingHom K), eval₂_at_apply,
      deuringPolynomial_eval_one]
    simp
  rw [h]
  intro h0
  have hdvd := (CharP.cast_eq_zero_iff K (2 * m + 1) _).1 h0
  have hp : (2 * m + 1).Prime := Fact.out
  have h2 : (2 * m).choose m * (Nat.factorial m * Nat.factorial m) = Nat.factorial (2 * m) := by
    have := Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := m) (by omega)
    rw [show 2 * m - m = m by omega] at this
    rw [← this]; ring
  have : (2 * m + 1) ∣ Nat.factorial (2 * m) := h2 ▸ Dvd.dvd.mul_right hdvd _
  have := (Nat.Prime.dvd_factorial hp).1 this
  omega
theorem coeff_X_mul_derivative {R : Type*} [CommRing R] (f : R[X]) (k : ℕ) :
    (X * derivative f).coeff k = (k : R) * f.coeff k := by
  cases k with
  | zero => simp
  | succ k => simp [coeff_X_mul, coeff_derivative]; ring
theorem coeff_X_sq_mul_derivative_derivative {R : Type*} [CommRing R] (f : R[X]) (k : ℕ) :
    (X ^ 2 * derivative (derivative f)).coeff k = (k : R) * ((k : R) - 1) * f.coeff k := by
  rcases k with _ | _ | k
  · simp
  · simp [pow_two, mul_assoc, coeff_X_mul]
  · simp [pow_two, mul_assoc, coeff_X_mul, coeff_derivative]; ring
theorem deuringPolynomial_ode (m : ℕ) :
    X * (1 - X) * derivative (derivative (deuringPolynomial m)) +
      (1 + C (2 * (m : ℤ) - 1) * X) * derivative (deuringPolynomial m) -
      C ((m : ℤ) ^ 2) * deuringPolynomial m = 0 := by
  have e : X * (1 - X) * derivative (derivative (deuringPolynomial m)) +
      (1 + C (2 * (m : ℤ) - 1) * X) * derivative (deuringPolynomial m) -
      C ((m : ℤ) ^ 2) * deuringPolynomial m =
      X * derivative (derivative (deuringPolynomial m)) -
      X ^ 2 * derivative (derivative (deuringPolynomial m)) + derivative (deuringPolynomial m) +
      C (2 * (m : ℤ) - 1) * (X * derivative (deuringPolynomial m)) -
      C ((m : ℤ) ^ 2) * deuringPolynomial m := by ring
  rw [e]
  ext k
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_zero, coeff_X_mul_derivative,
    coeff_X_sq_mul_derivative_derivative, coeff_derivative, coeff_deuringPolynomial]
  by_cases hk : k ≤ m
  · have h1 : ((m.choose (k + 1) : ℕ) : ℤ) * (k + 1) = (m.choose k : ℕ) * ((m : ℤ) - k) := by
      have := Nat.choose_succ_right_eq m k
      have h2 : ((m - k : ℕ) : ℤ) = (m : ℤ) - k := by omega
      rw [← h2]; exact_mod_cast this
    linear_combination
      (((m.choose (k + 1) : ℕ) : ℤ) * (k + 1) + (m.choose k : ℕ) * ((m : ℤ) - k)) * h1
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp
theorem derivative_taylor' {R : Type*} [CommRing R] (a : R) (f : R[X]) :
    derivative (taylor a f) = taylor a (derivative f) := by
  simp [taylor_apply, derivative_comp]
theorem taylor_coeff_eq_zero_of_ode {K : Type*} [Field K] (m : ℕ) (P : K[X])
    (hP : X * (1 - X) * derivative (derivative P) +
      (1 + C (2 * (m : K) - 1) * X) * derivative P - C ((m : K) ^ 2) * P = 0)
    (a : K) (ha : a * (1 - a) ≠ 0) (h0 : P.eval a = 0) (h1 : (derivative P).eval a = 0)
    (hk : ∀ k : ℕ, 0 < k → k ≤ m → (k : K) ≠ 0) :
    ∀ k ≤ m, (taylor a P).coeff k = 0 := by
  have hd : ∀ f : K[X], taylorAlgHom a (derivative f) = derivative (taylorAlgHom a f) :=
    fun f => (derivative_taylor' a f).symm
  have hC : ∀ x : K, taylorAlgHom a (C x) = C x := taylor_C a
  have hX : taylorAlgHom a X = X + C a := taylor_X a
  have hQ := congrArg (taylorAlgHom a) hP
  simp only [map_sub, map_add, map_mul, map_one, map_zero, map_pow, hd, hX, hC] at hQ
  have hP' : taylorAlgHom a P = taylor a P := rfl
  rw [hP'] at hQ
  set Q := taylor a P with hQdef
  have hQ' : C (a * (1 - a)) * derivative (derivative Q) +
      C (1 - a - a) * (X * derivative (derivative Q)) - X ^ 2 * derivative (derivative Q) +
      C (1 + (2 * (m : K) - 1) * a) * derivative Q +
      C (2 * (m : K) - 1) * (X * derivative Q) - C ((m : K) ^ 2) * Q = 0 := by
    simp only [map_mul, map_sub, map_add, map_one, map_pow, map_ofNat, map_natCast]
    simp only [map_ofNat, map_natCast] at hQ
    linear_combination hQ
  have hc : ∀ k : ℕ, a * (1 - a) * (Q.coeff (k + 2) * (k + 2) * (k + 1)) +
      (1 - a - a) * ((k : K) * (Q.coeff (k + 1) * (k + 1))) - (k : K) * ((k : K) - 1) * Q.coeff k +
      (1 + (2 * (m : K) - 1) * a) * (Q.coeff (k + 1) * (k + 1)) +
      (2 * (m : K) - 1) * ((k : K) * Q.coeff k) - (m : K) ^ 2 * Q.coeff k = 0 := by
    intro k
    have := congrArg (fun p => p.coeff k) hQ'
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_zero, coeff_X_mul_derivative,
      coeff_X_sq_mul_derivative_derivative, coeff_derivative] at this
    push_cast at this
    linear_combination this
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hkm
    match k, ih, hkm with
    | 0, _, _ => rw [taylor_coeff_zero]; exact h0
    | 1, _, _ => rw [taylor_coeff_one]; exact h1
    | j + 2, ih, hkm =>
      have e0 := ih j (by omega) (by omega)
      have e1 := ih (j + 1) (by omega) (by omega)
      have h := hc j
      rw [e0, e1] at h
      have n1 : ((j : K) + 1) ≠ 0 := by
        have := hk (j + 1) (by omega) (by omega); push_cast at this; exact this
      have n2 : ((j : K) + 2) ≠ 0 := by
        have := hk (j + 2) (by omega) (by omega); push_cast at this; exact this
      have : a * (1 - a) * (Q.coeff (j + 2) * ((j : K) + 2) * ((j : K) + 1)) = 0 := by
        linear_combination h
      simpa [ha, n1, n2] using this
theorem deuringPolynomial_map_roots_nodup {K : Type*} [Field K] (m : ℕ)
    [Fact (2 * m + 1).Prime] [CharP K (2 * m + 1)] :
    ((deuringPolynomial m).map (Int.castRingHom K)).roots.Nodup := by
  classical
  set P := (deuringPolynomial m).map (Int.castRingHom K) with hPdef
  have hmon : P.Monic := (deuringPolynomial_monic m).map _
  have hnat : P.natDegree = m := by
    rw [hPdef, (deuringPolynomial_monic m).natDegree_map, deuringPolynomial_natDegree]
  have hP0 : P ≠ 0 := hmon.ne_zero
  rw [Multiset.nodup_iff_count_le_one]
  intro a
  by_contra hlt
  push Not at hlt
  rw [count_roots, one_lt_rootMultiplicity_iff_isRoot hP0] at hlt
  obtain ⟨h0, h1⟩ := hlt
  have ha0 : a ≠ 0 := by
    rintro rfl
    have := deuringPolynomial_map_eval_zero (K := K) m
    rw [← hPdef] at this
    simp [IsRoot, this] at h0
  have ha1 : a ≠ 1 := by
    rintro rfl
    exact deuringPolynomial_map_eval_one_ne_zero (K := K) m h0
  have ode : X * (1 - X) * derivative (derivative P) +
      (1 + C (2 * (m : K) - 1) * X) * derivative P - C ((m : K) ^ 2) * P = 0 := by
    have := congrArg (Polynomial.map (Int.castRingHom K)) (deuringPolynomial_ode m)
    simpa [hPdef, derivative_map, C_ofNat] using this
  have key := taylor_coeff_eq_zero_of_ode m P ode a
    (mul_ne_zero ha0 (sub_ne_zero.2 (Ne.symm ha1))) h0 h1 (by
      intro k hk0 hkm h
      have := (CharP.cast_eq_zero_iff K (2 * m + 1) k).1 h
      have := Nat.le_of_dvd hk0 this
      omega) m le_rfl
  rw [← hnat, coeff_taylor_natDegree, leadingCoeff, hmon.coeff_natDegree] at key
  exact one_ne_zero key
theorem card_deuringPolynomial_rootSet {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
    (m : ℕ) [Fact (2 * m + 1).Prime] [CharP K (2 * m + 1)] :
    ((deuringPolynomial m).map (Int.castRingHom K)).roots.toFinset.card = m := by
  have hmon : ((deuringPolynomial m).map (Int.castRingHom K)).Monic :=
    (deuringPolynomial_monic m).map _
  have hnat : ((deuringPolynomial m).map (Int.castRingHom K)).natDegree = m := by
    rw [(deuringPolynomial_monic m).natDegree_map, deuringPolynomial_natDegree]
  rw [Multiset.toFinset_card_of_nodup (deuringPolynomial_map_roots_nodup m),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, hnat]
end RamanujanPetersson
end
end
