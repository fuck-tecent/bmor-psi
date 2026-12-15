import Conjectures.Goldbach.Anon16Fermat5p19.K19Cert0
import Conjectures.Goldbach.Anon16Fermat5p19.K19Cert1
import Conjectures.Goldbach.Anon16Fermat5p19.K19Cert2
import Conjectures.Goldbach.Anon16Fermat5p19.K19Cert3
import Conjectures.Goldbach.Anon16Fermat5p19.K19Cert4
import Conjectures.Goldbach.Anon16Fermat5p19.K19Cert5
import Conjectures.Goldbach.Anon16Fermat5p19.K19Cert6
import Conjectures.Goldbach.Anon16Fermat5p19.K19Algebra

namespace Fermat519.NormCert
theorem full_coverage : Covered 2 8192 := by
  exact ((((((rows_sound slice000_ok).join (rows_sound slice001_ok)).join ((rows_sound slice002_ok).join (rows_sound slice003_ok))).join (((rows_sound slice004_ok).join (rows_sound slice005_ok)).join ((rows_sound slice006_ok).join (rows_sound slice007_ok)))).join ((((rows_sound slice008_ok).join (rows_sound slice009_ok)).join ((rows_sound slice010_ok).join (rows_sound slice011_ok))).join (((rows_sound slice012_ok).join (rows_sound slice013_ok)).join ((rows_sound slice014_ok).join (rows_sound slice015_ok))))).join (((((rows_sound slice016_ok).join (rows_sound slice017_ok)).join ((rows_sound slice018_ok).join (rows_sound slice019_ok))).join (((rows_sound slice020_ok).join (rows_sound slice021_ok)).join ((rows_sound slice022_ok).join (rows_sound slice023_ok)))).join ((((rows_sound slice024_ok).join (rows_sound slice025_ok)).join ((rows_sound slice026_ok).join (rows_sound slice027_ok))).join (((rows_sound slice028_ok).join (rows_sound slice029_ok)).join ((rows_sound slice030_ok).join (rows_sound slice031_ok)))))).join ((((((rows_sound slice032_ok).join (rows_sound slice033_ok)).join ((rows_sound slice034_ok).join (rows_sound slice035_ok))).join (((rows_sound slice036_ok).join (rows_sound slice037_ok)).join ((rows_sound slice038_ok).join (rows_sound slice039_ok)))).join ((((rows_sound slice040_ok).join (rows_sound slice041_ok)).join ((rows_sound slice042_ok).join (rows_sound slice043_ok))).join (((rows_sound slice044_ok).join (rows_sound slice045_ok)).join ((rows_sound slice046_ok).join (rows_sound slice047_ok))))).join (((((rows_sound slice048_ok).join (rows_sound slice049_ok)).join ((rows_sound slice050_ok).join (rows_sound slice051_ok))).join (((rows_sound slice052_ok).join (rows_sound slice053_ok)).join ((rows_sound slice054_ok).join (rows_sound slice055_ok)))).join ((((rows_sound slice056_ok).join (rows_sound slice057_ok)).join ((rows_sound slice058_ok).join (rows_sound slice059_ok))).join (((rows_sound slice060_ok).join (rows_sound slice061_ok)).join ((rows_sound slice062_ok).join ((rows_sound slice063_ok).join (rows_sound slice064_ok)))))))
end Fermat519.NormCert

namespace Fermat519.NormCert

open NumberField

theorem finite_field_coverage {F : Type*} [Field F] [Fintype F] (x : F) (hx : x^19 = 2)
    (hb : Fintype.card F ≤ 8191) :
    ∃ u : ℕ × List ℤ, validNorm u = true ∧ u.1 ≤ Fintype.card F ∧ valAt x u.2 = 0 := by
  obtain ⟨n,hp,hq⟩ := FiniteField.card F (ringChar F)
  let f := (n:ℕ).pred
  have hpow : Fintype.card F = (ringChar F) ^ (f+1) := by
    rw [show f + 1 = (n:ℕ) from Nat.succ_pred_eq_of_pos n.pos]
    exact hq
  have hn : ringChar F < 8192 := by
    have h := Nat.le_self_pow (n := (n:ℕ)) n.pos.ne' (ringChar F)
    omega
  obtain ⟨us,_,hvs,hc⟩ := full_coverage (ringChar F) hp hp.two_le hn f (hpow ▸ hb)
  rw [← hpow] at hc
  obtain ⟨u,hu,hb',hz⟩ := covered_root hx hc
  exact ⟨u,hvs u hu,hb',hz⟩

variable {K : Type*} [Field K] [NumberField K]

theorem ideal_coverage {b : 𝓞 K} (hb : b^19 = 2) (P : Ideal (𝓞 K))
    (hP : P ≠ ⊥) (hp : P.IsPrime) (hN : P.absNorm ≤ 8191) :
    ∃ u : ℕ × List ℤ, validNorm u = true ∧ u.1 ≤ P.absNorm ∧ valAt b u.2 ∈ P := by
  letI : P.IsMaximal := hp.isMaximal hP
  letI : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  letI : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP
  letI : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  have hq : P.absNorm = Fintype.card (𝓞 K ⧸ P) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have hx : (Ideal.Quotient.mk P b)^19 = 2 := by rw [← map_pow,hb,map_ofNat]
  obtain ⟨u,hv,hu,hz⟩ := finite_field_coverage (Ideal.Quotient.mk P b) hx (hq ▸ hN)
  have hz' : valAt b u.2 ∈ P := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [valAt_map,hz]
  exact ⟨u,hv,hq.symm ▸ hu,hz'⟩

theorem small_principal (pb : PowerBasis ℚ K) (hd : pb.dim = 19)
    (b : 𝓞 K) (hgen : pb.gen = (b:K)) (hb : b^19 = 2)
    (P : Ideal (𝓞 K)) (hP : P ≠ ⊥) (hp : P.IsPrime) (hN : P.absNorm < 8192) :
    Submodule.IsPrincipal P := by
  obtain ⟨u,hv,hu,hz⟩ := ideal_coverage hb P hP hp (Nat.le_of_lt_succ hN)
  obtain ⟨hpos,hval⟩ := witness_norm pb hd b hgen hb u hv
  exact Fermat519.Field.principal_of_small_element (valAt b u.2) hz (hval.symm ▸ hpos) (hval.symm ▸ hu)
end Fermat519.NormCert

namespace Fermat519.NormCert
open NumberField
variable {K : Type*} [Field K] [NumberField K]

theorem odd_of_span_and_root (hd : Module.finrank ℚ K = 19) {b : 𝓞 K} (hb : b^19=2)
    (hs : SmallSpanModSquares K 8192) : Odd (Nat.card (ClassGroup (𝓞 K))) := by
  obtain ⟨pb,hd',hgen⟩ := basis_of_root hd hb
  exact odd_of_small_principal hs (small_principal pb hd' b hgen hb)

end Fermat519.NormCert
