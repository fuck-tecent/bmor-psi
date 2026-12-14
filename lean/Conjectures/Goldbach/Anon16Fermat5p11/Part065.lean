import Conjectures.Goldbach.Anon16Fermat5p11.Part056
import Conjectures.Goldbach.Anon16Fermat5p11.Part058

noncomputable section
namespace F511Quintic
open F511Field F511Half Polynomial NumberField Module
open scoped NumberField
local instance hir : Fact (Irreducible f) := ⟨f_irreducible⟩
abbrev K := AdjoinRoot f
abbrev O := 𝓞 K
def B : K := AdjoinRoot.root f

theorem degree : finrank ℚ K = 5 :=
  (AdjoinRoot.powerBasis f_monic.ne_zero).finrank.trans
    ((AdjoinRoot.powerBasis_dim f_monic.ne_zero).trans f_deg)

theorem B_eq : B^5 + 3025*B^4 + 175*121^2*B^3 + 500*121^3*B^2 +
    625*121^4*B + 3125*11^9 = 0 := by
  have h : AdjoinRoot.mk f f = 0 := AdjoinRoot.mk_self
  change AdjoinRoot.mk f (X^5+3025*X^4+175*121^2*X^3+500*121^3*X^2+625*121^4*X+3125*11^9) = 0 at h
  simp only [map_add,map_mul,map_pow,map_ofNat,AdjoinRoot.mk_X] at h
  exact h

theorem B_ne : B ≠ 0 := by
  intro e
  have h := B_eq
  rw [e] at h
  norm_num at h

theorem B_int : IsIntegral ℤ B := by
  refine ⟨fZ, fZ_monic, ?_⟩
  simpa only [fZ,eval₂_add,eval₂_mul,eval₂_ofNat,eval₂_pow,eval₂_X] using B_eq

def beta : O := ⟨B,B_int⟩
def T : K := 2 + 605 / B
theorem T_eq : g T = 0 := by
  unfold g T
  field_simp [B_ne]
  linear_combination 11 * B_eq

def gZ : ℤ[X] := X^5+X^4-4*X^3-3*X^2+3*X+1
theorem gZ_monic : gZ.Monic := by unfold gZ; monicity!
theorem gZ_degree : gZ.natDegree = 5 := by unfold gZ; compute_degree!

theorem T_int : IsIntegral ℤ T := by
  refine ⟨gZ,gZ_monic,?_⟩
  simpa only [g,gZ,eval₂_add,eval₂_mul,eval₂_pow,eval₂_sub,eval₂_ofNat,eval₂_one,eval₂_X] using T_eq

def theta : O := ⟨T,T_int⟩
theorem theta_eq : g theta = 0 := by
  apply Subtype.ext
  change g T = 0
  exact T_eq

theorem Btheta : B * (T - 2) = 605 := by
  unfold T
  rw [add_sub_cancel_left,mul_div_cancel₀ _ B_ne]

theorem lift (r : ℝ) (hr : F511Signature.f r = 0) : ∃ ρ : K →+* ℝ, ρ T = r := by
  have h2 : r-2 ≠ 0 := by
    intro he
    have hh := sub_eq_zero.mp he
    rw [hh] at hr
    norm_num [F511Signature.f] at hr
  have hF : f.eval₂ (Rat.castHom ℝ) (605 / (r-2)) = 0 := by
    simp only [f,eval₂_add,eval₂_pow,eval₂_mul,eval₂_X,eval₂_ofNat]
    field_simp [h2]
    unfold F511Signature.f at hr
    linear_combination (3125*11^9)*hr
  let ρ := AdjoinRoot.lift (Rat.castHom ℝ) (605/(r-2)) hF
  have hB : ρ B = 605/(r-2) := AdjoinRoot.lift_root hF
  refine ⟨ρ,?_⟩
  rw [T,map_add,map_ofNat,map_div₀,map_ofNat,hB]
  field_simp
  ring

theorem places_exist :
    ∃ P : Places K, Ordered P T ∧ ∀ i, signs P (product T i) = signBits i :=
  places lift

end F511Quintic
