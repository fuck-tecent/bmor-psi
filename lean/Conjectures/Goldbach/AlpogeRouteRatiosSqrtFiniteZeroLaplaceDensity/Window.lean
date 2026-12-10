import Conjectures.Goldbach.GmDirichletZeroCount
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.GrhLogDeriv
/- Levent Alpöge's public Dirichlet zero-count formalization GmDirichletZeroCount
(blob e8e5b889), DirichletCountIdentity.mem_dirZeros_iff, gives the finite window. -/
namespace ZeroLaplace
open Complex Set
open Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity
open Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.GrhLogDeriv
open scoped Classical
noncomputable section

def point (u y : ℝ) : ℂ := ((1/2+u:ℝ):ℂ)+(y:ℂ)*I
def parity {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := if χ (-1:ZMod q)=1 then 0 else 1
def mult {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (γ : ℝ) :=
  (analyticOrderAt χ.completedLFunction (point 0 γ)).toNat
def valid {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (R γ : ℝ) : Prop :=
  χ.completedLFunction (point 0 γ)=0 ∧ |γ|≤R
def truncMult {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (R γ : ℝ) :=
  if valid χ R γ then mult χ γ else 0

theorem support_finite {q : ℕ} [NeZero q] (hq : 3≤q) {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) {R : ℝ} (hR : 0≤R) :
    ∃ S : Finset ℝ, ∀ γ ∉ S, truncMult χ R γ = 0 := by
  let S := (dirZeros χ (R+1)).image Complex.im
  refine ⟨S,?_⟩
  intro γ hn
  apply if_neg
  rintro ⟨hz,hy⟩
  have hre : (point 0 γ).re = 1/2 := by simp [point,Complex.mul_re]
  have him : (point 0 γ).im = γ := by simp [point,Complex.mul_im]
  have hne : point 0 γ ≠ 0 := fun h => by rw [h,Complex.zero_re] at hre; norm_num at hre
  have hL : χ.LFunction (point 0 γ) = 0 := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ _ (.inl hne),hz,zero_div]
  apply hn
  refine Finset.mem_image.mpr ⟨point 0 γ,?_,him⟩
  apply (mem_dirZeros_iff (primitive_ne_one hq hp) (by linarith : 0<R+1)).mpr
  exact ⟨by rw [hre]; norm_num,by rw [hre]; norm_num,by rw [him]; linarith,hL⟩

lemma parity_cases {q : ℕ} (χ : DirichletCharacter ℂ q) : parity χ = 0 ∨ parity χ = 1 := by
  unfold parity
  split_ifs <;> simp_all
end
end ZeroLaplace
