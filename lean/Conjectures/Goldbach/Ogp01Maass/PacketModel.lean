import Conjectures.Goldbach.Ogp01Maass.CuspSpectrum
import Conjectures.Goldbach.Ogp01Maass.GridIdentity

noncomputable section
namespace MaassReduction.Harcos
open Finset

-- A finite approximation by horizontal translates of the form.
-- The two bounds pay respectively for a point sample and for its inverse Fourier expansion.
def Model (f : ℂ → ℂ) (r R : ℕ) (J K : ℝ) (P : ℝ → ℂ) : Prop :=
  ∃ (s : Finset ℕ) (z c : ℕ → ℂ), (∀ i ∈ s, 0 < (z i).im) ∧
    (∀ x : ℝ, ‖P (-x) - ∑ i ∈ s, c i * f (r*((x:ℂ) + z i))‖ ≤ 1) ∧
    1 + (∑ i ∈ s, ‖c i‖ * J) ≤ (R:ℝ)^216 ∧
    ∀ q : ℕ, 0 < q → q ≤ R^257 → (∑ i ∈ s, ‖c i‖ * (K * cost q r (z i))) ≤ (R:ℝ)^259

def Synthesis (N : ℕ) (f : ℂ → ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ D : ℕ → ℝ, ∀ J K : ℝ, 0 < J → 0 < K → ∃ k L : ℕ, ∀ R : ℕ, L ≤ R →
    ∀ U M : ℝ, (R:ℝ)^430 ≤ U → U ≤ 2*(R:ℝ)^430 → 1 ≤ M → M^k ≤ U →
    ∀ T r : ℕ, Dilation N M U T r → ∀ W : ℝ → ℝ, Test D M U W →
    (∀ n : ℕ, T < n → W (r*n) = 0) →
    N*r ≤ R^254 ∧ Model f r R J K (packet a T r W)

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ}
  {P : ℝ → ℂ} {r R : ℕ} {J K : ℝ}

lemma model_uniform (hj : ∀ z : ℂ, 0 < z.im → ‖f z‖ ≤ J)
    (hr : 0 < r) (h : Model f r R J K P) (x : ℝ) : ‖P x‖ ≤ (R:ℝ)^216 := by
  obtain ⟨s,z,c,hz,hx,hc,_⟩ := h
  have he := hx (-x)
  rw [neg_neg] at he
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add he ?_).trans hc)
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply hj
  have hp := hz i hi
  simp
  positivity

theorem model_spectrum (H : Form χ f a) (hc : CuspSpectrum N f K)
    (hr : 0 < r) (hn : N*r ≤ R^254) (h : Model f r R J K P)
    {q : ℕ} (hq : q.Prime) (hl : R^254 < q) (hu : q ≤ R^257) :
    ∃ v : ℕ → ℂ, (∀ m : ℕ, ‖P (-(m:ℝ)/q) - v m‖ ≤ 1) ∧ Spectrum q v ((R:ℝ)^259) := by
  obtain ⟨s,z,c,hz,hx,_,hw⟩ := h
  let F (i m : ℕ) := f (r*((m:ℂ)/q+z i))
  have hs := spectrum_sum (s := s) (c := c) (F := F) (B := fun i => K * cost q r (z i))
    (fun i hi => atom_spectrum H hc hq (hn.trans_lt hl) hr (hz i hi))
  obtain ⟨d,hd,he⟩ := hs
  refine ⟨_,?_,d,hd.trans (hw q hq.pos hu),he⟩
  intro m
  simpa only [F,Complex.ofReal_div,Complex.ofReal_natCast,neg_div] using hx ((m:ℝ)/q)

end MaassReduction.Harcos
end
