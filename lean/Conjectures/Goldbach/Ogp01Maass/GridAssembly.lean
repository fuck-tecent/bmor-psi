import Conjectures.Goldbach.Ogp01Maass.PacketModel
import Conjectures.Goldbach.Ogp01Maass.GridWeil
import Conjectures.Goldbach.Ogp01Maass.GridScale
import Conjectures.Goldbach.Ogp01Maass.GridBudget

noncomputable section
namespace MaassReduction.Harcos
open Finset Filter DeltaShift
open scoped ComplexConjugate

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ}
    {K J : ℝ} {p r T R : ℕ} {W G : ℝ → ℝ}

theorem grid_sum (H : Form χ f a)
    (hj : ∀ z : ℂ, 0 < z.im → ‖f z‖ ≤ J) (hc : CuspSpectrum N f K)
    (hR : 4000 ≤ R) (hp : 0 < p) (hr : 0 < r)
    (hW : N*r ≤ R^254 ∧ Model f r R J K (packet a T r W))
    (hG : N*p ≤ R^254 ∧ Model f p R J K (packet a T p G))
    {b : ℤ} (hb : b ≠ 0) (hD : (r+p)*T + b.natAbs ≤ 6*R^430) :
    ‖∫ x in (0:ℝ)..1, MaassMode.e (-(b:ℝ)*x) *
        (packet a T r W x * conj (packet a T p G x))‖ ≤ (R:ℝ)^394 := by
  obtain ⟨c,he,heval⟩ := grid_identity a T p r b W G _ hD
  have hu := model_uniform hj hr hW.2
  have hv := model_uniform hj hp hG.2
  have h1 : 1 ≤ (R:ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  rw [he]
  refine grid_budget hR hb (le_trans (Nat.le_add_left _ _) hD) le_rfl c ?_ ?_
  · intro q m _
    rw [heval,gridSample,norm_mul,phase_norm,one_mul,norm_mul,Complex.norm_conj]
    exact (mul_le_mul (hu _) (hv _) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  intro q hq hl hq' hnd
  obtain ⟨u',heu,hsu⟩ := model_spectrum H hc hr hW.1 hW.2 hq hl hq'
  obtain ⟨v',hev,hsv⟩ := model_spectrum H hc hp hG.1 hG.2 hq hl hq'
  rw [heval]
  have h := mixed_average hq hnd (one_le_pow₀ h1 (n := 216)) (by positivity : 0 ≤ (R:ℝ)^259)
    (u := fun m : ℕ => packet a T r W (-(m:ℝ)/q))
    (v := fun m : ℕ => packet a T p G (-(m:ℝ)/q))
    (fun _ => hu _) (fun _ => hv _) heu hev hsu hsv
  rw [← pow_add,show 216+216 = (432:ℕ) from rfl] at h
  exact h.trans (prime_budget (by exact_mod_cast hR) (by exact_mod_cast hl.le))

def PacketInput : Prop :=
  ∀ {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ},
    Form χ f a → Normalized f a → MaassMode.LinearSecond a → Synthesis N f a

def CuspInput : Prop :=
  ∀ {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ},
    Form χ f a → ∃ K : ℝ, 0 < K ∧ CuspSpectrum N f K

theorem positive_of_grid (ha : PacketInput) (hz : CuspInput) : Positive := by
  intro N χ f a H hnorm h2 D
  obtain ⟨J,hJ⟩ := MaassMode.globalBound H.level H.smooth.continuousOn H.modular
  obtain ⟨K,hK,hc⟩ := hz H
  have hj : 0 < J := by
    obtain ⟨z,hz',hne⟩ := H.nonzero
    exact (norm_pos_iff.mpr hne).trans_le (hJ z hz')
  obtain ⟨k,L,hs⟩ := ha H hnorm h2 D J K hj hK
  refine ⟨1,one_pos,k,?_⟩
  filter_upwards [grid_scale (max L 4000)] with U hu M hm hk T p r hp hr _ b hb hb' W G hw hg hw' hg'
  obtain ⟨R,hR,hlo,hhi⟩ := hu
  obtain ⟨hl,hR'⟩ := max_le_iff.mp hR
  have hd : (r+p)*T + b.natAbs ≤ 6*R^430 := by
    have hb'' : (b.natAbs:ℝ) ≤ U := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos hb]
      exact hb'
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    linarith only [hr.2.2.2.2,hp.2.2.2.2,hb'',hhi]
  rw [packet_identity,one_mul]
  exact (grid_sum H hJ hc hR' hp.1.pos hr.1.pos
    (hs R hl U M hlo hhi hm hk T r hr W hw hw')
    (hs R hl U M hlo hhi hm hk T p hp G hg hg') hb.ne' hd).trans
    (grid_price (by omega) hp.1.pos hr.1.pos hm hlo)

end MaassReduction.Harcos
end
