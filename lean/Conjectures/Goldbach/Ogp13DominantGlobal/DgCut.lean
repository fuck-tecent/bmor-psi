import Conjectures.Goldbach.Ogp13DominantGlobal.DgCond
import Conjectures.Goldbach.Ogp13DominantGlobal.DgHeight
import Conjectures.Goldbach.Ogp13DominantGlobal.DgError
import Conjectures.Goldbach.Ogp13DominantGlobal.DgLower

namespace DG
open OG

def Dominates (H : ℕ × List ℤ → ℕ) (B : ℕ × ℕ → ℕ) : Prop :=
  ∀ (p : Cert) (K m t : ℕ) (ρ : ℝ) (a w : Fin m → ℂ)
    (b : Fin t → Polynomial ℂ) (y : Fin t → ℂ) (f : ℕ → ℂ),
    0 < p.1 → 0 < p.2.1.length → 4 ≤ p.2.2 → H (p.1,p.2.1) ≤ p.2.2 →
    0 < m → m ≤ K → t ≤ K → AP.Sep w → Block K f ρ a w b y →
    Tight p K ρ a w b y → ∀ n > B (K,p.2.2), ‖expSum y b n‖ < ρ^n * ‖AP.powerSum a w n‖

private theorem gap {D : ℕ} {ρ x : ℝ} (h : 4 ≤ D)
    (hg : (D:ℝ)*x < ((D-2:ℕ):ℝ)*ρ) : x ≤ ρ*(1-2/(D:ℝ)) := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
  rw [Nat.cast_sub (by omega : 2 ≤ D), Nat.cast_ofNat] at hg
  apply (mul_le_mul_iff_right₀ hd).mp
  calc
    (D:ℝ) * x ≤ ((D:ℝ)-2)*ρ := hg.le
    _ = (D:ℝ) * (ρ*(1-2/(D:ℝ))) := by field_simp

set_option maxHeartbeats 600000 in
theorem cut (hp : APos.PowerEstimate) :
    ∃ H : ℕ × List ℤ → ℕ, ∃ B : ℕ × ℕ → ℕ, Computable H ∧ Computable B ∧ Dominates H B := by
  obtain ⟨H,hH,hfield⟩ := fieldBound
  obtain ⟨L,hL,hl⟩ := lower hp
  obtain ⟨U,hU,hu⟩ := error
  refine ⟨H, fun x => L x + U x,hH, Primrec.nat_add.to_comp.comp hL hU, ?_⟩
  intro p K m t ρ a w b y f hs hc hD hcap hm hmk ht hsep hblock hT n hn
  obtain ⟨hr,_,_,_,haw,hby,_⟩ := hblock
  obtain ⟨hf,hg⟩ := hT
  obtain ⟨F,fieldF,nF,σ,A,W,he,hdisc,hmap⟩ := hfield p.1 p.2.1 a w hs hc
    (fun i => ⟨(hf i).1,(hf i).2.1⟩)
  have hcap' : (H (p.1,p.2.1) : ℝ) ≤ (p.2.2:ℝ) := Nat.cast_le.mpr hcap
  have hlow := hl K p.2.2 m hm hmk hD a w hsep (fun i => (haw i).2)
    (fun i => (hf i).2.2) ⟨F,fieldF,nF,σ,A,W,he.trans hcap,hdisc.trans hcap',
      fun i => ⟨(hmap i).1,(hmap i).2.1,(hmap i).2.2.1.trans hcap',
        (hmap i).2.2.2.trans hcap'⟩⟩ n ((Nat.le_add_right _ _).trans_lt hn)
  have herr := hu K p.2.2 n t ρ y b hr hD ht
    (fun i => ⟨gap hD (hg i).1, (hby i).2.2.2,
      fun j hj => ((hg i).2 ⟨j,hj⟩).le⟩) ((Nat.le_add_left _ _).trans_lt hn)
  exact herr.trans_le (mul_le_mul_of_nonneg_left hlow (pow_pos hr n).le)

end DG
