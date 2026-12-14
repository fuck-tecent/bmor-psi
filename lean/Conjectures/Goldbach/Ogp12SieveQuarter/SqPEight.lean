import Conjectures.Goldbach.Ogp12SieveShift.SsPCrt

namespace Conjectures.Goldbach.Ogp12SieveQuarter_aux
open Conjectures.Goldbach.Ogp12SieveShift_aux
namespace QRay
open SRay Finset GaussianChen
noncomputable section

def parity : ZMod 8 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 8) _

def unit8 (x : Pair 8) := parity (nrm x) ≠ 0

def band8 (x : Pair 8) := parity x.1 ≠ 0 ∧ nrm x = 5

lemma band_unit (x : Pair 8) (hx : band8 x) : unit8 x := by
  rw [unit8,hx.2]
  decide

lemma band_shape (x : Pair 8) (hx : band8 x) : parity x.1 = 1 ∧ parity x.2 = 0 := by
  have h := hx.2
  unfold nrm at h
  have e := congrArg parity h
  rw [map_add,map_pow,map_pow] at e
  have ht : ∀ a b : ZMod 2, a ≠ 0 → a^2+b^2 = parity 5 → a = 1 ∧ b = 0 := by
    decide
  exact ht _ _ hx.1 e

lemma band_mul (x y z t : Pair 8)
    (hx : band8 x) (hy : band8 y) (hz : band8 z) (h : times x y = times z t) : band8 t := by
  obtain ⟨hx₁,hx₂⟩ := band_shape x hx
  obtain ⟨hy₁,_⟩ := band_shape y hy
  obtain ⟨hz₁,hz₂⟩ := band_shape z hz
  have h₁ := congrArg (fun a => parity a.1) h
  change parity (x.1*y.1-x.2*y.2) = parity (z.1*t.1-z.2*t.2) at h₁
  rw [map_sub,map_mul,map_mul,map_sub,map_mul,map_mul,hx₁,hy₁,hx₂,hz₁,hz₂,
    zero_mul,zero_mul,sub_zero,sub_zero,one_mul,one_mul] at h₁
  have h₂ := congrArg nrm h
  rw [nrm_times,nrm_times,hx.2,hy.2,hz.2] at h₂
  exact ⟨h₁.symm.trans_ne one_ne_zero,
    (by decide : ∀ a : ZMod 8, 5*5 = 5*a → a = 5) _ h₂⟩

lemma unit8_inv (x : Pair 8) (hx : unit8 x) : ∃ y : Pair 8, times x y = (1,0) := by
  have h : nrm x * nrm x = 1 :=
    (by decide : ∀ a : ZMod 8, parity a ≠ 0 → a*a = 1) _ hx
  refine ⟨(x.1*nrm x,-x.2*nrm x),?_⟩
  apply Prod.ext
  · simp only [times]
    rw [← h]
    simp only [nrm]
    ring
  · simp only [times]
    ring

lemma unit8_card : Nat.card {x : Pair 8 // unit8 x} = 32 := by
  have h : ((univ : Finset (Pair 8)).filter
    (fun x => parity (nrm x) ≠ 0)).card = 32 := by decide
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  convert! h

lemma band8_card : Nat.card {x : Pair 8 // band8 x} = 8 := by
  have h : ((univ : Finset (Pair 8)).filter
    (fun x => parity x.1 ≠ 0 ∧ nrm x = 5)).card = 8 := by decide
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  convert! h

lemma band_pt (w : GaussianInt) :
    band8 (pt 8 w) ↔ ¬ (2:ℤ) ∣ w.re ∧ gnorm w % 8 = 5 := by
  have h : parity (pt 8 w).1 = (w.re : ZMod 2) := map_intCast parity _
  rw [band8,h,pt_norm,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd,
    show (5:ZMod 8) = ((5:ℕ):ZMod 8) by decide, ZMod.natCast_eq_natCast_iff']
  norm_num

end
end QRay
end Conjectures.Goldbach.Ogp12SieveQuarter_aux
