import Conjectures.Goldbach.Ogp12FactorWeighted.FwPMask
import Conjectures.Goldbach.Ogp12FiWeighted.ConicLifts

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
namespace PDisp
open Finset
noncomputable section

open Conjectures.Goldbach.Ogp12FiWeighted_aux

theorem circleBound : CircleBound := by
  intro q _ a ha c
  let S := (range q ×ˢ range q).filter fun i => Nat.ModEq q (c.val * form i.1 i.2) a
  have hb : S.card ≤ q.divisors.card ^ 3 * q := by
    have h := mask_lifts (h := 1) (m := c.val) (Nat.pos_of_ne_zero (NeZero.ne q)) (one_dvd q)
      ha (0,0) (show S ⊆ range q ×ˢ range q from filter_subset _ _)
      (fun _ hi => (mem_filter.mp hi).2) (fun i _ => by simp [Nat.ModEq, Nat.mod_one])
    simpa only [mul_one] using h
  refine le_trans (card_le_card_of_injOn (fun x : V q => (x.1.val, x.2.val)) ?_ ?_) hb
  · intro x hx
    have he := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr x.1.val_lt, mem_range.mpr x.2.val_lt⟩, ?_⟩
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa [form, N, mul_comm c] using he
  · intro x _ y _ he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    exact Prod.ext (ZMod.val_injective q h₁) (ZMod.val_injective q h₂)

end
end PDisp
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
