import Mathlib
import Conjectures.Erdos.MerelTorsionExactImage

namespace MerelProjNorm

lemma bound {Y X Z : Type} [AddCommGroup Y] [AddCommGroup X] [AddCommGroup Z]
    (i : Y →+ X) (q : X →+ Z) (hi : Function.Injective i)
    (hker : ∀ x, q x = 0 ↔ ∃ y, i y = x) :
    Set.encard {x : X | IsOfFinAddOrder x} ≤
      Set.encard {y : Y | IsOfFinAddOrder y} * Set.encard {z : Z | IsOfFinAddOrder z} := by
  let T := {x : X | IsOfFinAddOrder x}
  let A := {y : Y | IsOfFinAddOrder y}
  let B := {z : Z | IsOfFinAddOrder z}
  have hA : 1 ≤ A.encard := Set.one_le_encard_iff_nonempty.mpr
    ⟨0,isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1,Nat.one_pos,one_nsmul _⟩⟩
  have hB : 1 ≤ B.encard := Set.one_le_encard_iff_nonempty.mpr
    ⟨0,isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1,Nat.one_pos,one_nsmul _⟩⟩
  change T.encard ≤ A.encard * B.encard
  by_cases ha : A.encard = ⊤
  · exact le_trans (show T.encard ≤ A.encard by rw [ha]; exact le_top)
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hB (bot_le : (0 : ENat) ≤ A.encard))
  by_cases hb : B.encard = ⊤
  · exact le_trans (show T.encard ≤ B.encard by rw [hb]; exact le_top)
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hA (bot_le : (0 : ENat) ≤ B.encard))
  have h1 : (T ∩ (q.ker : Set X)).encard ≤ (A.encard.toNat : ENat) := by
    rw [ENat.natCast_toNat ha,← hi.encard_image A]
    apply Set.encard_le_encard
    rintro x ⟨hx,he⟩
    obtain ⟨y,rfl⟩ := (hker _).mp he
    obtain ⟨n,hn,ht⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
    exact ⟨y,isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨n,hn,hi (by rw [map_nsmul,ht,map_zero])⟩,rfl⟩
  have h2 : (q '' T).encard ≤ (B.encard.toNat : ENat) := by
    rw [ENat.natCast_toNat hb]
    apply Set.encard_le_encard
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨n,hn,ht⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,by rw [← map_nsmul,ht,map_zero]⟩
  have all := Conjectures.Erdos.MerelTorsionExactImage X Z q A.encard.toNat B.encard.toNat h1 h2
  rw [Nat.cast_mul,ENat.natCast_toNat ha,ENat.natCast_toNat hb] at all
  exact all

end MerelProjNorm
