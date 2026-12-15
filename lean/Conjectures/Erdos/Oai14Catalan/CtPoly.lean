import Conjectures.Erdos.Oai14Catalan.Prelude

namespace CatalanFour

def poly (g : Bool) (p : ℕ) (a S : ℤ) : ℤ :=
  if g then ((⟨a,S⟩ : GaussianInt)^p).im else a^p + (S-a)^p

lemma poly_mod {A d : ℕ} (g : Bool) (p : ℕ) (S : ℤ) :
    Int.ModEq d (poly g p (↑(A % d)) S) (poly g p (↑A) S) := by
  have h : Int.ModEq d (↑(A % d)) (↑A) := Int.natCast_modEq_iff.mpr (Nat.mod_modEq A d)
  cases g
  · exact (h.pow p).add ((h.sub_left S).pow p)
  let z : GaussianInt := ⟨(A:ℤ),S⟩
  let w : GaussianInt := ⟨((A % d:ℕ):ℤ),S⟩
  have hw : ((d:ℤ):GaussianInt) ∣ z-w := by
    rw [Zsqrtd.intCast_dvd,Zsqrtd.re_sub,Zsqrtd.im_sub]
    exact ⟨Int.modEq_iff_dvd.mp h,show (d:ℤ) ∣ S-S by simp⟩
  have hd := ((Zsqrtd.intCast_dvd (d:ℤ) _).mp
    (hw.trans (sub_dvd_pow_sub_pow z w p))).2
  rw [Zsqrtd.im_sub] at hd
  change Int.ModEq d (w^p).im (z^p).im
  exact Int.modEq_iff_dvd.mpr hd

lemma rhs_mod {d : ℕ} (hd : 0 < d) (z : ℤ) (p k : ℕ) :
    ∃ y : ℕ, y < d ∧ Int.ModEq d ((2:ℤ)^k*z^p) ((2:ℤ)^k*(y:ℤ)^p) := by
  obtain ⟨y,yl,h⟩ := Int.existsUnique_equiv_nat z (show 0 < (d:ℤ) by omega)
  exact ⟨y,by omega,(h.symm.pow p).mul_left _⟩

end CatalanFour
