import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevGauss

namespace KawadaWooley.QuarticShift
noncomputable section

/-- Primitive coordinates for two ordered columns of a bilinear quartic sum. -/
def coords (x y : ℕ) : ℕ × ℕ × ℕ :=
  let g := x.gcd y
  (g,x/g,y/g-x/g)

theorem coords_spec {x y : ℕ} (hx : 0 < x) (hxy : x < y) :
    let (g,n,l) := coords x y
    0 < g ∧ 0 < n ∧ 0 < l ∧ n.Coprime l ∧
      g*n=x ∧ g*(n+l)=y ∧ x^4+(g^4*l)*dividedDiff n l=y^4 := by
  let g := x.gcd y
  let n := x/g
  let m := y/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have hx' : g*n=x := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hy' : g*m=y := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hn : 0 < n := Nat.div_pos (Nat.le_of_dvd hx (Nat.gcd_dvd_left ..)) hg
  have hnm : n < m := by
    by_contra! hc
    have hh := Nat.mul_le_mul_left g hc
    omega
  have hh : n+(m-n)=m := Nat.add_sub_of_le hnm.le
  have hc : n.Coprime m := Nat.coprime_div_gcd_div_gcd hg
  change 0 < g ∧ 0 < n ∧ 0 < m-n ∧ n.Coprime (m-n) ∧ g*n=x ∧ g*(n+(m-n))=y ∧ _
  refine ⟨hg,hn,Nat.sub_pos_of_lt hnm,(Nat.coprime_sub_self_right hnm.le).mpr hc,hx',by rwa [hh],?_⟩
  change x^4+(g^4*(m-n))*dividedDiff n (m-n)=y^4
  calc _ = g^4*(n^4+(m-n)*dividedDiff n (m-n)) := by rw [←hx',mul_pow]; ring
       _ = g^4*(n+(m-n))^4 := by rw [shifted_fourth]
       _ = y^4 := by rw [hh,←mul_pow,hy']

theorem coords_injective {x y x' y' : ℕ} (hx : 0 < x) (hy : x < y)
    (hx' : 0 < x') (hy' : x' < y') (h : coords x y=coords x' y') :
    x=x' ∧ y=y' := by
  have h₁ := coords_spec hx hy
  have h₂ := coords_spec hx' hy'
  generalize he : coords x y = t at h₁ h
  rw [←h] at h₂
  rcases t with ⟨g,n,l⟩
  exact ⟨h₁.2.2.2.2.1.symm.trans h₂.2.2.2.2.1,h₁.2.2.2.2.2.1.symm.trans h₂.2.2.2.2.2.1⟩

end
end KawadaWooley.QuarticShift
