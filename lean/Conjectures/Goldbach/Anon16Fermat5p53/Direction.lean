import Conjectures.Goldbach.Anon16Fermat5p53.Weighted

namespace F553Half.COverlap
open Fermat553.UnitCert Fermat553.C53
variable {D : Type*} [CommRing D] {b f g t x : D} {k : ℕ}

/- Retain six coefficients at infinity. Squaring a perturbation of
   depth one changes its residue by the Artin-Schreier map. -/
def Dir (b : D) (k : ℕ) (f g t : D) : Prop :=
  2^k*b^12 ∣ f-g*(1+2^k*t)

theorem smallTwo (he : b^53=2) : b^12 ∣ (2:D) := by
  rw [←he]
  exact pow_dvd_pow _ (by decide)

theorem Dir.scale (h : Dir b k f g t) (a : D) : Dir b k (a*f) (a*g) t := by
  unfold Dir
  rw [mul_assoc,←mul_sub]
  exact dvd_mul_of_dvd_right h _

theorem Dir.odd (h : Dir b k f g t) (he : b^53=2) (hk : 0<k) {r : ℕ} (hr : Odd r) :
    Dir b k (f^r) (g^r) t := by
  obtain ⟨a,ha⟩ := (smallTwo he).trans (dvd_pow_self (2:D) hk.ne')
  have hs : 2^k*b^12 ∣ f^2-g^2 := by
    obtain ⟨d,hd⟩ := h
    have hh : f = g+2^k*(g*t+b^12*d) := by linear_combination hd
    obtain ⟨c,hc⟩ := smallTwo he
    let w := g*t+b^12*d
    refine ⟨w*(c*g+a*w),?_⟩
    change f=g+2^k*w at hh
    rw [hh]
    linear_combination 2^k*w*g*hc + 2^k*w^2*ha
  obtain ⟨l,rfl⟩ := hr
  rw [pow_succ,pow_succ,pow_mul,pow_mul]
  have hh : 2^k*b^12 ∣ (f^2)^l-(g^2)^l :=
    hs.trans (sub_dvd_pow_sub_pow _ _ _)
  unfold Dir
  convert dvd_add (dvd_mul_of_dvd_left hh f) (dvd_mul_of_dvd_right h ((g^2)^l)) using 1
  ring

theorem Dir.sqDeep (h : Dir b (k+1) f g t) (he : b^53=2) (hk : 0<k) :
    Dir b (k+1+1) (f^2) (g^2) t := by
  obtain ⟨d,hd⟩ := h
  let w := g*t+b^12*d
  have hh : f=g+2^(k+1)*w := by unfold w;linear_combination hd
  obtain ⟨a,ha⟩ := (smallTwo he).trans (dvd_pow_self (2:D) hk.ne')
  refine ⟨g*d+a*w^2,?_⟩
  rw [hh,pow_succ,pow_succ]
  unfold w
  linear_combination 4*2^k*(g*t+b^12*d)^2*ha

theorem dir_rise (h : f=g*(1+2*x)) (he : b^53=2) (n : ℕ) :
    Dir b (n+1) (f^(2^n)) (g^(2^n)) (if n=0 then x else x+x^2) := by
  cases n with
  | zero => exact ⟨0,by simp [h]⟩
  | succ n =>
    simp only [Nat.succ_ne_zero,ite_false]
    induction n with
    | zero => exact ⟨0,by rw [h];norm_num;ring⟩
    | succ n ih =>
      rw [pow_succ (2:ℕ) (n+1),pow_mul,pow_mul]
      exact ih.sqDeep he (by omega)

theorem dir_start {u : D} (he : b^53=2) (hu : 2 ∣ u-1) :
    Dir b k (-5-b^2*(5+2^k*u)) (-5-b^2*5) (mask b false) := by
  obtain ⟨v,hv⟩ := hu
  obtain ⟨c,hc⟩ := smallTwo he
  refine ⟨5+c*(2*b^2+5*(b^4+b^6+b^8+b^10)-b^2*v),?_⟩
  simp only [mask,Bool.false_eq_true,ite_false]
  linear_combination -b^2*2^k*hv + 2^k*(2*b^2+5*(b^4+b^6+b^8+b^10)-b^2*v)*hc

theorem mask_as (he : b^53=2) :
    b^12 ∣ mask b true + mask b true^2 - mask b false := by
  obtain ⟨c,hc⟩ := smallTwo he
  simp only [mask,Bool.false_eq_true,ite_false,ite_true]
  refine ⟨1+b^4+b^8+c*(b^8+b^10+b^12+b^14+b^16+b^18),?_⟩
  linear_combination (b^8+b^10+b^12+b^14+b^16+b^18)*hc

theorem dir_recover (hb : Prime b) (he : b^53=2) (hx : b ∣ x)
    (hu : ∀ d : D, ¬b ∣ d → IsUnit d) (n : ℕ)
    (h : b^12 ∣ (if n=0 then x else x+x^2) - mask b false) :
    ∃ m : Bool, b^12 ∣ x-mask b m := by
  split at h
  · exact ⟨false,h⟩
  have hd : b ∣ mask b true := by
    exact ⟨b+b^5+b^7+b^9,by simp only [mask,ite_true];ring⟩
  have hn : ¬ b ∣ 1+(x+mask b true) := by
    intro hh
    exact hb.not_dvd_one (by simpa using dvd_sub hh (dvd_add hx hd))
  obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp (hu _ hn)
  refine ⟨true,?_⟩
  have hp := dvd_mul_of_dvd_left (dvd_sub h (mask_as he)) a
  convert hp using 1
  linear_combination -(x-mask b true)*ha

theorem mask_impossible [IsDomain D] (hb : Prime b) (he : b^53=2)
    {s : D} (hf : f=s^2*(1+2*x))
    (hp : ∀ m : Bool, ∃ i, i ≤ 31 ∧ Gap b i (f*probe b m))
    (hm : ∃ m : Bool, b^12 ∣ x-mask b m) : False := by
  obtain ⟨m,y,hy⟩ := hm
  obtain ⟨i,hi,hg⟩ := hp m
  apply ((hg.shift (w := s^2) ?_).no_square hb he (by omega) s rfl)
  apply (pow_dvd_pow b (show 2*i+2 ≤ 53+12 by omega)).trans
  rw [pow_add,he,hf,probe]
  obtain ⟨c,hc⟩ := smallTwo he
  refine ⟨-s^2*(y+c*(mask b m+x*mask b m)),?_⟩
  linear_combination -2*s^2*hy - 2*s^2*(mask b m+x*mask b m)*hc

end F553Half.COverlap
