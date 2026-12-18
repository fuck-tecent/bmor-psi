import Conjectures.Goldbach.FctQuartic.FormSound
import Conjectures.Goldbach.FctQuartic.FormDone
import Conjectures.Goldbach.FctQuartic.Part5Small
import Conjectures.Goldbach.FctQuartic.Gauss

namespace Quartic.Grid
open FctQuarticProof Forms

def sign (g : Bool) : ℤ := if g then -1 else 1

def form (g : Bool) (a b : ℤ) : ℤ :=
  7*a^6+sign g*35*a^4*b^2+21*a^2*b^4+sign g*b^6


lemma seventh (w : GaussianInt) : (w^7).im = w.im * form true w.re w.im := by
  simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul,form,sign];norm_num
  ring

lemma split7 {g : Bool} {a b y : ℤ} (hc : IsCoprime a b) (he : b * form g a b = y^2) :
    ∃ c s : ℤ, (c = -1 ∨ c = 7 ∨ c = 1 ∨ c = -7) ∧ b = c*s^2 := by
  have hp : Prime (7:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hg (d : ℤ) (hd : d ∣ form g a b) (hb : d ∣ b) : d ∣ 7 := by
    have hh : IsCoprime d (a^6) := (hc.symm.of_isCoprime_of_dvd_left hb).pow_right
    apply hh.dvd_of_dvd_mul_right
    convert dvd_add hd (dvd_mul_of_dvd_left hb (-sign g*35*a^4*b-21*a^2*b^3-sign g*b^5)) using 1
    unfold form;ring
  have hs (hd : 7 ∣ form g a b) : 7 ∣ b := by
    have hh : 7 ∣ sign g*b^6 := by
      convert dvd_sub hd (dvd_mul_right (7:ℤ) (a^6+sign g*5*a^4*b^2+3*a^2*b^4)) using 1
      unfold form;ring
    apply hp.dvd_of_dvd_pow (n:=6)
    cases g <;> simpa [sign] using hh
  rw [mul_comm] at he
  rcases signed_split hp hg hs he with ⟨_,s,h|h⟩|⟨_,s,h|h⟩
  · exact ⟨1,s,by norm_num,by rw [h,one_mul]⟩
  · exact ⟨-1,s,by norm_num,by rw [h,neg_one_mul]⟩
  · exact ⟨7,s,by norm_num,h⟩
  · exact ⟨-7,s,by norm_num,by rw [h,neg_mul]⟩

def limit (g : Bool) : ℕ := if g then 1048576 else 1157721

lemma checked (g : Bool) (c : ℤ) (s : ℕ) (hc : c = -1 ∨ c = 7 ∨ c = 1 ∨ c = -7)
    (hs : 0 < s) (hb : c.natAbs*s^2 ≤ limit g) (hp : g = false → 0 < c) :
    row g (decide (c < 0)) c.natAbs s := by
  cases g
  · have := hp rfl
    rcases hc with rfl|rfl|rfl|rfl
    · omega
    · exact okF007 s hs hb
    · exact okF001 s hs hb
    · omega
  rcases hc with rfl|rfl|rfl|rfl
  · exact okF111 s hs hb
  · exact okF107 s hs hb
  · exact okF101 s hs hb
  · exact okF117 s hs hb

lemma value_eq (g : Bool) (a c s : ℤ) :
    value g (decide (c < 0)) c.natAbs s.natAbs a.natAbs =
      c * form g a (c*s^2) := by
  have hh : (if decide (c < 0) then -|c| else |c|) = c := by
    by_cases h : c < 0
    · simp [h,abs_of_neg h]
    simp [h,abs_of_nonneg (le_of_not_gt h)]
  rw [value,Int.natCast_natAbs,Int.natCast_natAbs,Int.natCast_natAbs,hh,sq_abs,mul_pow,sq_abs]
  rcases abs_choice a with h|h <;> rw [h] <;> cases g <;> simp only [form,sign,ite_true,Bool.false_eq_true,ite_false] <;> ring

lemma descent {a b y : ℤ} {g : Bool} (hc : IsCoprime a b)
    (hy : 1 < y) (he : b * form g a b = y^2) (ho : Odd (a.natAbs^2+b.natAbs^2))
    (ha : a.natAbs ≠ 0) (ha' : a.natAbs < width g) (hb' : b.natAbs ≤ limit g)
    (hp : g = false → 0 < b) : False := by
  have hb : b ≠ 0 := by
    intro h
    rw [h,zero_mul] at he
    exact (pow_ne_zero 2 (by omega : y ≠ 0)) he.symm
  obtain ⟨c,s,hc',hs⟩ := split7 hc he
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs;contradiction
  have hs' : b.natAbs = c.natAbs*s.natAbs^2 := by rw [hs,Int.natAbs_mul,Int.natAbs_pow]
  have hm := checked g c s.natAbs hc' (Int.natAbs_pos.mpr hs0) (hs' ▸ hb') (by
    intro hg
    have hh := hp hg
    rw [hs] at hh
    exact pos_of_mul_pos_left hh (sq_nonneg s))
  obtain ⟨u,hu⟩ := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show s^2 ∣ y^2 by rw [←he,hs]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hu0 : u ≠ 0 := by intro h;rw [h,mul_zero] at hu;omega
  have hv : c * form g a b = u^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hs0)
    calc
      _ = b * form g a b := by rw [hs];ring
      _ = _ := by rw [he,hu,mul_pow]
  have cp : IsCoprime a s :=
    hc.of_isCoprime_of_dvd_right (by rw [hs,sq];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_eq_natAbs] at cp
  have hpar : (a.natAbs+s.natAbs) % 2=1 := by
    have h1 : c.natAbs % 2=1 := by rcases hc' with rfl|rfl|rfl|rfl <;> decide
    have h2 (n : ℕ) : n^2 % 2=n % 2 := by
      rw [sq,Nat.mul_mod];rcases Nat.mod_two_eq_zero_or_one n with h|h <;> rw [h] <;> decide
    rw [Nat.odd_iff,Nat.add_mod,h2,h2,hs',Nat.mul_mod,h1,h2,one_mul,Nat.mod_mod] at ho
    rwa [Nat.add_mod]
  apply excluded ha (Int.natAbs_pos.mpr hu0).ne' cp _ hpar ha' hm
  rw [value_eq,← hs,hv,Int.natCast_natAbs,sq_abs]

lemma gaussian {a b y : ℤ} (hc : IsCoprime a b)
    (hy : 1 < y) (he : b * form true a b = y^2)
    (hn : 1 < a.natAbs^2+b.natAbs^2)
    (ho : Odd (a.natAbs^2+b.natAbs^2)) (hw : a.natAbs^2+b.natAbs^2 ≤ 2^40) : False := by
  have hb : b ≠ 0 := by
    intro h
    rw [h,zero_mul] at he
    exact (pow_ne_zero 2 (by omega : y ≠ 0)) he.symm
  have ha : a.natAbs ≠ 0 := by
    intro h
    rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_eq_natAbs,h,Nat.gcd_zero_left] at hc
    rw [h,hc] at hn
    norm_num at hn
  have ha' : a.natAbs < 1048576 := by
    by_contra! h
    have h' := Nat.pow_le_pow_left h 2
    have := pow_pos (Int.natAbs_pos.mpr hb) 2
    norm_num at h';omega
  have hb' : b.natAbs ≤ 1048576 := by
    by_contra! h
    have h' := Nat.pow_le_pow_left h 2
    exact (by decide : 2^40 < (Nat.succ 1048576)^2).not_ge (h'.trans (by omega))
  exact descent hc hy he ho ha ha' hb' (by simp)

lemma sum7 {x y z : ℕ} (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z)
    (he : x^2+y^4=z^7) : False := by
  have h := (sum_bound hx hy hz hxy hxz hyz he le_rfl).1
  have hw : z ≤ 2^40 := (Nat.pow_le_pow_iff_left (by decide : 7 ≠ 0)).mp
    (by rw [← pow_mul]; exact h)
  obtain ⟨w,hr,hi,hn⟩ := gauss_coords hx hy hz hxy (by decide) le_rfl he
  have hc := gaussian_coprime w 7 (by decide) (by rw [hr,hi];exact (hxy.cast (R:=ℤ)).pow_right)
  exact gaussian hc (by omega : 1 < (y:ℤ)) ((seventh w).symm.trans hi)
    (by omega) (hn.symm ▸ sum_odd (by decide) hxy he) (by omega)

end Quartic.Grid
