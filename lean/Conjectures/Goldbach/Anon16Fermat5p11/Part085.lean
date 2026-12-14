import Conjectures.Goldbach.Anon16Fermat5p11.Part080
import Conjectures.Goldbach.Anon16Fermat5p11.Part048
import Conjectures.Goldbach.Anon16Fermat5p11.Part067

namespace F511Half
open Polynomial

def NearInput : Prop := ∀ {m : ℕ} {A B : ℚ[X]}, 1 ≤ m → A.Monic → 1 ≤ A.natDegree →
  A.natDegree ≤ 2 → A ∣ f-B^2 → Shape m A →
  IsSquare (AdjoinRoot.mk f ((-1)^A.natDegree * A))

def TerminalInput : Prop := ∀ {A B : ℚ[X]}, A.Monic → A ∣ f-B^2 → EndShape A → False

def IntegralInput : Prop := ∀ {x y : ℚ}, 0 < x → y^2 = f.eval x →
  (∃ a b : ℤ, Odd a ∧ (a:ℚ)*x=b ∧ (4 ∣ b-2*a ∨ 4 ∣ b-a)) → False

theorem Shape.positive {m : ℕ} {A : ℚ[X]} (h : Shape m A) : 1 ≤ A.natDegree := by
  obtain ⟨ha,a,c,d,h1,h2,h3,h4⟩ := h
  have hc : c ≠ 0 := by intro he; simp [he] at h2
  have hi : A.coeff 1 ≠ 0 := by
    intro he
    rw [he,mul_zero] at h3
    exact (by positivity : A.coeff 0 * (c:ℚ) * 2^(2*m) ≠ 0) h3.symm
  exact le_natDegree_of_ne_zero hi

theorem EndShape.scale {A : ℚ[X]} (h : EndShape A) {z : ℚ} (hz : z ≠ 0) :
    EndShape (C z * A) := by
  obtain ⟨hd,a,b,c,ha,h1,h2⟩ := h
  refine ⟨by rw [natDegree_C_mul hz,hd],a,b,c,ha,?_,?_⟩
  · simp only [coeff_C_mul]
    linear_combination z*h1
  · simp only [coeff_C_mul]
    linear_combination z*h2

theorem excludes_near (hn : NearInput) (ht : TerminalInput) {m : ℕ} {A B : ℚ[X]}
    (hm : 1 ≤ m) (hA : A.Monic) (hd : A.natDegree ≤ 2)
    (hp : A ∣ f-B^2) (h : Shape m A) : False := by
  induction m using Nat.strong_induction_on generalizing A B with
  | ind m ih =>
    have hlo := h.positive
    let w := (-1:ℚ[X])^A.natDegree * A
    have he : w = C ((-1:ℚ)^A.natDegree)*A := by simp [w]
    have hw : Shape m w := he ▸ h.scale (by positivity : (-1:ℚ)^A.natDegree ≠ 0)
    have hdw : w.natDegree = A.natDegree := by rw [he,natDegree_C_mul (by positivity)]
    have hs : IsSquare (AdjoinRoot.mk f w) := hn hm hA hlo hd hp h
    have hwd : w.natDegree ≤ 2 := hdw.trans_le hd
    obtain ⟨P,Q,S,hq,hp',hdq,he',hdv,hs',hps⟩ :=
      halve f_monic f_deg f_irreducible hA hlo hd
        (show A ∣ w from dvd_mul_left _ _) hdw hp hs (hw.not_square hwd)
    have hstep := bridge hm hw hwd hq (by omega : P.natDegree ≤ 3) hdq he' hdv hs' hps
    let z := Q.leadingCoeff⁻¹
    have hz : z ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hq)
    have hmQ : (C z * Q).Monic := by rw [mul_comm]; exact monic_mul_leadingCoeff_inv hq
    have hdQ : (C z * Q).natDegree ≤ 2 := (natDegree_C_mul_le _ _).trans hdq
    have hpQ : C z * Q ∣ f-P^2 := by
      obtain ⟨r,hr⟩ := hdv
      refine ⟨C z⁻¹*r,?_⟩
      rw [hr,mul_mul_mul_comm,←map_mul,mul_inv_cancel₀ hz,map_one,one_mul]
    rcases (show 1<m ∨ m=1 by omega) with hgt|hone
    · exact ih (m-1) (by omega) (by omega) hmQ hdQ hpQ ((hstep.1 hgt).scale hz)
    · exact ht hmQ hpQ ((hstep.2 hone).scale hz)

theorem no_genus (hn : NearInput) (ht : TerminalInput) (hi : IntegralInput) :
    F511Twist.GenusTwo := by
  intro x y hx hy
  obtain ⟨hX,hY⟩ := rescale hx hy
  rcases start hX hY with ⟨m,hm,h⟩|hint
  · have hd : X-C (121*x) ∣ f-C (11^5*y)^2 := by
      rw [dvd_iff_isRoot]
      change eval (121*x) (f-C (11^5*y)^2) = 0
      rw [eval_sub,eval_pow,eval_C,hY,sub_self]
    exact excludes_near hn ht hm (monic_X_sub_C _) (by rw [natDegree_X_sub_C]; decide) hd h
  · exact hi hX hY hint

theorem ramified (hn : NearInput) (ht : TerminalInput) (hi : IntegralInput) :
    Fermat511.NoRamified :=
  F511Twist.exclude_ramified (no_genus hn ht hi)

end F511Half
