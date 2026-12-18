import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.Shapes
import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.HeightCore
import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.Branches

namespace Ref939.Middle

variable {x e c : ℕ}

def coeff (v w z : ℕ) := z^7*w^6*v^5

theorem coeff_dvd (f : Form c) : coeff f.v f.w f.z ∣ c := ⟨f.u^4,f.eq.symm⟩

theorem coeff_mod (f : Form c) (odd : c % 2=1) :
    coeff f.v f.w f.z % 16 = c % 16 := by
  have hu : f.u^4 % 16 = 0 ∨ f.u^4 % 16 = 1 := by
    have all : ∀ i : Fin 16, i.val^4 % 16=0 ∨ i.val^4 % 16=1 := by decide +kernel
    rw [Nat.pow_mod]
    exact all ⟨f.u % 16,by omega⟩
  have h : (coeff f.v f.w f.z % 16 * (f.u^4 % 16)) % 16 = c % 16 := by
    rw [← Nat.mul_mod]
    exact congrArg (· % 16) f.eq
  rcases hu with hu|hu
  · rw [hu,mul_zero,Nat.zero_mod] at h
    omega
  · rwa [hu,mul_one,Nat.mod_mod] at h

def tiny (v w z : ℕ) : Prop := 0 < v ∧ 0 < w ∧ 0 < z ∧ v*w*z < 9 ∧ (v*w*z) % 2=1

private instance (v w z : ℕ) : Decidable (tiny v w z) := by unfold tiny; infer_instance

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem tiny_pair : ∀ i j k : Fin 9, tiny i j k →
    ∀ a b d : Fin 9, tiny a b d →
      (i.val*j.val*k.val).Coprime (a.val*b.val*d.val) →
      coeff i j k % 16 = coeff a b d % 16 → i.val*k.val ≤ 1 ∧ a.val*d.val ≤ 1 := by
  decide +kernel

theorem small_pair (s : Sum x e c) (X : Form x) (C : Form c)
    (hx : x % 2 = 1) (he : 16 ∣ e)
    (lx : X.v*X.w*X.z < 9) (lc : C.v*C.w*C.z < 9) :
    X.v*X.z ≤ 1 ∧ C.v*C.z ≤ 1 := by
  have eq := s.eq
  have hc : c % 2=1 := by omega
  have small {n : ℕ} (a : Form n) (odd : n % 2=1) (lo : a.v*a.w*a.z < 9) :
      tiny a.v a.w a.z ∧ a.v < 9 ∧ a.w < 9 ∧ a.z < 9 := by
    have m := Nat.le_mul_of_pos_left a.w a.hv
    have p := Nat.le_mul_of_pos_right a.v a.hw
    have q := Nat.le_mul_of_pos_right (a.v*a.w) a.hz
    have r := Nat.le_mul_of_pos_left a.z (Nat.mul_pos a.hv a.hw)
    have nd : ¬2 ∣ a.v*a.w*a.z := fun h => (show ¬2 ∣ n by omega) (h.trans a.support)
    exact ⟨⟨a.hv,a.hw,a.hz,lo,by omega⟩,by omega,by omega,by omega⟩
  obtain ⟨xt,xv,xw,xz⟩ := small X hx lx
  obtain ⟨ct,cv,cw,cz⟩ := small C hc lc
  have cp := (s.primitive.ac.coprime_dvd_left X.support).coprime_dvd_right C.support
  have m := (coeff_mod X hx).trans ((show x % 16=c % 16 by omega).trans (coeff_mod C hc).symm)
  exact tiny_pair ⟨_,xv⟩ ⟨_,xw⟩ ⟨_,xz⟩ xt ⟨_,cv⟩ ⟨_,cw⟩ ⟨_,cz⟩ ct cp m

end Ref939.Middle

namespace Ref939.Middle
open P939.Tame

variable {x e c n : ℕ}

def cost (f : Form n) : ℕ :=
  2^(7*64+penaltyBits n+extraBits f.v f.w f.z) * regionKey f.v f.w f.z

theorem support_lb (f : Form n) {d : ℕ} (hp : d ≤ penaltyBits n) :
    2^(7*64+d) * (f.v*f.w*f.z)^16 ≤ cost f := by
  unfold cost regionKey
  simp only [mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right f.hw (by decide)))
      (Nat.pow_le_pow_right f.hz (by decide)))

set_option maxRecDepth 8192 in
theorem even_lb (E : Form e) (he : 16 ∣ e) : 2^(7*64+119) ≤ cost E := by
  by_cases h : 32 ∣ e ∧ ¬64 ∣ e
  · have hp : 103 ≤ penaltyBits e := by
      unfold penaltyBits
      split_ifs <;> omega
    have key : 2 ≤ E.v*E.w*E.z := by
      by_contra! small
      have eq := (E.single (by omega)).2.2.2
      have pos := E.hu
      obtain ⟨d,nd⟩ := h
      rw [← eq] at d nd
      have hd : 5 ≤ (E.u^4).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp d
      have hn : ¬ 6 ≤ (E.u^4).factorization 2 :=
        fun u => nd ((Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr u)
      simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hd hn
      omega
    exact (show 2^(7*64+119) ≤ 2^(7*64+103)*2^16 by decide +kernel).trans
      ((Nat.mul_le_mul_left (2^(7*64+103)) (Nat.pow_le_pow_left key 16)).trans (support_lb E hp))
  · have hp : 119 ≤ penaltyBits e := by
      unfold penaltyBits
      split_ifs <;> omega
    exact (Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos (Nat.mul_pos E.hv E.hw) E.hz) 16)).trans
      (support_lb E hp)

end Ref939.Middle
