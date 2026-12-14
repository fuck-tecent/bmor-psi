import Conjectures.TwinPrimes.RefinedChenCount1715218.LiPack067

open TwinSwitch.RChenETwo

namespace Chen1715.Li

structure RangesE (x Y Z : ℝ) (e M N Q R S H : ℕ) : Prop where
  hm : 1 ≤ M
  hn : 1 < N
  hq : 1 ≤ Q
  hr : 1 ≤ R
  hs : 1 ≤ S
  he : 1 ≤ e
  hex : (e:ℝ) ≤ x^(1/10^9:ℝ)
  hy : 1 ≤ Y
  hyz : Y ≤ Z
  hnlo : x^(3/10:ℝ) ≤ N
  hnhi : (N:ℝ) ≤ x
  hqn : Q*e ≤ N
  htlo : 1 ≤ H → x^(1/10^8:ℝ) ≤ ((R*S:ℕ):ℝ)^2/2
  hthi : 16*((R*S:ℕ):ℝ)^2 ≤ x
  hh : (H:ℝ) ≤ Y*Q*((R*S:ℕ):ℝ)^2/M
  hgap : 768*Y*N ≤ (M:ℝ)*e
  hnsz : (N:ℝ)*S*Z ≤ (M:ℝ)*e
  h8 : (Q:ℝ)*(R:ℝ)^8*(S:ℝ)^7*Z^2*(e:ℝ)^7 ≤ (M:ℝ)^2*N
  h5 : (Q:ℝ)*(R:ℝ)^5*(S:ℝ)^4*Real.sqrt S*Z^2*(e:ℝ)^7 ≤ (M:ℝ)^2

namespace RangesE

variable {x Y Z : ℝ} {e M N Q R S H : ℕ}

lemma tpos (m : RangesE x Y Z e M N Q R S H) : 1 ≤ R*S :=
  Nat.mul_pos m.hr m.hs

lemma e_le_N (m : RangesE x Y Z e M N Q R S H) : e ≤ N :=
  (Nat.le_mul_of_pos_left _ m.hq).trans m.hqn

lemma tbound (m : RangesE x Y Z e M N Q R S H) : ((4*(R*S):ℕ):ℝ) ≤ x := by
  have ht : 1 ≤ ((R*S:ℕ):ℝ) := by exact_mod_cast m.tpos
  rw [Nat.cast_mul, Nat.cast_ofNat]
  nlinarith only [ht,m.hthi]

lemma choose_F (m : RangesE x Y Z e M N Q R S H) :
    ∃ F : ℕ, 1 ≤ F ∧ 2*N ≤ F*(Q*e) ∧ F*(Q*e) ≤ 3*N := by
  let L := Q*e
  have hL : 0 < L := Nat.mul_pos m.hq m.he
  have hLn : L ≤ N := m.hqn
  change ∃ F : ℕ, 1 ≤ F ∧ 2*N ≤ F*L ∧ F*L ≤ 3*N
  refine ⟨2*N/L+1,Nat.succ_pos _,?_⟩
  have h := Nat.div_add_mod (2*N) L
  have h' := Nat.mod_lt (2*N) hL
  rw [Nat.mul_comm L _] at h
  rw [Nat.add_mul, Nat.one_mul]
  omega

lemma short_product (m : RangesE x Y Z e M N Q R S H) {F : ℕ} (hF : F*(Q*e) ≤ 3*N) :
    256*H*F ≤ (R*S)^2 := by
  have hq : 0 < (Q:ℝ) := by exact_mod_cast m.hq
  have he : 0 < (e:ℝ) := by exact_mod_cast m.he
  have hm : 0 < (M:ℝ) := by exact_mod_cast m.hm
  have hf : (F:ℝ) ≤ 3*N/(Q*e) := (le_div_iff₀ (mul_pos hq he)).mpr (by exact_mod_cast hF)
  have hi : 256*(H:ℝ)*F ≤ ((R*S:ℕ):ℝ)^2 := by
    calc
      _ ≤ 256*(Y*Q*((R*S:ℕ):ℝ)^2/M)*(3*N/(Q*e)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left m.hh (by norm_num)) hf (by positivity)
          (by positivity [zero_lt_one.trans_le m.hy])
      _ = (768*Y*N)*((R*S:ℕ):ℝ)^2/((M:ℝ)*e) := by field_simp; ring
      _ ≤ _ := (div_le_iff₀ (mul_pos hm he)).mpr (by
        rw [mul_comm _ ((M:ℝ)*e)]
        exact mul_le_mul_of_nonneg_right m.hgap (sq_nonneg _))
  exact_mod_cast hi

end RangesE
end Chen1715.Li
