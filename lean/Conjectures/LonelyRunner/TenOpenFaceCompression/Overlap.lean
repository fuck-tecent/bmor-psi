import Conjectures.LonelyRunner.TenOpenFaceCompression.LineCenter
import Conjectures.LonelyRunner.TenOpenFaceCompression.LinePoint
import Conjectures.LonelyRunner.TenOpenFaceCompression.LineCount
import Conjectures.LonelyRunner.TenOpenFaceCompression.LineReduce
import Conjectures.LonelyRunner.TenOpenFaceCompression.LinePrim
import Conjectures.LonelyRunner.TenOpenFaceCompression.Fourier
namespace TFace

theorem overlap {h a b : ℕ} (hh : 0<h) (ha : 12100<h/Nat.gcd h a)
    (hb : 12100<h/Nat.gcd h b) (φ ψ : ℚ)
    (hs : ∀ p q : ℤ, 0 < p.natAbs → 0 < q.natAbs → p.natAbs + q.natAbs ≤ 10 →
      ¬ ((h:ℤ) ∣ p * a + q * b)) :
    (h:ℤ) ≤ 1210 * ∑ k ∈ Finset.range h, bad 1 (φ + (k:ℚ)*a/h) * bad 1 (ψ + (k:ℚ)*b/h) := by
  by_cases hf : ∀ p q : ℤ, 0 < p.natAbs → 0 < q.natAbs → p.natAbs ≤ 29 → q.natAbs ≤ 29 →
      ¬ ((h:ℤ) ∣ p * a + q * b)
  · exact fourier hh ha hb φ ψ hf
  push Not at hf
  obtain ⟨P,Q,hP,hQ,uP,uQ,M,hM⟩ := hf
  obtain ⟨N,g,u,v,rfl,rfl,rfl,hn,r,s,t,ht⟩ := lineReduce (b := b) hh ha
  have hg := Nat.pos_of_mul_pos_left hh
  have hg' : (g:ℤ) ≠ 0 := by positivity
  push_cast at hM hs
  have e : P*u+Q*v = M*(N:ℤ) := by
    apply mul_right_cancel₀ hg'
    linear_combination hM
  obtain ⟨p,q,m,U,V,J,hp,hq,he,hu⟩ := primitiveLine u v N P Q M ⟨hP,uP⟩ ⟨hQ,uQ⟩ e
  have hl : 11 ≤ p.natAbs+q.natAbs := by
    by_contra! hl
    apply hs p q hp.1 hq.1 (by omega)
    exact ⟨m,by linear_combination (g:ℤ)*he⟩
  let R := r*q-s*p
  have d1 : (N:ℤ) ∣ R*u-q := by
    refine ⟨-(t*q+s*m),?_⟩
    unfold R
    linear_combination q*ht - s*he
  have d2 : (N:ℤ) ∣ R*v-(-p) := by
    refine ⟨t*p+r*m,?_⟩
    unfold R
    linear_combination -p*ht + r*he
  let n := ⌊(p:ℚ)*φ+q*ψ+1/2⌋
  let X := φ-n*((U:ℚ)+J*u/N)
  let Y := ψ-n*((V:ℚ)+J*v/N)
  have ec : (p:ℚ)*X+q*Y = p*φ+q*ψ-n := by
    have he' : (p:ℚ)*u+q*v = m*(N:ℚ) := by exact_mod_cast he
    have hu' : (p:ℚ)*U+q*V+m*J = 1 := by exact_mod_cast hu
    unfold X Y
    field_simp
    linear_combination -(n:ℚ)*J*he' - (n:ℚ)*N*hu'
  have hd : |(p:ℚ)*X+q*Y| ≤ 1/2 := by
    rw [ec,abs_le]
    unfold n
    constructor <;> linarith [Int.floor_le ((p:ℚ)*φ+q*ψ+1/2), Int.lt_floor_add_one ((p:ℚ)*φ+q*ψ+1/2)]
  have cp : |(p:ℚ)| = (p.natAbs:ℚ) := by simp
  have cq : |(q:ℚ)| = (q.natAbs:ℚ) := by simp
  obtain ⟨c,hc⟩ := lineCenter X Y p q (by exact_mod_cast Int.natAbs_pos.mp hp.1)
    (by exact_mod_cast Int.natAbs_pos.mp hq.1) (by rw [cp]; exact_mod_cast hp.2)
    (by rw [cq]; exact_mod_cast hq.2) (by rw [cp,cq]; exact_mod_cast hl) hd
  let l := ⌊(N:ℚ)*(c-1/2000)⌋
  refine lineCount (g := g) rfl hn _ ?_ (-n*J+R*l) R q hq.1 hq.2 d1 ?_
  · intro j _
    rw [badOne,badOne]
    split_ifs <;> norm_num
  intro k hk z _
  obtain ⟨hx,hy⟩ := hc _ (stepNear hn hk c)
  have hy' : |Y + ((-p:ℤ):ℚ)*(((l:ℚ)+k)/N)| ≤ 1/20 := by
    rw [Int.cast_neg,neg_mul,← sub_eq_add_neg]
    exact hy
  rw [linePoint hn hg φ U J n R q l k z d1 hx, linePoint hn hg ψ V J n R (-p) l k z d2 hy']
  norm_num
end TFace
