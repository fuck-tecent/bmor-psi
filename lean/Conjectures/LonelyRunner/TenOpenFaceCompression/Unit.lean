import Conjectures.LonelyRunner.TenOpenFaceCompression.Defs
import Conjectures.LonelyRunner.TenOpenFaceCompression.UnitBez
import Conjectures.LonelyRunner.TenOpenFaceCompression.UnitDen
import Conjectures.LonelyRunner.TenOpenFaceCompression.UnitPivot
import Conjectures.LonelyRunner.TenOpenFaceCompression.UnitReduce
import Conjectures.LonelyRunner.TenOpenFaceCompression.UnitTorsion

namespace TFace

theorem forest (h : ℕ) (a : Fin 10 → ℕ) (S : Finset (Fin 10))
    (hh : 0<h) (hc : S.card = 10) (hd : ∀ i∈S, 12100 < h / Nat.gcd h (a i))
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∃ p q : ℤ, 0 < p.natAbs ∧ 0 < q.natAbs ∧
      p.natAbs + q.natAbs ≤ 10 ∧ (h:ℤ) ∣ p*a i+q*a j) : Common h a S := by
  have hS : S = Finset.univ := Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; exact hc)
  subst S
  simp only [Finset.mem_univ, forall_const] at hd hs
  obtain ⟨P,Q,hb,he⟩ := unitPivot h a hh hd hs
  have compat (i j) : ∃ b c : ℕ, 0 < b ∧ 0 < c ∧ b+c ≤ 10 ∧
      b*(P i).natAbs*(Q j).natAbs = c*(P j).natAbs*(Q i).natAbs := by
    obtain ⟨p,q,hp,hq,ub,_,hij⟩ := he i j
    exact ⟨p.natAbs,q.natAbs,hp,hq,ub,
      by simpa only [Int.natAbs_mul] using congrArg Int.natAbs hij⟩
  obtain ⟨m,hm,hu,hmq⟩ := unitDen (fun i => (P i).natAbs) (fun i => (Q i).natAbs) hb compat
  obtain ⟨s,hs',he'⟩ := unitIntegral hm hu hb hmq
  obtain ⟨R,z,hR,hz,heR⟩ := unitBez s hs'
  have hQ (i) : Q i ≠ 0 := Int.natAbs_pos.mp ((hb i).1.trans_le (hb i).2.1)
  have hdv (i j) : (h:ℤ) ∣ 60 * (R i*a j - R j*a i) := by
    obtain ⟨p,q,hp,hq,ub,dv,hij⟩ := he i j
    have hpq : p*s i = q*s j := by
      apply mul_left_cancel₀ (mul_ne_zero (hQ i) (hQ j))
      linear_combination (m:ℤ)*hij - p*Q j*he' i + q*Q i*he' j
    apply unitKill hp hq ub dv
    apply mul_left_cancel₀ (Int.natAbs_pos.mp (hs' i).1)
    linear_combination R i*hpq - q*heR i j
  obtain ⟨r,hr⟩ := unitGather hz hdv
  obtain ⟨q,u,w,hq,dq,hu,hw,hi,hf⟩ := unitReduce h a hh r R hr
  exact ⟨R,q,u,w,hq,dq,hu,hw,hi,fun i _ => ⟨(hR i).1,(hR i).2,hf i⟩⟩

end TFace
