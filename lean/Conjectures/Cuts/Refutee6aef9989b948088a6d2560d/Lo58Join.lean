import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.Lo58Run0
import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.Lo58Run1
import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.Lo58Run2
import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.Lo58Run3
import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.Basic
import Mathlib.Data.Nat.Squarefree
import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.LowCore

namespace Ref939.Low

private theorem full_rep {n : Nat} (h : Rep n) : Full n := by
  obtain ⟨u,v,w,z,_,_,_,_,rfl⟩ := h
  refine ⟨by positivity,fun p hp hd => ?_⟩
  simp only [hp.dvd_mul] at hd
  rcases hd with ((hz | hw) | hv) | hu
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_trans (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hz) 4)
        (Nat.pow_dvd_pow z (by decide : 4 ≤ 7))) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_trans (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hw) 4)
        (Nat.pow_dvd_pow w (by decide : 4 ≤ 6))) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_trans (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hv) 4)
        (Nat.pow_dvd_pow v (by decide : 4 ≤ 5))) _) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hu) 4) _

private def Dec (n r : Nat) : Prop :=
  ∃ u v w z : Nat, 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < z ∧
    z^7 * w^6 * v^5 * u^4 = n ∧ v*w*z ∣ r

private theorem decMul {m n a b : Nat} (h : Dec m a) (g : Dec n b) :
    Dec (m*n) (a*b) := by
  obtain ⟨u,v,w,z,_,_,_,_,rfl,h⟩ := h
  obtain ⟨i,j,k,l,_,_,_,_,rfl,g⟩ := g
  refine ⟨u*i,v*j,w*k,z*l,by positivity,by positivity,by positivity,by positivity,?_,?_⟩
  · simp only [mul_pow]
    ac_rfl
  · rw [show v*j*(w*k)*(z*l) = v*w*z*(j*k*l) by ac_rfl]
    exact mul_dvd_mul h g

private theorem decPow {p e : Nat} (hp : 0 < p) (he : 4 ≤ e) : Dec (p^e) p := by
  let k := (e-4)/4
  have dis : e = 4*k+4 ∨ e = 4*k+5 ∨ e = 4*k+6 ∨ e = 4*k+7 := by unfold k; omega
  rcases dis with ht|ht|ht|ht <;> rw [ht]
  · refine ⟨p^(k+1),1,1,1,by positivity,by decide,by decide,by decide,?_,by simp⟩
    simp only [one_pow,one_mul,← pow_mul]; congr 1; omega
  · refine ⟨p^k,p,1,1,by positivity,hp,by decide,by decide,?_,by simp⟩
    simp only [one_pow,one_mul,← pow_mul,← pow_add]; congr 1; omega
  · refine ⟨p^k,1,p,1,by positivity,by decide,hp,by decide,?_,by simp⟩
    simp only [one_pow,mul_one,one_mul,← pow_mul,← pow_add]; congr 1; omega
  · refine ⟨p^k,1,1,p,by positivity,by decide,by decide,hp,?_,by simp⟩
    simp only [one_pow,mul_one,← pow_mul,← pow_add]; congr 1; omega

theorem reduced {n : Nat} (h : Rep n) :
    ∃ u v w z : Nat, 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < z ∧
      z^7 * w^6 * v^5 * u^4 = n ∧ Squarefree (v*w*z) := by
  have full := full_rep h
  have aux : ∀ s : Finset Nat, s ⊆ n.primeFactors →
      Dec (∏ p ∈ s, p ^ n.factorization p) (∏ p ∈ s, p) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.prod_empty,Finset.prod_empty]
      exact ⟨1,1,1,1,by decide,by decide,by decide,by decide,by decide,by decide⟩
    | @insert p s hp ih =>
      intro hs
      rw [Finset.prod_insert hp, Finset.prod_insert hp]
      obtain ⟨hm,hs'⟩ := Finset.insert_subset_iff.mp hs
      have pp := Nat.prime_of_mem_primeFactors hm
      exact decMul (decPow pp.pos ((pp.pow_dvd_iff_le_factorization full.1.ne').mp
        (full.2 p pp (Nat.dvd_of_mem_primeFactors hm)))) (ih hs')
  have he := aux _ (Finset.Subset.refl _)
  rw [← Nat.prod_primeFactors_pow_factorization full.1.ne'] at he
  obtain ⟨u,v,w,z,hu,hv,hw,hz,he,hd⟩ := he
  exact ⟨u,v,w,z,hu,hv,hw,hz,he,(Nat.squarefree_prod_primeFactors n).squarefree_of_dvd hd⟩

theorem raw_signed {B n : Nat} (h : n < B) : raw B (signed B n) = n := by
  unfold signed raw
  split <;> omega

theorem keep_of_squarefree {k : Nat} (h : Squarefree k) : kept k := by
  have avoid (d : Nat) (hd : 1 < d) : avoids k d := by
    simp only [avoids, Bool.not_eq_true', Bool.eq_false_iff]
    intro he
    rw [Nat.beq_eq] at he
    exact (Nat.ne_of_gt hd) (Nat.isUnit_iff.mp (h d (Nat.dvd_of_mod_eq_zero he)))
  simp only [kept, Bool.and_eq_true]
  repeat' first | constructor | apply avoid _ (by decide)

theorem scan_ok {B k a b lo u : Nat} {f : Nat → Bool}
    (ok : scan B k a f b lo) (low : lo ≤ u) (high : u < lo+2^b)
    (small : a * u^k < B) : f u := by
  induction b generalizing lo with
  | zero =>
    have e : lo = u := by simp at high; omega
    subst lo
    change (Nat.ble B (a*u^k) || f u) = true at ok
    simpa [Nat.ble_eq, not_le.mpr small] using ok
  | succ b ih =>
    have n : ¬ B ≤ a*lo^k :=
      not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.pow_le_pow_left low _)) small)
    change (Nat.ble B (a*lo^k) ||
      (scan B k a f b lo && scan B k a f b (lo+(1 <<< b)))) = true at ok
    simp only [Nat.ble_eq, Bool.or_eq_true, n, false_or, Bool.and_eq_true,
      Nat.shiftLeft_eq, one_mul] at ok
    rw [pow_succ] at high
    rcases lt_or_ge u (lo+2^b) with h|h
    · exact ih ok.1 low h
    · exact ih ok.2 h (by omega)

theorem cover_accepted {t : Table} (ht : t.base = 2^58) (ok : Z t 9 1)
    {n : Nat} (rep : Rep n) (small : n < t.base) : Accept t n := by
  obtain ⟨u,v,w,z,hu,hv,hw,hz,rfl,sq⟩ := reduced rep
  have h₅ := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos hu 4)) small
  have h₆ := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos hv 5)) h₅
  have h₇ := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos hw 6)) h₆
  have h₇' : 1*z^7 < t.base := by rwa [one_mul]
  have a := scan_ok ok hz (reach (bits:=58) (by decide) (by decide) (ht ▸ h₇')) h₇'
  have b := scan_ok a hw (reach (bits:=58) (by positivity) (by decide) (ht ▸ h₆)) h₆
  have c := scan_ok b hv (reach (bits:=58) (by positivity) (by decide) (ht ▸ h₅)) h₅
  change U t z w v 15 1 = true at c
  simp only [U, keep_of_squarefree sq, Bool.not_true,Bool.false_or] at c
  have last : u < 1+2^15 :=
    reach (bits:=58) (a:=z^7*w^6*v^5) (u:=u) (k:=4) (by positivity) (by decide) (ht ▸ small)
  exact scan_ok (a:=z^7*w^6*v^5) (u:=u) (k:=4) (f:=fun i => Accept t (z^7*w^6*v^5*i^4))
    c hu last small

theorem exclude_of_accept {t : Table} (ht : t.valid)
    (all : ∀ n, Rep n → n < t.base → Accept t n) : ¬OddPair t.base := by
  rintro ⟨x,y,e,lt,hy,he,ox,oy,ee,cp,rx,ry,re,eq⟩
  have hx := lt.trans hy
  have ax := all x rx hx
  have ay := all y ry hy
  have ae := all e re he
  simp only [Accept,ox,oy,show e % 2=0 by omega] at ax ay ae
  have cx : Nat.gcd e (raw t.base (signed t.base x)) = 1 := by
    rw [raw_signed hx]
    rcases eq with eq|eq
    · rw [← eq]
      exact (Nat.coprime_self_add_right.mpr cp).symm.gcd_eq_one
    · rw [← eq] at cp
      exact (Nat.coprime_self_add_right.mp cp).symm.gcd_eq_one
  have cy : Nat.gcd e (raw t.base (signed t.base y)) = 1 := by
    rw [raw_signed hy]
    rcases eq with eq|eq
    · rw [← eq]
      exact (Nat.coprime_add_self_left.mpr cp).gcd_eq_one
    · rw [← eq] at cp ⊢
      exact (Nat.coprime_add_self_right.mpr (Nat.coprime_self_add_right.mp cp).symm).gcd_eq_one
  have a := t.safe ht ax ay ae cx
  have b := t.safe ht ay ax ae cy
  unfold signed at a b
  split at a <;> split at a <;> split_ifs at b <;> omega

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem checked : Z Data.tab 9 1 :=
  (sZ (sZ (sZ (sZ (sZ (sZ (sZ (sZ (sZ (dZ (sW (sW (sW (sW (sW (sW (sW (sW (sW (sW (dW (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (dV (sU (sU (sU (sU smallBatch0.1.1.1.1.1.1.1 smallBatch1.1.1.1.1.1.1.1) (sU smallBatch2.1.1.1.1.1.1.1 smallBatch3.1.1.1.1.1.1.1)) (sU (sU smallBatch0.1.1.1.1.1.1.2 smallBatch1.1.1.1.1.1.1.2) (sU smallBatch2.1.1.1.1.1.1.2 smallBatch3.1.1.1.1.1.1.2))) (sU (sU (sU smallBatch0.1.1.1.1.1.2.1 smallBatch1.1.1.1.1.1.2.1) (sU smallBatch2.1.1.1.1.1.2.1 smallBatch0.1.1.2.1.2.1.2.2)) smallBatch3.2.1.1.2.2.2.2.2))) (dV (sU (sU (sU (sU (sU smallBatch3.1.1.1.1.2.1.1 smallBatch2.1.1.1.1.2.1.1) (sU smallBatch0.1.1.1.1.2.1.1 smallBatch1.1.1.1.1.2.1.1)) (sU (sU smallBatch3.1.1.1.1.2.1.2.1 smallBatch2.1.1.1.1.2.1.2.1) (sU smallBatch0.1.1.1.1.2.1.2.1 smallBatch1.1.1.1.1.2.1.2.1))) (sU (sU (sU smallBatch3.1.1.1.1.2.1.2.2 smallBatch3.1.1.1.2.2.2.2.2) smallBatch3.2.1.2.1.1.1.1) smallBatch1.2.1.2.1.1.1.2.1)) smallBatch2.2.1.2.1.1.1.2.1))) (sV (dV (sU (sU (sU (sU smallBatch3.1.1.1.1.1.2.1 smallBatch0.1.1.1.1.1.2.2.1) smallBatch3.1.1.1.1.1.2.2.2) smallBatch3.2.1.2.1.1.1.2.1) smallBatch0.2.1.2.1.1.1.1)) smallBatch1.2.1.2.1.1.1.2.2)) (sV (sV (dV (sU (sU (sU (sU smallBatch1.1.1.1.1.1.2.2.1 smallBatch2.1.1.1.2.2.1.2.2) smallBatch2.2.1.2.1.1.1.2.2) smallBatch3.2.1.2.1.1.1.2.2) smallBatch0.2.1.2.1.1.1.2)) (dV (sU (sU (sU (sU (sU smallBatch2.1.1.1.1.2.1.2.2 smallBatch0.1.1.1.1.2.1.2.2) smallBatch2.1.1.2.1.1.2.2.2) smallBatch1.2.1.2.1.1.2.1) smallBatch2.2.1.2.1.1.2.1) smallBatch3.2.1.2.1.1.2.1))) (sV (dV (sU (sU (sU (sU smallBatch2.1.1.1.1.1.2.2.2 smallBatch0.2.1.2.1.1.2.1) smallBatch1.2.1.2.1.1.2.2.1) smallBatch2.2.1.2.1.1.2.2.1) smallBatch3.2.1.2.1.1.2.2.1)) smallBatch0.2.1.2.1.1.2.2.1))) (sV (sV (sV smallBatch1.2.1.2.1.1.2.2.2 (dV (sU (sU (sU (sU (sU smallBatch1.1.1.1.1.2.1.2.2 smallBatch3.1.1.2.2.1.2.2.1) smallBatch2.2.1.2.1.1.2.2.2) smallBatch3.2.1.2.1.1.2.2.2) smallBatch0.2.1.2.1.1.2.2.2) smallBatch1.2.1.2.1.2.1.1))) smallBatch1.1.1.1.2.2.1.2.1) (sV (sV smallBatch3.1.1.1.2.2.2.1 (dV (sU smallBatch0.1.1.1.2.1.2.1 smallBatch2.2.1.2.1.2.1.1))) smallBatch1.1.1.2.1.1.2.1))) (sV (sV (sV smallBatch3.1.1.2.1.1.2.2.2 smallBatch2.1.1.2.1.2.2.2.1) (sV (sV smallBatch1.1.1.2.2.1.1.2.2 smallBatch0.1.1.2.1.1.1.2) smallBatch2.1.1.2.2.1.2.2.2)) (sV smallBatch0.1.1.2.1.2.1.2.1 (sV smallBatch2.1.1.1.2.2.2.2.1 smallBatch1.1.2.1.1.1.2.2.2)))) (sV (sV (sV (sV smallBatch0.1.1.2.1.1.2.1 smallBatch1.1.2.1.1.2.2.1) (sV smallBatch3.1.1.2.1.2.1.1 smallBatch3.1.2.1.2.1.1.2.2)) (sV (sV smallBatch3.1.1.2.1.2.2.1 smallBatch2.1.2.1.2.2.1.1) smallBatch2.1.1.2.2.1.1.2.2)) (sV (sV smallBatch0.1.2.2.1.1.1.2.2 smallBatch2.1.2.1.1.1.2.2.2) (sV (sV smallBatch1.1.1.2.2.2.2.2.1 smallBatch1.1.2.2.1.2.2.2.1) smallBatch0.1.2.1.1.1.1.1)))) (sV (sV (sV (sV (sV smallBatch0.1.2.1.1.1.2.1 smallBatch2.1.2.2.2.1.1.2.2) (sV smallBatch1.1.2.1.1.2.1.1 smallBatch1.1.2.2.2.1.2.2.2)) (sV smallBatch3.1.2.1.1.2.1.2.1 smallBatch0.1.1.2.2.2.2.2.2)) (sV (sV smallBatch1.1.2.1.2.1.1.2.2 smallBatch2.1.2.1.1.1.2.2.1) (sV smallBatch1.1.2.2.1.1.2.2.1 smallBatch3.1.2.1.1.2.1.1))) (sV (sV smallBatch3.1.2.1.1.1.1.2 smallBatch2.1.1.2.2.1.2.2.1) (sV smallBatch2.1.1.2.2.2.2.2.1 smallBatch1.1.2.1.2.2.1.2.2)))) (sV (sV (sV smallBatch2.1.1.2.1.2.1.1 smallBatch3.1.1.2.2.1.2.1) smallBatch3.1.1.2.1.1.1.1) smallBatch2.1.1.1.2.1.2.2.2)) (sV smallBatch3.1.1.1.2.1.2.1 smallBatch2.1.1.1.2.2.1.2.1)) (sV smallBatch1.1.1.1.2.1.2.2.2 smallBatch3.1.1.2.1.1.1.2.1)) smallBatch2.1.1.1.2.1.2.2.1) smallBatch1.1.1.2.2.1.2.1)) (dW (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (dV (sU (sU (sU (sU (sU smallBatch3.1.1.1.1.2.2.1 smallBatch2.1.1.1.1.2.2.1) (sU smallBatch0.1.1.1.1.2.2.1 smallBatch1.1.1.1.1.2.2.1)) (sU (sU smallBatch3.1.1.1.1.2.2.2.1 smallBatch2.1.1.1.1.2.2.2.1) (sU smallBatch0.1.1.1.1.2.2.2.1 smallBatch0.1.1.1.2.1.1.2.2))) smallBatch3.2.1.2.1.2.1.1) smallBatch0.2.1.2.1.2.1.1)) smallBatch1.2.1.2.1.2.1.2.1) (sV (dV (sU (sU (sU (sU (sU smallBatch1.1.1.1.1.2.2.2.1 smallBatch3.1.1.1.1.2.2.2.2) smallBatch3.2.1.1.1.2.2.2.2) smallBatch2.2.1.2.1.2.1.2.1) smallBatch3.2.1.2.1.2.1.2.1) smallBatch0.2.1.2.1.2.1.2.1)) smallBatch1.2.1.2.1.2.1.2.2)) (sV (sV (dV (sU (sU (sU (sU (sU smallBatch2.1.1.1.1.2.2.2.2 smallBatch0.1.2.2.2.1.1.2.2) smallBatch2.2.1.2.1.2.1.2.2) smallBatch3.2.1.2.1.2.1.2.2) smallBatch0.2.1.2.1.2.1.2.2) smallBatch1.2.1.2.1.2.2.1)) smallBatch2.2.1.2.1.2.2.1) smallBatch3.1.1.1.2.2.1.2.1)) (sV smallBatch1.1.1.2.1.2.1.1 (sV smallBatch1.1.1.2.2.1.1.1 smallBatch1.1.1.2.2.1.2.2.2))) (sV (sV smallBatch3.1.1.2.1.1.2.2.1 smallBatch0.1.1.2.1.2.2.2.2) smallBatch0.1.1.2.2.2.2.1)) (sV (sV (sV smallBatch2.1.2.1.1.1.2.1 smallBatch2.1.2.1.1.2.1.2.1) (sV smallBatch2.1.2.1.2.1.1.1 smallBatch0.1.2.2.2.1.2.2.1)) (sV (sV smallBatch3.1.2.2.2.2.1.2.1 smallBatch0.1.2.2.1.1.1.1) smallBatch1.1.2.1.2.1.1.2.1))) smallBatch3.1.1.1.2.2.1.1) smallBatch3.1.1.1.2.2.1.2.2) smallBatch1.1.1.2.1.1.1.2) smallBatch3.1.1.2.1.2.2.2.2) smallBatch1.1.2.1.2.1.2.2.2) smallBatch3.2.1.2.1.2.2.1))) (sW (dW (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (dV (sU (sU (sU (sU smallBatch2.1.1.1.1.1.2.2.1 smallBatch3.1.1.1.1.1.2.2.1) smallBatch1.1.2.1.1.1.1.1) smallBatch0.2.1.2.1.2.2.1) smallBatch1.2.1.2.1.2.2.2.1)) (dV (sU (sU (sU (sU (sU smallBatch0.1.1.1.1.2.2.2.2 smallBatch3.1.1.1.2.1.2.2.1) smallBatch2.2.1.2.1.2.2.2.1) smallBatch3.2.1.2.1.2.2.2.1) smallBatch0.2.1.2.1.2.2.2.1) smallBatch1.2.1.2.1.2.2.2.2))) smallBatch2.2.1.2.1.2.2.2.2) smallBatch0.1.1.1.2.2.2.1) (sV smallBatch2.1.1.2.1.2.2.1 smallBatch3.1.1.2.2.1.2.2.2)) (sV (sV smallBatch0.1.2.1.2.1.1.2.2 smallBatch3.1.2.1.2.1.1.2.1) smallBatch0.1.2.1.2.1.1.1)) smallBatch2.1.1.2.1.2.1.2.2) smallBatch0.1.1.2.2.1.1.2.1) smallBatch1.1.1.2.2.2.1.2.1) smallBatch2.1.2.1.1.2.1.1) smallBatch0.1.2.2.2.1.2.1) smallBatch3.2.1.2.1.2.2.2.2) smallBatch0.2.1.2.1.2.2.2.2)) smallBatch1.2.1.2.2.1.1.1)) (sW (sW (dW (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (dV (sU (sU (sU (sU smallBatch0.1.1.1.1.1.2.2.2 smallBatch2.2.1.1.2.1.2.2.2) smallBatch2.2.1.2.2.1.1.1) smallBatch3.2.1.2.2.1.1.1) smallBatch0.2.1.2.2.1.1.1)) (dV (sU smallBatch2.1.1.1.2.1.2.1 smallBatch1.2.1.2.2.1.1.2.1))) smallBatch0.1.1.2.2.1.1.2.2) smallBatch0.1.1.2.2.1.1.1) (sV smallBatch1.1.2.2.2.2.1.2.2 smallBatch1.1.2.1.2.2.1.2.1)) smallBatch3.1.1.2.2.2.2.1) smallBatch2.1.2.1.1.1.1.1) smallBatch1.1.2.1.1.2.2.2.1) smallBatch1.1.2.1.2.2.2.1) smallBatch0.2.1.1.1.1.2.1) smallBatch2.2.1.2.2.1.1.2.1) smallBatch3.2.1.2.2.1.1.2.1) smallBatch0.2.1.2.2.1.1.2.1)) (dW (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (dV (sU (sU (sU (sU (sU smallBatch1.1.1.1.1.2.2.2.2 smallBatch3.1.1.1.2.2.2.2.1) smallBatch1.2.1.2.2.1.1.2.2) smallBatch2.2.1.2.2.1.1.2.2) smallBatch3.2.1.2.2.1.1.2.2) smallBatch0.2.1.2.2.1.1.2.2)) smallBatch1.2.1.2.2.1.2.1) smallBatch2.2.1.2.2.1.2.1) smallBatch2.1.1.2.1.2.2.2.2) smallBatch0.1.2.1.2.1.2.1) smallBatch3.1.2.1.1.2.2.1) smallBatch3.1.2.1.2.2.2.2.1) smallBatch2.1.2.2.1.1.1.2.2) smallBatch2.1.2.2.2.1.2.1) smallBatch2.2.1.1.1.2.2.2.1) smallBatch3.2.1.2.2.1.2.1) smallBatch0.2.1.2.2.1.2.1) smallBatch1.2.1.2.2.1.2.2.1))) (sW (dW (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV smallBatch0.1.1.1.2.1.2.2.2 smallBatch1.1.1.1.2.2.2.2.1) smallBatch0.1.2.1.1.1.2.2.2) smallBatch2.1.1.2.2.2.2.1) smallBatch2.1.2.1.1.2.2.1) smallBatch1.1.2.1.2.1.2.2.1) smallBatch3.1.2.1.2.2.1.2.2) smallBatch3.1.2.2.1.1.2.2.1) smallBatch3.1.2.2.2.2.2.1) smallBatch0.2.1.1.2.2.1.1) smallBatch2.2.1.2.2.1.2.2.1) smallBatch3.2.1.2.2.1.2.2.1) smallBatch0.2.1.2.2.1.2.2.1)) smallBatch1.2.1.2.2.1.2.2.2))) (sW (sW (sW smallBatch2.2.1.2.2.1.2.2.2 (dW (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV smallBatch2.1.1.1.2.2.1.1 smallBatch3.1.2.1.1.1.2.2.2) smallBatch3.1.2.2.2.1.2.2.2) smallBatch3.1.2.2.2.1.2.2.1) smallBatch2.1.2.2.1.2.2.1) smallBatch0.1.2.2.2.2.1.1) smallBatch3.2.1.1.1.1.2.1) smallBatch1.2.1.1.2.1.1.2.2) smallBatch3.2.1.2.2.1.2.2.2) smallBatch0.2.1.2.2.1.2.2.2) smallBatch1.2.1.2.2.2.1.1) smallBatch2.2.1.2.2.2.1.1))) (sW (dW (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV smallBatch0.1.1.1.2.2.1.2.1 smallBatch2.1.2.2.1.1.2.2.2) smallBatch3.1.2.1.2.1.1.1) smallBatch0.1.2.2.1.2.2.1) smallBatch0.1.2.2.2.1.2.2.2) smallBatch1.1.2.2.2.2.2.1) smallBatch0.2.1.1.1.2.1.1) smallBatch1.2.1.1.2.2.1.1) smallBatch3.2.1.2.2.2.1.1) smallBatch0.2.1.2.2.2.1.1) smallBatch1.2.1.2.2.2.1.2.1) smallBatch2.2.1.2.2.2.1.2.1)) smallBatch3.2.1.2.2.2.1.2.1)) (sW (sW (dW (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV smallBatch2.1.1.2.1.1.1.1 smallBatch1.1.2.2.2.1.1.2.1) smallBatch2.1.2.1.2.2.2.2.1) smallBatch1.1.2.2.2.1.2.2.1) smallBatch0.2.1.1.1.1.1.1) smallBatch3.2.1.1.1.1.1.2) smallBatch1.2.1.1.2.1.1.1) smallBatch1.2.1.1.2.2.2.2.1) smallBatch0.2.1.2.2.2.1.2.1) smallBatch1.2.1.2.2.2.1.2.2) smallBatch2.2.1.2.2.2.1.2.2) smallBatch3.2.1.2.2.2.1.2.2)) (dW (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV smallBatch0.1.1.2.1.1.2.2.2 smallBatch2.1.2.2.1.1.1.1) smallBatch0.1.2.2.2.2.1.2.2) smallBatch1.2.1.1.1.1.1.1) smallBatch1.2.1.1.1.1.2.2.2) smallBatch3.2.1.1.1.1.2.2.2) smallBatch1.2.1.1.1.2.2.2.2) smallBatch2.2.1.2.1.1.1.1) smallBatch0.2.1.2.2.2.1.2.2) smallBatch1.2.1.2.2.2.2.1) smallBatch2.2.1.2.2.2.2.1) smallBatch3.2.1.2.2.2.2.1))) (sW (dW (sV (sV (sV (sV smallBatch0.1.1.1.2.2.2.2.1 smallBatch0.2.1.2.2.2.2.1) smallBatch1.2.1.2.2.2.2.2.1) smallBatch2.2.1.2.2.2.2.2.1) smallBatch3.2.1.2.2.2.2.2.1)) smallBatch0.2.1.2.2.2.2.2.1)))) (sW (sW (sW (sW (dW (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV smallBatch2.1.1.2.2.1.1.1 smallBatch0.2.1.1.1.1.1.2) smallBatch2.1.2.2.2.1.1.1) smallBatch2.2.1.1.1.1.1.1) smallBatch2.2.1.1.1.2.2.1) smallBatch2.2.1.1.2.1.1.1) smallBatch3.2.1.1.2.2.1.1) smallBatch1.2.1.2.2.2.2.2.2) smallBatch2.2.1.2.2.2.2.2.2) smallBatch3.2.1.2.2.2.2.2.2) smallBatch0.2.1.2.2.2.2.2.2) smallBatch1.2.2.1.1.1.1.1)) smallBatch2.2.2.1.1.1.1.1) (sW (dW (sV (sV (sV (sV smallBatch1.1.1.2.1.1.1.1 smallBatch3.2.2.1.1.1.1.1) smallBatch0.2.2.1.1.1.1.1) smallBatch1.2.2.1.1.1.1.2) smallBatch2.2.2.1.1.1.1.2)) smallBatch3.2.2.1.1.1.1.2)) (sW (sW (dW (sV smallBatch3.1.1.2.2.1.1.1 smallBatch0.2.2.1.1.1.1.2)) (dW (sV (sV (sV (sV (sV (sV smallBatch3.1.1.2.1.2.1.2.1 smallBatch3.2.1.1.2.2.2.1) smallBatch1.2.2.1.1.1.2.1) smallBatch2.2.2.1.1.1.2.1) smallBatch3.2.2.1.1.1.2.1) smallBatch0.2.2.1.1.1.2.1) smallBatch1.2.2.1.1.1.2.2.1))) (sW (dW (sV (sV smallBatch0.1.1.2.1.2.2.2.1 smallBatch2.2.2.1.1.1.2.2.1) smallBatch3.2.2.1.1.1.2.2.1)) smallBatch0.2.2.1.1.1.2.2.1))) (sW smallBatch3.1.1.2.2.1.1.2.1 (sW (sW smallBatch1.1.1.2.2.2.1.2.2 smallBatch0.1.2.1.1.2.1.1) (sW smallBatch0.1.1.2.2.2.2.2.1 smallBatch1.2.2.1.1.1.2.2.2))))) (sW (sW (sW (sW (sW smallBatch0.1.2.1.1.2.2.1 smallBatch3.1.2.1.1.1.2.1) smallBatch3.1.2.1.1.2.2.2.1) (sW (sW smallBatch1.1.2.1.1.2.1.2.2 smallBatch0.1.2.1.1.2.1.2.2) smallBatch3.1.2.1.2.2.1.1)) (sW (sW (sW smallBatch2.1.2.1.2.1.2.1 smallBatch2.1.2.2.1.1.1.2.1) smallBatch0.1.2.1.2.1.2.2.2) (sW smallBatch3.1.2.1.2.2.1.2.1 smallBatch1.1.2.2.1.1.1.1))) (sW (sW smallBatch3.1.2.2.1.2.2.2.1 smallBatch0.1.2.1.1.2.1.2.1) (sW (sW (sW smallBatch3.1.2.2.2.1.2.1 smallBatch2.1.2.2.1.2.2.2.1) smallBatch0.1.2.2.2.1.1.1) smallBatch2.1.2.1.2.1.1.2.1)))) (sW (sW (sW (sW (sW smallBatch3.1.2.1.2.2.2.2.2 smallBatch2.1.2.2.2.2.1.2.2) (sW smallBatch1.1.2.2.1.1.2.1 smallBatch0.1.2.2.2.2.2.1)) smallBatch3.1.1.2.2.2.1.2.2) smallBatch0.1.1.2.1.2.2.1) smallBatch3.1.1.2.1.1.2.1)) smallBatch3.1.1.1.2.1.2.2.2) smallBatch1.1.1.2.1.1.2.2.2) smallBatch0.1.2.2.1.2.2.2.1)) (dZ (sW (sW (sW (sW (sW (sW (sW (sW (sW (sW (dW (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (dV (sU (sU (sU (sU (sU smallBatch3.1.1.1.2.1.1.1 smallBatch2.1.1.1.2.1.1.1) (sU smallBatch0.1.1.1.2.1.1.1 smallBatch1.1.1.1.2.1.1.1)) (sU (sU smallBatch3.1.1.1.2.1.1.2.1 smallBatch2.1.1.1.2.1.1.2.1) smallBatch0.1.1.1.2.2.1.1)) smallBatch2.2.2.1.1.1.2.2.2) smallBatch3.2.2.1.1.1.2.2.2)) smallBatch0.2.2.1.1.1.2.2.2) (sV (dV (sU (sU (sU (sU (sU smallBatch0.1.1.1.2.1.1.2.1 smallBatch1.1.1.1.2.2.1.1) smallBatch1.2.2.1.1.2.1.1) smallBatch2.2.2.1.1.2.1.1) smallBatch3.2.2.1.1.2.1.1) smallBatch0.2.2.1.1.2.1.1)) smallBatch1.2.2.1.1.2.1.2.1)) (sV (sV (dV (sU (sU smallBatch1.1.1.1.2.1.2.1 smallBatch2.2.2.1.1.2.1.2.1) smallBatch3.2.2.1.1.2.1.2.1)) smallBatch0.2.2.1.1.2.1.2.1) smallBatch2.1.1.1.2.2.2.1)) (sV smallBatch3.1.1.2.1.2.2.2.1 smallBatch0.1.1.1.2.2.2.2.2)) (sV (sV smallBatch3.1.1.2.1.2.1.2.2 smallBatch0.1.1.2.2.1.2.2.1) smallBatch1.1.2.1.1.1.2.2.1)) (sV (sV (sV smallBatch2.1.2.1.1.2.1.2.2 smallBatch2.1.2.1.2.1.1.2.2) (sV smallBatch3.1.2.1.2.1.2.2.2 smallBatch1.1.2.2.2.2.2.2.1)) smallBatch0.1.1.2.2.2.1.1)) smallBatch0.1.1.1.2.2.1.2.2) smallBatch2.1.1.1.2.2.2.2.2) smallBatch1.1.1.2.1.2.1.2.2) smallBatch2.1.1.2.2.2.1.1) smallBatch0.1.2.2.2.2.1.2.1) smallBatch1.2.2.1.1.2.1.2.2)) smallBatch2.2.2.1.1.2.1.2.2) (sW (dW (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (dV (sU (sU (sU (sU (sU smallBatch1.1.1.1.2.1.1.2.1 smallBatch0.1.1.2.2.1.2.1) smallBatch3.2.2.1.1.2.1.2.2) smallBatch0.2.2.1.1.2.1.2.2) smallBatch1.2.2.1.1.2.2.1) smallBatch2.2.2.1.1.2.2.1)) smallBatch3.2.2.1.1.2.2.1) smallBatch0.2.2.1.1.2.2.1) smallBatch3.1.1.2.2.1.1.2.2) smallBatch1.1.2.1.2.2.2.2.1) smallBatch2.1.2.1.2.1.2.2.2) smallBatch1.1.2.2.1.1.2.2.2) smallBatch0.1.2.2.1.2.1.2.2) smallBatch0.1.2.2.2.2.2.2.1) smallBatch0.2.1.1.2.1.2.1) smallBatch1.2.2.1.1.2.2.2.1) smallBatch2.2.2.1.1.2.2.2.1) smallBatch3.2.2.1.1.2.2.2.1)) smallBatch0.2.2.1.1.2.2.2.1)) (sW (sW (dW (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV smallBatch1.1.1.1.2.2.1.2.2 smallBatch1.1.2.1.1.2.2.2.2) smallBatch1.1.2.2.2.2.2.2.2) smallBatch2.1.2.2.2.2.2.2.2) smallBatch3.1.2.2.2.1.1.1) smallBatch2.2.1.1.1.1.1.2) smallBatch1.2.1.1.1.2.1.2.2) smallBatch3.2.1.1.2.1.2.2.1) smallBatch1.2.2.1.1.2.2.2.2) smallBatch2.2.2.1.1.2.2.2.2) smallBatch3.2.2.1.1.2.2.2.2) smallBatch0.2.2.1.1.2.2.2.2)) smallBatch1.2.2.1.2.1.1.1) (sW (dW (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV smallBatch2.1.1.2.1.1.2.1 smallBatch2.2.1.1.1.1.2.1) smallBatch2.2.1.1.1.1.2.2.1) smallBatch2.2.1.1.1.2.1.2.1) smallBatch1.2.1.1.1.2.2.1) smallBatch2.2.1.1.2.1.2.1) smallBatch2.2.2.1.2.1.1.1) smallBatch3.2.2.1.2.1.1.1) smallBatch0.2.2.1.2.1.1.1) smallBatch1.2.2.1.2.1.1.2.1) smallBatch2.2.2.1.2.1.1.2.1)) smallBatch3.2.2.1.2.1.1.2.1))) (sW smallBatch2.1.1.2.2.1.1.2.1 (sW smallBatch2.1.1.2.2.2.1.2.2 smallBatch0.1.2.1.2.1.1.2.1))) (sW (sW (sW smallBatch3.1.2.1.1.2.1.2.2 smallBatch0.1.2.1.2.1.2.2.1) (sW smallBatch0.1.2.2.1.2.1.2.1 smallBatch3.1.2.2.1.1.1.2.2)) smallBatch1.1.2.1.2.2.1.1)) smallBatch2.1.1.2.1.2.1.2.1) smallBatch3.1.1.2.2.2.1.2.1) smallBatch2.1.2.1.2.2.1.2.1) smallBatch0.2.1.1.1.1.2.2.2) smallBatch0.2.2.1.2.1.1.2.1))) (sZ (dZ (sW (sW (sW (sW (sW (sW (sW (sW (sW (sW (dW (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (dV (sU (sU (sU (sU smallBatch1.1.1.1.1.1.2.2.2 smallBatch1.1.1.1.2.1.2.2.1) smallBatch1.2.2.1.2.1.1.2.2) smallBatch2.2.2.1.2.1.1.2.2) smallBatch3.2.2.1.2.1.1.2.2)) (dV (sU (sU (sU (sU (sU smallBatch3.1.1.1.2.1.1.2.2 smallBatch1.1.1.2.1.2.1.2.1) smallBatch0.2.2.1.2.1.1.2.2) smallBatch1.2.2.1.2.1.2.1) smallBatch2.2.2.1.2.1.2.1) smallBatch3.2.2.1.2.1.2.1))) smallBatch0.2.2.1.2.1.2.1) smallBatch0.1.1.2.1.1.2.2.1) (sV smallBatch1.1.1.2.2.1.2.2.1 smallBatch2.1.2.1.1.1.1.2)) (sV (sV smallBatch0.1.2.2.1.1.1.2.1 smallBatch3.1.2.2.1.1.1.1) smallBatch0.1.2.1.2.2.2.2.2)) smallBatch2.1.1.2.2.1.2.1) smallBatch1.1.1.2.2.2.2.1) smallBatch3.1.2.1.1.1.2.2.1) smallBatch2.1.2.1.2.2.2.2.2) smallBatch3.2.1.1.1.2.1.2.2) smallBatch1.2.2.1.2.1.2.2.1) smallBatch2.2.2.1.2.1.2.2.1)) (dW (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (dV (sU (sU (sU (sU (sU smallBatch2.1.1.1.2.1.1.2.2 smallBatch1.1.2.1.1.2.1.2.1) smallBatch3.2.2.1.2.1.2.2.1) smallBatch0.2.2.1.2.1.2.2.1) smallBatch1.2.2.1.2.1.2.2.2) smallBatch2.2.2.1.2.1.2.2.2)) smallBatch3.2.2.1.2.1.2.2.2) smallBatch0.2.2.1.2.1.2.2.2) smallBatch2.1.1.2.2.2.1.2.1) smallBatch1.1.2.2.1.1.1.2.2) smallBatch0.1.2.1.2.2.2.1) smallBatch1.1.2.2.1.2.2.1) smallBatch1.1.2.2.2.1.1.1) smallBatch1.2.1.1.1.1.1.2) smallBatch0.2.1.1.2.2.1.2.1) smallBatch1.2.2.1.2.2.1.1) smallBatch2.2.2.1.2.2.1.1) smallBatch3.2.2.1.2.2.1.1))) smallBatch0.2.2.1.2.2.1.1) (sW (sW (dW (sV (sV smallBatch0.1.1.2.1.2.1.1 smallBatch1.2.2.1.2.2.1.2.1) smallBatch2.2.2.1.2.2.1.2.1)) smallBatch3.2.2.1.2.2.1.2.1) (sW smallBatch0.1.1.2.2.2.1.2.2 smallBatch0.2.2.1.2.2.1.2.1))) (sW (sW smallBatch3.1.2.1.2.1.2.2.1 smallBatch2.1.2.1.2.2.1.2.2) (sW (sW smallBatch0.1.2.2.1.2.1.1 smallBatch0.1.2.2.1.2.2.2.2) smallBatch1.2.2.1.2.2.1.2.2))) smallBatch3.1.1.2.2.2.1.1) smallBatch0.1.2.1.1.2.2.2.1) smallBatch2.1.2.2.1.2.1.1) smallBatch3.2.1.1.1.2.2.1) smallBatch2.2.2.1.2.2.1.2.2) smallBatch3.2.2.1.2.2.1.2.2)) smallBatch0.2.2.1.2.2.1.2.2)) (sZ (sZ (dZ (sW (sW (sW (sW (sW (sW (sW (sW (sW (sW (dW (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV smallBatch0.1.1.1.2.1.2.2.1 smallBatch1.1.1.1.2.2.2.1) smallBatch3.1.2.1.1.1.1.1) smallBatch1.1.1.2.2.2.2.2.2) smallBatch0.1.2.1.2.2.1.1) smallBatch1.1.2.1.2.1.1.1) smallBatch3.1.2.1.2.1.2.1) smallBatch2.1.2.2.1.1.2.1) smallBatch3.1.2.2.2.2.1.1) smallBatch1.2.1.1.2.1.2.2.1) smallBatch1.2.2.1.2.2.2.1) smallBatch2.2.2.1.2.2.2.1) smallBatch3.2.2.1.2.2.2.1)) (dW (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV smallBatch0.1.1.2.1.1.1.1 smallBatch0.1.2.1.2.2.1.2.1) smallBatch2.2.1.1.1.1.2.2.2) smallBatch3.2.1.1.1.1.2.2.1) smallBatch2.1.2.2.2.2.2.1) smallBatch1.2.1.1.1.2.1.1) smallBatch3.2.1.1.1.2.2.2.1) smallBatch2.2.1.1.2.2.2.1) smallBatch0.2.2.1.2.2.2.1) smallBatch1.2.2.1.2.2.2.2.1) smallBatch2.2.2.1.2.2.2.2.1) smallBatch3.2.2.1.2.2.2.2.1))) (sW (dW (sV smallBatch1.1.1.2.1.2.2.2.2 smallBatch0.2.2.1.2.2.2.2.1)) smallBatch1.2.2.1.2.2.2.2.2)) (sW smallBatch0.1.2.1.2.2.2.2.1 smallBatch0.1.2.2.1.1.2.1)) smallBatch0.1.2.1.2.2.1.2.2) smallBatch2.1.2.1.2.2.2.1) smallBatch3.1.2.2.2.1.1.2.2) smallBatch2.2.1.1.2.1.1.2.1) smallBatch2.2.2.1.2.2.2.2.2) smallBatch3.2.2.1.2.2.2.2.2) smallBatch0.2.2.1.2.2.2.2.2)) (dZ (sW (sW (sW (sW (sW (sW (sW (sW (sW (sW (dW (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (dV (sU (sU (sU (sU smallBatch1.1.1.1.2.1.1.2.2 smallBatch1.2.2.2.1.1.1.1) smallBatch2.2.2.2.1.1.1.1) smallBatch3.2.2.2.1.1.1.1) smallBatch0.2.2.2.1.1.1.1)) smallBatch1.2.2.2.1.1.1.2.1) smallBatch2.2.2.2.1.1.1.2.1) smallBatch3.1.1.2.2.2.2.2.1) smallBatch2.1.2.2.1.2.1.2.2) smallBatch2.1.2.2.1.1.2.2.1) smallBatch1.1.2.2.2.1.1.2.2) smallBatch1.1.2.2.2.2.1.2.1) smallBatch0.2.1.1.1.1.2.2.1) smallBatch3.2.2.2.1.1.1.2.1) smallBatch0.2.2.2.1.1.1.2.1) smallBatch1.2.2.2.1.1.1.2.2) smallBatch2.2.2.2.1.1.1.2.2)) smallBatch3.2.2.2.1.1.1.2.2) smallBatch0.2.2.2.1.1.1.2.2) (sW smallBatch1.1.2.2.1.1.1.2.1 smallBatch2.1.2.2.2.1.2.2.1)) smallBatch3.1.2.2.2.2.1.2.2) smallBatch3.2.1.1.1.1.1.1) smallBatch3.2.1.1.2.1.1.1) smallBatch2.2.1.1.2.2.1.1) smallBatch1.2.2.2.1.1.2.1) smallBatch2.2.2.2.1.1.2.1) smallBatch3.2.2.2.1.1.2.1))) (sZ (dZ (sW (sW (sW (sW (sW (sW (sW (sW (sW (sW (dW (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV smallBatch3.1.1.2.1.1.1.2.2 smallBatch1.1.1.2.2.1.1.2.1) smallBatch1.1.2.1.2.2.2.2.2) smallBatch1.1.2.1.2.1.2.1) smallBatch3.1.2.2.1.1.2.1) smallBatch3.1.2.2.1.2.2.1) smallBatch1.1.2.2.2.1.2.1) smallBatch2.1.2.2.2.2.2.2.1) smallBatch3.2.1.1.2.1.1.2.2) smallBatch0.2.2.2.1.1.2.1) smallBatch1.2.2.2.1.1.2.2.1) smallBatch2.2.2.2.1.1.2.2.1) smallBatch3.2.2.2.1.1.2.2.1)) (dW (sV (sV (sV (sV (sV (sV smallBatch1.1.1.2.1.1.2.2.1 smallBatch1.2.1.1.2.2.1.2.2) smallBatch0.2.2.2.1.1.2.2.1) smallBatch1.2.2.2.1.1.2.2.2) smallBatch2.2.2.2.1.1.2.2.2) smallBatch3.2.2.2.1.1.2.2.2) smallBatch0.2.2.2.1.1.2.2.2))) (sW smallBatch0.1.2.1.1.1.2.2.1 smallBatch1.2.2.2.1.2.1.1)) (sW (sW smallBatch2.1.2.2.1.2.1.2.1 smallBatch1.1.2.2.2.2.1.1) smallBatch2.2.2.2.1.2.1.1)) smallBatch3.1.2.2.1.2.1.1) smallBatch0.1.2.2.2.2.2.2.2) smallBatch0.2.1.1.1.2.2.2.2) smallBatch2.2.1.1.2.2.2.2.1) smallBatch3.2.2.2.1.2.1.1) smallBatch0.2.2.2.1.2.1.1) smallBatch1.2.2.2.1.2.1.2.1)) smallBatch2.2.2.2.1.2.1.2.1))) (sZ (sZ (sZ smallBatch3.2.2.2.1.2.1.2.1 (dZ (sW (sW (sW (sW (sW (sW (sW (sW (sW (sW (dW (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV smallBatch1.1.1.1.2.2.2.2.2 smallBatch3.2.1.1.1.2.1.1) smallBatch0.2.1.1.1.2.1.2.1) smallBatch1.2.1.1.1.1.2.1) smallBatch2.2.1.1.1.2.1.2.2) smallBatch2.2.1.1.2.1.1.2.2) smallBatch0.2.2.2.1.2.1.2.1) smallBatch1.2.2.2.1.2.1.2.2) smallBatch2.2.2.2.1.2.1.2.2) smallBatch3.2.2.2.1.2.1.2.2) smallBatch0.2.2.2.1.2.1.2.2)) smallBatch1.2.2.2.1.2.2.1) smallBatch0.1.2.2.1.1.2.2.1) smallBatch2.2.1.1.1.2.2.2.2) smallBatch0.2.1.1.2.1.1.2.1) smallBatch3.2.1.1.2.1.1.2.1) smallBatch3.2.1.1.2.2.1.2.1) smallBatch2.2.2.2.1.2.2.1) smallBatch3.2.2.2.1.2.2.1) smallBatch0.2.2.2.1.2.2.1) smallBatch1.2.2.2.1.2.2.2.1))) (sZ (dZ (sW (sW (sW (sW (sW (sW (sW (sW (sW (sW (dW (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV (sV smallBatch1.1.1.2.1.2.2.2.1 smallBatch3.1.2.2.2.2.2.2.2) smallBatch1.1.2.2.1.2.2.2.2) smallBatch1.2.1.1.1.1.2.2.1) smallBatch0.2.1.1.1.2.1.2.2) smallBatch0.2.1.1.1.2.2.1) smallBatch3.2.1.1.2.1.2.2.2) smallBatch2.2.2.2.1.2.2.2.1) smallBatch3.2.2.2.1.2.2.2.1) smallBatch0.2.2.2.1.2.2.2.1) smallBatch1.2.2.2.1.2.2.2.2) smallBatch2.2.2.2.1.2.2.2.2)) smallBatch1.1.2.1.1.1.2.1) smallBatch2.1.2.2.1.2.2.2.2) smallBatch1.1.2.2.1.2.1.1) smallBatch3.2.1.1.1.2.1.2.1) smallBatch2.2.1.1.2.1.2.2.1) smallBatch0.2.1.1.2.2.2.1) smallBatch3.2.2.2.1.2.2.2.2) smallBatch0.2.2.2.1.2.2.2.2) smallBatch1.2.2.2.2.1.1.1) smallBatch2.2.2.2.2.1.1.1)) smallBatch3.2.2.2.2.1.1.1)) (sZ (sZ (dZ (sW (sW (sW (sW (sW (sW (sW (sW (sW (sW (dW (sV (sV smallBatch2.1.1.2.1.1.2.2.1 smallBatch0.2.2.2.2.1.1.1) smallBatch1.2.2.2.2.1.1.2.1)) smallBatch0.1.2.1.1.2.2.2.2) smallBatch2.1.2.2.2.2.1.2.1) smallBatch2.1.2.2.2.2.1.1) smallBatch1.2.1.1.2.1.1.2.1) smallBatch1.2.1.1.2.2.1.2.1) smallBatch0.2.1.1.2.2.2.2.1) smallBatch2.2.2.2.2.1.1.2.1) smallBatch3.2.2.2.2.1.1.2.1) smallBatch0.2.2.2.2.1.1.2.1) smallBatch1.2.2.2.2.1.1.2.2)) (dZ (sW (sW (sW (sW (sW (sW (sW (sW (sW (sW (dW (sV (sV (sV (sV (sV smallBatch1.1.1.2.1.2.2.1 smallBatch2.2.2.2.2.1.1.2.2) smallBatch3.2.2.2.2.1.1.2.2) smallBatch0.2.2.2.2.1.1.2.2) smallBatch1.2.2.2.2.1.2.1) smallBatch2.2.2.2.2.1.2.1)) smallBatch3.2.2.2.2.1.2.1) smallBatch3.1.2.2.2.2.2.2.1) smallBatch0.2.1.1.2.1.1.1) smallBatch0.2.1.1.2.1.2.2.1) smallBatch1.2.1.1.2.2.2.1) smallBatch1.2.1.1.2.2.2.2.2) smallBatch0.2.2.2.2.1.2.1) smallBatch1.2.2.2.2.1.2.2.1) smallBatch2.2.2.2.2.1.2.2.1) smallBatch3.2.2.2.2.1.2.2.1))) (sZ (dZ (sW (sW (sW (sW (sW (sW (sW (sW (sW (sW smallBatch0.1.1.2.2.2.1.2.1 smallBatch3.1.2.2.1.2.1.2.2) smallBatch0.2.2.2.2.1.2.2.1) smallBatch2.2.1.1.2.2.1.2.2) smallBatch2.2.1.1.2.2.1.2.1) smallBatch0.2.1.1.2.2.1.2.2) smallBatch0.2.1.1.2.2.2.2.2) smallBatch1.2.2.2.2.1.2.2.2) smallBatch2.2.2.2.2.1.2.2.2) smallBatch3.2.2.2.2.1.2.2.2) smallBatch0.2.2.2.2.1.2.2.2)) smallBatch1.2.2.2.2.2.1.1)))) (sZ (sZ (sZ (sZ (dZ (sW (sW (sW (sW (sW (sW (sW (sW (sW (sW smallBatch0.1.1.2.2.1.2.2.2 smallBatch1.1.2.2.1.2.1.2.1) smallBatch1.2.1.1.1.2.1.2.1) smallBatch2.2.1.1.1.2.1.1) smallBatch3.2.1.1.2.1.2.1) smallBatch2.2.1.1.2.2.2.2.2) smallBatch2.2.2.2.2.2.1.1) smallBatch3.2.2.2.2.2.1.1) smallBatch0.2.2.2.2.2.1.1) smallBatch1.2.2.2.2.2.1.2.1) smallBatch2.2.2.2.2.2.1.2.1)) smallBatch3.2.2.2.2.2.1.2.1) (sZ (dZ (sW (sW (sW (sW (sW (sW (sW (sW (sW (sW smallBatch2.1.1.2.2.2.2.2.2 smallBatch0.1.2.2.2.1.1.2.1) smallBatch0.2.1.1.1.2.2.2.1) smallBatch1.2.1.1.1.2.2.2.1) smallBatch0.2.1.1.2.1.2.2.2) smallBatch3.2.1.1.2.2.2.2.1) smallBatch0.2.2.2.2.2.1.2.1) smallBatch1.2.2.2.2.2.1.2.2) smallBatch2.2.2.2.2.2.1.2.2) smallBatch3.2.2.2.2.2.1.2.2) smallBatch0.2.2.2.2.2.1.2.2)) smallBatch1.2.2.2.2.2.2.1)) (sZ (sZ smallBatch1.1.2.1.1.1.1.2 (dZ (sW smallBatch3.1.1.2.2.2.2.2.2 smallBatch2.2.2.2.2.2.2.1))) (sZ (dZ (sW (sW (sW (sW (sW (sW (sW (sW (sW smallBatch0.1.2.1.1.1.1.2 smallBatch1.2.1.1.2.1.2.1) smallBatch0.2.1.1.2.1.1.2.2) smallBatch3.2.1.1.2.2.1.2.2) smallBatch1.2.1.2.1.1.1.1) smallBatch3.2.2.2.2.2.2.1) smallBatch0.2.2.2.2.2.2.1) smallBatch1.2.2.2.2.2.2.2.1) smallBatch2.2.2.2.2.2.2.2.1) smallBatch3.2.2.2.2.2.2.2.1)) smallBatch0.2.2.2.2.2.2.2.1))) (sZ (sZ (sZ smallBatch1.2.2.2.2.2.2.2.2 (dZ (sW smallBatch2.1.2.1.1.2.2.2.2 smallBatch2.2.2.2.2.2.2.2.2))) smallBatch3.2.2.2.2.2.2.2.2) (sZ (sZ smallBatch2.1.2.1.1.2.2.2.1 (dZ (sW smallBatch3.1.2.2.1.2.2.2.2 smallBatch0.2.2.2.2.2.2.2.2))) smallBatch2.1.2.1.2.1.2.2.1)))) (sZ (sZ (sZ (sZ (sZ smallBatch3.1.2.2.1.2.1.2.1 smallBatch0.1.2.2.1.1.2.2.2) smallBatch1.1.2.2.1.2.1.2.2) (sZ (sZ smallBatch3.1.2.2.1.1.2.2.2 smallBatch2.1.2.2.2.1.1.2.1) smallBatch2.1.2.2.2.1.2.2.2)) (sZ (sZ smallBatch3.1.2.1.2.2.2.1 smallBatch3.1.2.2.2.1.1.2.1) smallBatch3.1.2.2.1.1.1.2.1)) smallBatch1.1.1.2.2.2.1.1)) smallBatch2.1.1.2.1.1.1.2) smallBatch3.1.2.1.1.2.2.2.2) smallBatch1.2.1.1.2.1.2.2.2)

theorem exclude : ¬ OddPair (2^58) :=
  exclude_of_accept (t:=Data.tab) Data.valid
    (fun _ h g => cover_accepted rfl checked h g)

theorem lower {a b c : Nat} (h : Sum a b c) : 2^58 ≤ c :=
  le_of_not_gt (fun lt => exclude (oddPair_of_lt h lt))

theorem lowFourfull :
    let f := fun n : ℕ => 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p^4 ∣ n
    ∀ a b c : ℕ, a.Coprime b → a+b=c → f a → f b → f c → 2^58 ≤ c := by
  intro f a b c cop eq fa fb fc
  exact lower (a := a) (b := b) ⟨fa,fb,fc,cop,eq⟩

end Ref939.Low
