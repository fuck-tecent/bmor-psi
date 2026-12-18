import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.FPoint1
import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.FPoint3
import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.FPoint7
import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.FPoint11
import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.FPointLast
import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.HeightCore
import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.Shapes
import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.Branches

namespace Ref939.High.W.Mid
open P939.Tame

variable {x e c : ℕ}

private theorem even_iff {n : ℕ} (h : 0 < n) :
    (n.mod 2).beq 0 = true ↔ 1 ≤ n.factorization 2 := by
  rw [← Nat.prime_two.pow_dvd_iff_le_factorization h.ne',pow_one,Nat.dvd_iff_mod_eq_zero]
  exact Iff.of_eq Nat.beq_eq

private theorem price_of_val {u v w z n : ℕ} {p q r : Bool}
    (h : 4 ≤ n) (eq : n = 7*z + 6*w + 5*v + 4*u)
    (a : p = true ↔ 1 ≤ v) (b : q = true ↔ 1 ≤ w) (c : r = true ↔ 1 ≤ z) :
    103 + (bif p then 17 else bif q then 35 else bif r then 31 else 22) ≤
      if 8 ≤ n then 164 else if 7 ≤ n then 134 else if 6 ≤ n then 138
      else if 5 ≤ n then 120 else if 1 ≤ n then 125 else 0 := by
  cases p <;> cases q <;> cases r <;> simp at a b c ⊢ <;> split_ifs <;> omega

theorem price_form_new (E : Form e) (he : 0 < e) (h : 16 ∣ e) :
    103 + cost2New E.v E.w E.z ≤ penaltyBits2 e := by
  have hu := E.hu
  have hv := E.hv
  have hw := E.hw
  have hz := E.hz
  have hex : e.factorization 2 = 7*E.z.factorization 2 + 6*E.w.factorization 2 +
      5*E.v.factorization 2 + 4*E.u.factorization 2 := by
    conv_lhs => rw [← E.eq]
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)]
    simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Finsupp.add_apply]
  have h₄ : 4 ≤ e.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization he.ne').mp h
  refine (price_of_val h₄ hex (even_iff hv) (even_iff hw) (even_iff hz)).trans_eq ?_
  unfold penaltyBits2
  simp only [← Nat.prime_two.pow_dvd_iff_le_factorization he.ne']
  norm_num


private theorem index_exists {R : ℕ} (hr : 0 < R) (s : Ref939.Sum x e c) :
    ∃ i, i < R ∧ i*c ≤ R*x ∧ (R-(i+1))*c ≤ R*e := by
  let i := R*x/c
  have heq : R*x + R*e = R*c := by rw [← mul_add,s.eq]
  have hp := s.fc.1
  have hh := s.fb.1
  have hi : i < R := (Nat.div_lt_iff_lt_mul hp).mpr (by
    have hpos := Nat.mul_pos hr hh
    omega)
  refine ⟨i,hi,Nat.div_mul_le_self _ _,?_⟩
  have hrem : R*x < (i+1)*c := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self i)
  rw [Nat.sub_mul]
  omega

theorem cost_eq (v w z : ℕ) : cost v w z = regionKey v w z := by
  change z^41*w^29*v^16 = v^16*w^29*z^41
  ac_rfl

theorem cost3_eq (v w z : ℕ) : cost3 v w z = extraBits v w z := by
  have fee (m p r : ℕ) : (bif (m.mod p).beq 0 then r else 0) =
      (if p ∣ m then r else 0) := by
    split_ifs with h
    · rw [show (m.mod p).beq 0 = true from Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd h)]
      rfl
    · rw [show (m.mod p).beq 0 = false from Bool.eq_false_iff.mpr
        fun n => h (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp n))]
      rfl
  change ((bif (w.mod 3).beq 0 then 36 else (0:ℕ)) +
          (bif (v.mod 5).beq 0 then 65 else 0) +
          (bif (z.mod 7).beq 0 then 53 else 0)) = _
  rw [fee,fee,fee]
  rfl

theorem weightX_eq (v w z : ℕ) :
    weightX v w z = 2^(extraBits v w z) * regionKey v w z := by
  change cost v w z <<< cost3 v w z = _
  rw [Nat.shiftLeft_eq,cost_eq,cost3_eq,mul_comm]

theorem price2_eq (v w z : ℕ) :
    price2 v w z = 2^(cost2New v w z + extraBits v w z) * regionKey v w z := by
  change cost v w z <<< (cost3 v w z + cost2New v w z) = _
  rw [Nat.shiftLeft_eq,cost_eq,cost3_eq,add_comm,mul_comm]

private theorem odd_twist {D t n : ℕ} (eq : D*t^4=n) (ho : ¬2 ∣ n) :
    n ≡ D [MOD 16] := by
  have ht : ¬2 ∣ t := by
    intro h
    apply ho
    rw [← eq]
    exact dvd_mul_of_dvd_right (dvd_pow h (by decide : 4 ≠ 0)) _
  rw [← eq]
  simpa only [mul_one] using (odd_four ht).mul_left D

private theorem positive_twist (X : Form x) : 0 < twist X.v X.w X.z := by
  have hv := X.hv
  have hw := X.hw
  have hz := X.hz
  change 0 < X.z^7*X.w^6*X.v^5
  positivity

namespace Project

variable (l : Window)

private theorem odd_cost (X : Form x) (s : Ref939.Sum x e c)
    {i : ℕ} (lo : 2^l.h ≤ c) (hl : 26 ≤ l.h)
    (hr : 0 < l.R) (hp : 0 < l.P)
    (hi : i ≤ l.R) (hd : i*c ≤ l.R*x)
    (ha : l.P^2*(l.R-i) ≤ l.root i ^2*l.R) :
    l.leftA i (weightX X.v X.w X.z) < l.limit i := by
  have ht := weighted_part s.primitive s.eq s.fb.beal s.fc.beal
    X.eq X.hu X.hv X.hw X.hz lo hl hr hp hi hd ha
  rw [Window.leftA,weightX_eq,← mul_assoc,← pow_add]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.add_le_add_right (Nat.le_add_right _ (penaltyBits x)) _))))) ht

private theorem even_cost (E : Form e) (s : Ref939.Sum x e c)
    {i : ℕ} (lo : 2^l.h ≤ c) (hl : 26 ≤ l.h)
    (hr : 0 < l.R) (hp : 0 < l.P)
    (hd : l.right i*c ≤ l.R*e)
    (ha : l.P^2*(l.R-l.right i) ≤ l.root (l.right i)^2*l.R)
    (hz : 16 ∣ e) :
    l.rightA i (price2 E.v E.w E.z) < l.limit (l.right i) := by
  have ht := weighted_part2 s.primitive.bac ((add_comm ..).trans s.eq) s.fa.beal s.fc.beal
    E.eq E.hu E.hv E.hw E.hz lo hl hr hp (Nat.sub_le ..) hd ha
  rw [Window.rightA,price2_eq,← mul_assoc,← pow_add,← add_assoc,add_assoc (7*l.h) 103]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.add_le_add_right (Nat.add_le_add_left (price_form_new E s.fb.1 hz) _) _))))) ht

private theorem total_cost (C : Form c) (s : Ref939.Sum x e c)
    {i : ℕ} (lo : 2^l.h ≤ c) (hl : 26 ≤ l.h) (hr : 0 < l.R) (hp : 0 < l.P)
    (hx : i*c ≤ l.R*x) (he : l.right i*c ≤ l.R*e)
    (ha : l.P^2*(l.R-i) ≤ l.root i^2*l.R)
    (hb : l.P^2*(l.R-l.right i) ≤ l.root (l.right i)^2*l.R)
    (hK : l.K = weightX C.v C.w C.z) :
    l.totalA < l.totalB i := by
  have hm := weighted_total s.primitive.cab s.eq s.fa.beal s.fb.beal
    C.eq C.hu C.hv C.hw C.hz lo hl hr hp hx he hb ha
  rw [add_comm (l.root (l.right i))] at hm
  rw [Window.totalA,hK,weightX_eq,← mul_assoc,← pow_add]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.add_le_add_right (Nat.le_add_right _ (penaltyBits c)) _)))) hm

theorem solve (p : Project) (hr : 0 < p.l.R) (hp : 0 < p.l.P) (hl : 26 ≤ p.l.h)
    (ok : p.l.checked) (cov : p.q.Slice 0 band) (grow : p.q.grows) (run : p.Passed)
    (rate : p.q.price = price2)
    (X : Form x) (E : Form e) (C : Form c) (s : Ref939.Sum x e c)
    (ho : ¬2 ∣ x) (hz : 16 ∣ e) (lo : 2^p.l.h ≤ c)
    (hiC : c < band) (hT : band ≤ p.l.C*(p.l.T+1)^4)
    (hC : twist C.v C.w C.z = p.l.C) (hK : p.l.K = weightX C.v C.w C.z)
    (hs : p.l.nsq → 1 < X.v*X.z) (ht : p.l.nsq → 1 < E.v*E.z)
    (sq : 1 < X.v*X.z ∨ 1 < E.v*E.z) : False := by
  let l := p.l
  have eqx : twist X.v X.w X.z * X.u^4 = x := X.eq
  have eqe : twist E.v E.w E.z * E.u^4 = e := E.eq
  have eqc : l.C * C.u^4 = c := by rw [← hC]; exact C.eq
  have ub : C.u ≤ l.T := by
    by_contra! bad
    exact hiC.not_ge (hT.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bad _)).trans_eq eqc))
  have lt : c < cap := s.caps.1
  have hx : x < cap := lt_of_le_of_lt (s.eq ▸ Nat.le_add_right x e) lt
  have he : e < cap := lt_of_le_of_lt (s.eq ▸ Nat.le_add_left e x) lt
  have hco : ¬2 ∣ c := by have := s.eq; omega
  have heq : x ≡ c [MOD 16] := by
    rw [← s.eq]
    exact Nat.ModEq.symm (Nat.add_modEq_left_iff.mpr hz)
  have hm : twist X.v X.w X.z % 16 = l.C % 16 :=
    (odd_twist eqx ho).symm.trans (heq.trans (odd_twist eqc hco))
  have hcx : x.Coprime l.C := s.primitive.ac.of_dvd_right (dvd_of_mul_right_eq _ eqc)
  have hce : e.Coprime l.C := s.swap.primitive.ac.of_dvd_right (dvd_of_mul_right_eq _ eqc)
  have check := ok
  unfold Window.checked at check
  simp only [Bool.and_eq_true] at check
  obtain ⟨h1,h2⟩ := l.base_low X E hx he hcx hce hs ht hm check.1.1
  obtain ⟨i,hi,a,b⟩ := index_exists hr s
  obtain ⟨ha,hb⟩ := l.root_ok ok hi
  have hxpos : 0 < weightX X.v X.w X.z := by
    apply lt_of_lt_of_le _ (cost_le_x ..)
    have hv := X.hv
    have hw := X.hw
    have hz' := X.hz
    change 0 < X.z^41*X.w^29*X.v^16
    positivity
  obtain ⟨p1,p2⟩ := l.permits h1 (h2.trans (weightENew_ge E.v E.w E.z (cost E.v E.w E.z) (cost3 E.v E.w E.z))) hxpos ok hi
    ⟨total_cost l C s lo hl hr hp a b ha hb hK,odd_cost l X s lo hl hr hp hi.le a ha,
      even_cost l E s lo hl hr hp b hb hz⟩
  have hh : Case l.C l.T (twist X.v X.w X.z) (twist E.v E.w E.z) C.u X.u E.u :=
    ⟨hC ▸ positive_twist C,positive_twist X,positive_twist E,C.hu,X.hu,E.hu,ub,
     eqc.trans_lt lt,by rw [eqx,eqe]; exact s.cop,by rw [eqx,eqe,eqc]; exact s.eq⟩
  have hx' : x < band := lt_of_le_of_lt (s.eq ▸ Nat.le_add_right x e) hiC
  have he' : e < band := lt_of_le_of_lt (s.eq ▸ Nat.le_add_left e x) hiC
  have hepos : 0 < price2 E.v E.w E.z := by
    apply lt_of_lt_of_le _ ((cost_le_e E.v E.w E.z).trans
      (weightENew_ge E.v E.w E.z (cost E.v E.w E.z) (cost3 E.v E.w E.z)))
    have hv := E.hv
    have hw := E.hw
    have hz' := E.hz
    change 0 < E.z^41*E.w^29*E.v^16
    positivity
  exact p.exclude cov grow run X E
    ⟨hh,hx',he',ho,l.odd_live X hx hcx hs hm,hm,ht,sq⟩ hz
      (by rw [rate]; exact hepos) p1 (by rw [rate]; exact p2)

end Project
end Ref939.High.W.Mid

namespace Ref939.Middle
open High.W.Mid

variable {a b c : ℕ}

private theorem orient64 (s : Sum a b c) (h : c % 2 = 1) :
    ∃ x e : ℕ, Sum x e c ∧ ¬2 ∣ x ∧ 16 ∣ e := by
  have := s.eq
  by_cases he : 2 ∣ b
  · exact ⟨a,b,s,by omega,s.fb.2 2 Nat.prime_two he⟩
  · exact ⟨b,a,s.swap,he,s.fa.2 2 Nat.prime_two (by omega)⟩

theorem exclude (p : Sum a b c) (lo : 2^64 ≤ c) (hi : c < 2^66) : False := by
  obtain ⟨x,e,s,ho,he⟩ := orient64 p (p.odd_top (by omega))
  obtain ⟨C⟩ := s.fc.canonical
  obtain ⟨X⟩ := s.fa.canonical
  obtain ⟨E⟩ := s.fb.canonical
  obtain ⟨sq,hX,hY⟩ := s.twists (by omega) X E C
  obtain ⟨w,⟨z,v|v|v|v|v|v⟩|⟨z,v⟩⟩ := P939.Tame.top64 s.primitive.cab s.eq
    s.fa.beal s.fb.beal C.eq C.hu C.hv C.hw C.hz C.sf lo
  · have ns : ¬ 1 < C.v*C.z := by rw [v,z]; decide
    exact M64F1.scene.solve (by decide +kernel) (by decide +kernel) (by decide +kernel)
      M64F1.checked MENew.full MENew.grows M64F1.complete rfl
      X E C s ho he lo hi (by decide +kernel) (by rw [v,w,z]; decide +kernel)
      (by rw [v,w,z]; decide +kernel)
      (fun _ => hX.resolve_right ns) (fun _ => hY.resolve_right ns) sq
  · exact M64F3.scene.solve (by decide +kernel) (by decide +kernel) (by decide +kernel)
      M64F3.checked MENew.full MENew.grows M64F3.complete rfl
      X E C s ho he lo hi (by decide +kernel) (by rw [v,w,z]; decide +kernel)
      (by rw [v,w,z]; decide +kernel)
      (fun h => nomatch (show false = true from h)) (fun h => nomatch (show false = true from h)) sq
  · exact M64F7.scene.solve (by decide +kernel) (by decide +kernel) (by decide +kernel)
      M64F7.checked MENew.full MENew.grows M64F7.complete rfl
      X E C s ho he lo hi (by decide +kernel) (by rw [v,w,z]; decide +kernel)
      (by rw [v,w,z]; decide +kernel)
      (fun h => nomatch (show false = true from h)) (fun h => nomatch (show false = true from h)) sq
  · exact M64F11.scene.solve (by decide +kernel) (by decide +kernel) (by decide +kernel)
      M64F11.checked MENew.full MENew.grows M64F11.complete rfl
      X E C s ho he lo hi (by decide +kernel) (by rw [v,w,z]; decide +kernel)
      (by rw [v,w,z]; decide +kernel)
      (fun h => nomatch (show false = true from h)) (fun h => nomatch (show false = true from h)) sq
  · exact M64F13.scene.solve (by decide +kernel) (by decide +kernel) (by decide +kernel)
      M64F13.checked MENew.full MENew.grows M64F13.complete rfl
      X E C s ho he lo hi (by decide +kernel) (by rw [v,w,z]; decide +kernel)
      (by rw [v,w,z]; decide +kernel)
      (fun h => nomatch (show false = true from h)) (fun h => nomatch (show false = true from h)) sq
  · exact M64F17.scene.solve (by decide +kernel) (by decide +kernel) (by decide +kernel)
      M64F17.checked MENew.full MENew.grows M64F17.complete rfl
      X E C s ho he lo hi (by decide +kernel) (by rw [v,w,z]; decide +kernel)
      (by rw [v,w,z]; decide +kernel)
      (fun h => nomatch (show false = true from h)) (fun h => nomatch (show false = true from h)) sq
  · exact M64FZ3.scene.solve (by decide +kernel) (by decide +kernel) (by decide +kernel)
      M64FZ3.checked MENew.full MENew.grows M64FZ3.complete rfl
      X E C s ho he lo hi (by decide +kernel) (by rw [v,w,z]; decide +kernel)
      (by rw [v,w,z]; decide +kernel)
      (fun h => nomatch (show false = true from h)) (fun h => nomatch (show false = true from h)) sq

end Ref939.Middle
