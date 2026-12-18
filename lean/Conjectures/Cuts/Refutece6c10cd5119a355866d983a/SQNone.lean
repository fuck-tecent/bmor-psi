import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.SQCheck

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

noncomputable section
namespace Next672.SQ

variable {m p a b x y z f g u v w t A B : ℕ}

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
def parity (a b : ℕ) : Bool :=
  (List.range 16).all fun t => t % 2 == 0 || (List.range 16).all fun w =>
    (roots 16 ((w^2+a*t^2) % 16)).isEmpty || (roots 16 ((w^2+b*t^2) % 16)).isEmpty

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma even_t (h : parity a b = true) (e : u^2=w^2+a*t^2) (r : v^2=w^2+b*t^2) :
    2∣t := by
  have s := List.all_eq_true.mp h (t % 16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [Bool.or_eq_true] at s
  rcases s with he|h'
  · rw [beq_iff_eq,Nat.mod_mod_of_dvd _ (by decide : 2∣16)] at he
    exact Nat.dvd_of_mod_eq_zero he
  have j := List.all_eq_true.mp h' (w % 16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hn := root_mem (by decide : 0<16) e
  have hn' := root_mem (by decide : 0<16) r
  rw [Bool.or_eq_true] at j
  rcases j with f|f
  · rw [List.isEmpty_iff.mp f] at hn;simp at hn
  · rw [List.isEmpty_iff.mp f] at hn';simp at hn'

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma even_pm (e : u^2=w^2+a*t^2) (ht : 2∣t) : 2∣u+w ∧ 2∣u-w := by
  have h : u^2 % 2=w^2 % 2 := by
    rw [e,Nat.add_mod, Nat.mod_eq_zero_of_dvd
      (dvd_mul_of_dvd_right (dvd_pow ht (by decide : 2 ≠ 0)) _), add_zero,Nat.mod_mod]
  have sub (q : ℕ) : q^2 % 2=q % 2 := by
    rw [Nat.pow_mod]
    have m := Nat.mod_lt q (by decide : 0<2)
    interval_cases q % 2 <;> decide
  rw [sub,sub] at h
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
def sol (a b t : ℕ) := 0<t ∧ ∃ u v w : ℕ, 0<w ∧ u^2=w^2+a*t^2 ∧ v^2=w^2+b*t^2

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma cancel_sol (hp : p.Prime) (ht : 0<t) (hw : 0<w) (dw : p∣w) (dt : p∣t)
    (e : u^2=w^2+a*t^2) (r : v^2=w^2+b*t^2) :
    ∃ t'<t, sol a b t' := by
  have get {k c : ℕ} (f : k^2=w^2+c*t^2) : p∣k := hp.dvd_of_dvd_pow (n:=2) (by
    rw [f];exact dvd_add (dvd_pow dw (by decide))
      (dvd_mul_of_dvd_right (dvd_pow dt (by decide)) _))
  obtain ⟨s,rfl⟩ := get e
  obtain ⟨q,rfl⟩ := get r
  obtain ⟨w',rfl⟩ := dw
  obtain ⟨t',rfl⟩ := dt
  have h : 0<t' := Nat.pos_of_mul_pos_left ht
  have l : t'<p*t' := by have := Nat.mul_le_mul_right t' hp.two_le;omega
  refine ⟨t',l,h,s,q,w',Nat.pos_of_mul_pos_left hw,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
    rw [←mul_pow,e];ring
  · apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
    rw [←mul_pow,r];ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma smaller {P Q R : ℕ}
    (hP : part P z) (hQ : part Q z) (hR : part R z)
    (ep : 2∣P) (_eq : 2∣Q) (dt : 2∣t) (ht : 0<t)
    (pp : 0<P) (pq : 0<Q)
    (e : P*R=P*Q+a*t^2) (f : Q*R=P*Q+b*t^2) : ∃ t'<t, sol a b t' := by
  obtain ⟨k,x⟩ := hP.2.2
  obtain ⟨l,y⟩ := hQ.2.2
  obtain ⟨r,s⟩ := hR.2.2
  have uu : (z*k*r)^2=P*R := by rw [x,s];ring
  have vv : (z*l*r)^2=Q*R := by rw [y,s];ring
  have ww : (z*k*l)^2=P*Q := by rw [x,y];ring
  have pos : 0<z*k*l := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h] at ww
    exact (Nat.mul_pos pp pq).ne' (by simpa using ww.symm)
  have dw : 2∣z*k*l := Nat.prime_two.dvd_of_dvd_pow (n:=2)
    (by rw [ww];exact dvd_mul_of_dvd_left ep _)
  exact cancel_sol Nat.prime_two ht pos dw dt (u:=z*k*r) (v:=z*l*r)
    (by rw [uu,ww,e]) (by rw [vv,ww,f])

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem descent (ha : b<a) (hb : 0<b) (odd : parity a b = true)
    (ms : List (ℕ × ℕ)) (pass : discharge a b ms = true) (t : ℕ) : ¬sol a b t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rintro ⟨ht,u,v,w,hw,e,r⟩
    suffices g : ∃ t'<t, sol a b t' by
      obtain ⟨h,l,q⟩ := g
      exact ih h l q
    by_cases hc : w.Coprime t
    · have dt := even_t odd e r
      have uw := (from_pair e hw (hb.trans ha) ht).1
      have vw := (from_pair r hw hb ht).1
      obtain ⟨x,hx⟩ := exists_part (show 0<u+w by omega)
      obtain ⟨f,hf⟩ := exists_part (show 0<u-w by omega)
      obtain ⟨y,hy⟩ := exists_part (show 0<v+w by omega)
      obtain ⟨g,hg⟩ := exists_part (show 0<v-w by omega)
      obtain ⟨z,hz⟩ := exists_part (show 0<u+v by omega)
      rcases forced pass ha hb hw ht hc e r hx hf hy hg hz with ⟨rfl,hyz⟩|⟨rfl,hgz⟩
      · rw [hyz] at hy
        apply smaller hx hy hz (even_pm e dt).1 (even_pm r dt).1 dt ht (by omega) (by omega)
        · nlinarith
        · nlinarith
      · rw [hgz] at hg
        apply smaller hf hg hz (even_pm e dt).2 (even_pm r dt).2 dt ht (by omega) (by omega)
        · have pr := Nat.sub_add_cancel uw.le
          have ps := Nat.sub_add_cancel vw.le
          generalize u-w=U at pr ⊢
          generalize v-w=V at ps ⊢
          rw [←pr] at e
          rw [←ps] at r
          rw [←pr,←ps]
          nlinarith only [e,r]
        · have pr := Nat.sub_add_cancel uw.le
          have ps := Nat.sub_add_cancel vw.le
          generalize u-w=U at pr ⊢
          generalize v-w=V at ps ⊢
          rw [←pr] at e
          rw [←ps] at r
          rw [←pr,←ps]
          nlinarith only [e,r]
    · obtain ⟨p,hp,dw,dt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      exact cancel_sol hp ht hw dw dt e r

end Next672.SQ
end

end

section

noncomputable section
namespace Next672.SQ

variable {n i j l a b f η u w : ℕ} {B : ℕ → ℕ}

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
structure Frame (n : ℕ) (B : ℕ → ℕ) : Prop where
  pos : ∀ i, 0 < B i
  center : ∃ z : ℕ, n.factorial * B 0 = z^2
  shape : ∀ i, 0 < i → i≤n → IsSquare (i*B i)
  link : ∀ i l, i < l → l≤n → l*B i=i*B l+(l-i)*B 0

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma orient (P : AP) (hw : P.IsPower 2) (h : P.Pattern 2 0 ∨ P.Pattern 2 P.n) :
    ∃ B, Frame P.n B := by
  rcases h with h|h
  · refine ⟨P.term,P.term_pos,?_,?_,?_⟩
    · simpa [indexFac] using P.central hw h (Nat.zero_le _)
    · intro i il ih
      simpa [gap] using P.off_square hw h (Nat.zero_le _) ih il.ne'
    · intro i l il _
      have e := Nat.sub_add_cancel il.le
      generalize l-i=t at e ⊢
      rw [←e]
      unfold AP.term
      ring
  · refine ⟨fun i => P.term (P.n-i),fun _ => P.term_pos _,?_,?_,?_⟩
    · simpa [indexFac] using P.central hw h le_rfl
    · intro i il ih
      have g : gap (P.n-i) P.n = i := by unfold gap;omega
      simpa only [g] using P.off_square hw h le_rfl (show P.n-i≤P.n by omega) (by omega)
    · intro i l il le
      dsimp
      have k (i : ℕ) (hi : i≤P.n) : P.term (P.n-i) + i*P.d=P.term P.n := by
        unfold AP.term;rw [add_assoc,←Nat.add_mul,Nat.sub_add_cancel hi]
      have e := Nat.sub_add_cancel il.le
      suffices q : l*P.term (P.n-i)+l*i*P.d = i*P.term (P.n-l)+(l-i)*P.term P.n+l*i*P.d from
        Nat.add_right_cancel q
      calc
        _ = l*(P.term (P.n-i)+i*P.d) := by ring
        _ = (l-i+i)*P.term P.n := by rw [k i (by omega),e]
        _ = (l-i)*P.term P.n+i*(P.term (P.n-l)+l*P.d) := by rw [k l le];ring
        _ = _ := by ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma rescale (H : Frame n B) (h : i < l) (le : l≤n)
    (hi : i*B i=u^2) (hl : l*B l=w^2) (hy : n.factorial*B 0=η^2)
    (hf : f^2*(l-i)=a*i*l*n.factorial) (j : ℕ) :
    (f*j*l*u)^2=(f*i*j*w)^2+a*(i*j*l*η)^2 := by
  calc
    _ = f^2*j^2*i*l*(l*B i) := by rw [show f^2*j^2*i*l*(l*B i)=f^2*j^2*l^2*(i*B i) by ring,hi];ring
    _ = f^2*i^2*j^2*(l*B l)+(f^2*(l-i))*j^2*i*l*B 0 := by rw [H.link _ _ h le];ring
    _ = (f*i*j*w)^2+a*(i*j*l)^2*(n.factorial*B 0) := by rw [hf,hl];ring
    _ = _ := by rw [hy];ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma Frame.elim (H : Frame n B) (none : ∀ t, ¬sol a b t)
    (i j l f : ℕ) (pi : 0 < i) (pj : 0 < j) (il : i < l) (jl : j < l) (le : l≤n) (pf : 0 < f)
    (hf : f^2*(l-i)=a*i*l*n.factorial) (hg : f^2*(l-j)=b*j*l*n.factorial) : False := by
  obtain ⟨η,hη⟩ := H.center
  obtain ⟨u,hu⟩ := (isSquare_iff_exists_sq _).mp (H.shape _ pi (by omega))
  obtain ⟨v,hv⟩ := (isSquare_iff_exists_sq _).mp (H.shape _ pj (by omega))
  obtain ⟨w,hw⟩ := (isSquare_iff_exists_sq _).mp (H.shape _ (show 0 < l by omega) le)
  have py : 0 < η := Nat.pos_of_ne_zero (by
    intro h;rw [h] at hη
    exact (Nat.mul_pos (Nat.factorial_pos _) (H.pos _)).ne' (by simpa using hη))
  have pw : 0 < w := Nat.pos_of_ne_zero (by
    intro h;rw [h] at hw
    exact (Nat.mul_pos (pi.trans il) (H.pos _)).ne' (by simpa using hw))
  have pl := pi.trans il
  have e := rescale H il le hu hw hη hf j
  have r := rescale H jl le hv hw hη hg i
  rw [show f*j*i*w=f*i*j*w by ring,show j*i*l*η=i*j*l*η by ring] at r
  exact none (i*j*l*η) ⟨by positivity,_,_,f*i*j*w,by positivity,e,r⟩

end Next672.SQ
end

end

section

noncomputable section
namespace Next672.SQ

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
theorem disc6 : discharge 20 5 [(8,2),(3,3)] = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
theorem disc7 : discharge 6 1 [(8,2),(3,3),(5,5),(16,2)] = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
theorem disc8 : discharge 50 8 [(8,2),(3,3),(5,5),(7,7),(16,2)] = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
theorem disc11 : discharge 10 3 [(8,2),(3,3),(5,5),(7,7),(16,2)] = true := by decide +kernel
end Next672.SQ
end

end

section

noncomputable section
namespace Next672.SQ

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
theorem disc9 : discharge 189 84 [(8,2),(5,5),(9,3)] = true := by decide +kernel
end Next672.SQ
end

end

section

noncomputable section
namespace Next672.SQ

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
theorem disc12 : discharge 441 56 [(8,2),(3,3),(5,5),(16,2),(49,7)] = true := by decide +kernel
end Next672.SQ
end

end

section

noncomputable section
namespace Next672.SQ

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem no6 : ∀ t, ¬sol 20 5 t :=
  descent (by decide) (by decide) (by decide +kernel) [(8,2),(3,3)] disc6

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem no7 : ∀ t, ¬sol 6 1 t :=
  descent (by decide) (by decide) (by decide +kernel) [(8,2),(3,3),(5,5),(16,2)] disc7

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem no8 : ∀ t, ¬sol 50 8 t :=
  descent (by decide) (by decide) (by decide +kernel) [(8,2),(3,3),(5,5),(7,7),(16,2)] disc8

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem no9 : ∀ t, ¬sol 189 84 t :=
  descent (by decide) (by decide) (by decide +kernel) [(8,2),(5,5),(9,3)] disc9

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem no11 : ∀ t, ¬sol 10 3 t :=
  descent (by decide) (by decide) (by decide +kernel) [(8,2),(3,3),(5,5),(7,7),(16,2)] disc11

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem no12 : ∀ t, ¬sol 441 56 t :=
  descent (by decide) (by decide) (by decide +kernel) [(8,2),(3,3),(5,5),(16,2),(49,7)] disc12

end Next672.SQ
end

end
