import Conjectures.Goldbach.Anon16Fermat5p17.NRows
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/- Signed Newton identities are checked by equating the two natural-number
   sums in each row. The offset nt represents zero on either side. -/
namespace Fermat517.NormCert


private theorem newton_head {c t : ℤ} {y : ℕ} (hc : c=1) (ht : t=(y:ℤ)-nt) :
    c*t+0=(y:ℤ)-nt := by rw [hc,ht,one_mul,add_zero]

private theorem newton_start {c t e : ℤ} {y u v : ℕ}
    (hc : c=1) (ht : t=(y:ℤ)-nt) (he : e=(u:ℤ)-v) :
    c*t+e=((y+u:ℕ):ℤ)-(nt+v:ℕ) := by
  rw [hc,ht,he,Nat.cast_add,Nat.cast_add]
  ring

private theorem newton_step {c t e : ℤ} {x y u v : ℕ}
    (hc : c=(x:ℤ)-nt) (ht : t=(y:ℤ)-nt) (he : e=(u:ℤ)-v) :
    c*t+e=((x*y+nt*nt+u:ℕ):ℤ)-(x*nt+nt*y+v:ℕ) := by
  rw [hc,ht,he]
  simp only [Nat.cast_add,Nat.cast_mul]
  ring

private theorem newton_last {c t : ℤ} {x y : ℕ}
    (hc : c=(x:ℤ)-nt) (ht : t=(y:ℤ)-nt) :
    c*t+0=((x*y+nt*nt:ℕ):ℤ)-(x*nt+nt*y:ℕ) := by
  rw [hc,ht]
  simp only [Nat.cast_add,Nat.cast_mul]
  ring

private def chk (c t : ℕ → ℤ) (j : ℕ) :=
  let k := j+1
  (k:ℤ) * c k + ((List.range k).map fun i => c i * t (k-i)).sum == 0

private theorem newton_row {c t : ℕ → ℤ} {j x u v : ℕ}
    (hx : c (j+1)=(x:ℤ)-nt)
    (he : ((List.range (j+1)).map fun i => c i * t (j+1-i)).sum = (u:ℤ)-v)
    (hb : Nat.beq (Nat.add (Nat.mul (j+1) x) u) (Nat.add (Nat.mul (j+1) nt) v) = true) :
    chk c t j = true := by
  have h : (j+1)*x+u = (j+1)*nt+v := Nat.eq_of_beq_eq_true hb
  have hh := congrArg (fun n : ℕ => (n:ℤ)) h
  simp only [Nat.cast_add,Nat.cast_mul] at hh
  apply beq_iff_eq.mpr
  rw [hx,he,Nat.cast_add]
  linear_combination hh

private theorem newton_output {q x : ℕ} {c : ℕ → ℤ}
    (hx : c 17=(x:ℤ)-nt)
    (h : (Nat.beq (Nat.add x q) nt || Nat.beq (Nat.add nt q) x) = true) :
    (c 17).natAbs = q := by
  rw [Bool.or_eq_true,Nat.beq_eq,Nat.beq_eq] at h
  change x+q=nt ∨ nt+q=x at h
  rw [hx]
  omega

private theorem sound_1 {c t : ℕ → ℤ} {t1 a1 : ℕ}
    (hc0 : c 0 = 1)
    (hc1 : c 1 = (a1:ℤ)-nt) (ht1 : t 1 = (t1:ℤ)-nt)
    (hb :
    let u1 :=  t1
    let v1 :=  nt
    Nat.beq (Nat.add (Nat.mul 1 a1) u1) (Nat.add (Nat.mul 1 nt) v1) = true) :
    chk c t 0 = true := by
  let u1 :=  t1
  let v1 :=  nt
  exact newton_row (c:=c) (t:=t) (j:=0) (u:=u1) (v:=v1) hc1
      (newton_head hc0 ht1) hb

private theorem sound_2 {c t : ℕ → ℤ} {t1 t2 a1 a2 : ℕ}
    (hc0 : c 0 = 1)
    (hc1 : c 1 = (a1:ℤ)-nt) (ht1 : t 1 = (t1:ℤ)-nt)
    (hc2 : c 2 = (a2:ℤ)-nt) (ht2 : t 2 = (t2:ℤ)-nt)
    (hb :
    let u2 :=  (Nat.add t2 (Nat.add (Nat.mul a1 t1) (Nat.mul nt nt)))
    let v2 :=  (Nat.add nt (Nat.add (Nat.mul a1 nt) (Nat.mul nt t1)))
    Nat.beq (Nat.add (Nat.mul 2 a2) u2) (Nat.add (Nat.mul 2 nt) v2) = true) :
    chk c t 1 = true := by
  let u2 :=  (Nat.add t2 (Nat.add (Nat.mul a1 t1) (Nat.mul nt nt)))
  let v2 :=  (Nat.add nt (Nat.add (Nat.mul a1 nt) (Nat.mul nt t1)))
  exact newton_row (c:=c) (t:=t) (j:=1) (u:=u2) (v:=v2) hc2
      (newton_start hc0 ht2 (newton_last hc1 ht1)) hb

private theorem sound_3 {c t : ℕ → ℤ} {t1 t2 t3 a1 a2 a3 : ℕ}
    (hc0 : c 0 = 1)
    (hc1 : c 1 = (a1:ℤ)-nt) (ht1 : t 1 = (t1:ℤ)-nt)
    (hc2 : c 2 = (a2:ℤ)-nt) (ht2 : t 2 = (t2:ℤ)-nt)
    (hc3 : c 3 = (a3:ℤ)-nt) (ht3 : t 3 = (t3:ℤ)-nt)
    (hb :
    let u3 :=  (Nat.add t3 (Nat.add (Nat.add (Nat.mul a1 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a2 t1) (Nat.mul nt nt))))
    let v3 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a2 nt) (Nat.mul nt t1))))
    Nat.beq (Nat.add (Nat.mul 3 a3) u3) (Nat.add (Nat.mul 3 nt) v3) = true) :
    chk c t 2 = true := by
  let u3 :=  (Nat.add t3 (Nat.add (Nat.add (Nat.mul a1 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a2 t1) (Nat.mul nt nt))))
  let v3 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a2 nt) (Nat.mul nt t1))))
  exact newton_row (c:=c) (t:=t) (j:=2) (u:=u3) (v:=v3) hc3
      (newton_start hc0 ht3 (newton_step hc1 ht2 (newton_last hc2 ht1))) hb

private theorem sound_4 {c t : ℕ → ℤ} {t1 t2 t3 t4 a1 a2 a3 a4 : ℕ}
    (hc0 : c 0 = 1)
    (hc1 : c 1 = (a1:ℤ)-nt) (ht1 : t 1 = (t1:ℤ)-nt)
    (hc2 : c 2 = (a2:ℤ)-nt) (ht2 : t 2 = (t2:ℤ)-nt)
    (hc3 : c 3 = (a3:ℤ)-nt) (ht3 : t 3 = (t3:ℤ)-nt)
    (hc4 : c 4 = (a4:ℤ)-nt) (ht4 : t 4 = (t4:ℤ)-nt)
    (hb :
    let u4 :=  (Nat.add t4 (Nat.add (Nat.add (Nat.mul a1 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a3 t1) (Nat.mul nt nt)))))
    let v4 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a3 nt) (Nat.mul nt t1)))))
    Nat.beq (Nat.add (Nat.mul 4 a4) u4) (Nat.add (Nat.mul 4 nt) v4) = true) :
    chk c t 3 = true := by
  let u4 :=  (Nat.add t4 (Nat.add (Nat.add (Nat.mul a1 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a3 t1) (Nat.mul nt nt)))))
  let v4 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a3 nt) (Nat.mul nt t1)))))
  exact newton_row (c:=c) (t:=t) (j:=3) (u:=u4) (v:=v4) hc4
      (newton_start hc0 ht4 (newton_step hc1 ht3 (newton_step hc2 ht2 (newton_last hc3 ht1)))) hb

private theorem sound_5 {c t : ℕ → ℤ} {t1 t2 t3 t4 t5 a1 a2 a3 a4 a5 : ℕ}
    (hc0 : c 0 = 1)
    (hc1 : c 1 = (a1:ℤ)-nt) (ht1 : t 1 = (t1:ℤ)-nt)
    (hc2 : c 2 = (a2:ℤ)-nt) (ht2 : t 2 = (t2:ℤ)-nt)
    (hc3 : c 3 = (a3:ℤ)-nt) (ht3 : t 3 = (t3:ℤ)-nt)
    (hc4 : c 4 = (a4:ℤ)-nt) (ht4 : t 4 = (t4:ℤ)-nt)
    (hc5 : c 5 = (a5:ℤ)-nt) (ht5 : t 5 = (t5:ℤ)-nt)
    (hb :
    let u5 :=  (Nat.add t5 (Nat.add (Nat.add (Nat.mul a1 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a4 t1) (Nat.mul nt nt))))))
    let v5 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a4 nt) (Nat.mul nt t1))))))
    Nat.beq (Nat.add (Nat.mul 5 a5) u5) (Nat.add (Nat.mul 5 nt) v5) = true) :
    chk c t 4 = true := by
  let u5 :=  (Nat.add t5 (Nat.add (Nat.add (Nat.mul a1 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a4 t1) (Nat.mul nt nt))))))
  let v5 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a4 nt) (Nat.mul nt t1))))))
  exact newton_row (c:=c) (t:=t) (j:=4) (u:=u5) (v:=v5) hc5
      (newton_start hc0 ht5 (newton_step hc1 ht4 (newton_step hc2 ht3 (newton_step hc3 ht2 (newton_last hc4 ht1))))) hb

private theorem sound_6 {c t : ℕ → ℤ} {t1 t2 t3 t4 t5 t6 a1 a2 a3 a4 a5 a6 : ℕ}
    (hc0 : c 0 = 1)
    (hc1 : c 1 = (a1:ℤ)-nt) (ht1 : t 1 = (t1:ℤ)-nt)
    (hc2 : c 2 = (a2:ℤ)-nt) (ht2 : t 2 = (t2:ℤ)-nt)
    (hc3 : c 3 = (a3:ℤ)-nt) (ht3 : t 3 = (t3:ℤ)-nt)
    (hc4 : c 4 = (a4:ℤ)-nt) (ht4 : t 4 = (t4:ℤ)-nt)
    (hc5 : c 5 = (a5:ℤ)-nt) (ht5 : t 5 = (t5:ℤ)-nt)
    (hc6 : c 6 = (a6:ℤ)-nt) (ht6 : t 6 = (t6:ℤ)-nt)
    (hb :
    let u6 :=  (Nat.add t6 (Nat.add (Nat.add (Nat.mul a1 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a5 t1) (Nat.mul nt nt)))))))
    let v6 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a5 nt) (Nat.mul nt t1)))))))
    Nat.beq (Nat.add (Nat.mul 6 a6) u6) (Nat.add (Nat.mul 6 nt) v6) = true) :
    chk c t 5 = true := by
  let u6 :=  (Nat.add t6 (Nat.add (Nat.add (Nat.mul a1 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a5 t1) (Nat.mul nt nt)))))))
  let v6 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a5 nt) (Nat.mul nt t1)))))))
  exact newton_row (c:=c) (t:=t) (j:=5) (u:=u6) (v:=v6) hc6
      (newton_start hc0 ht6 (newton_step hc1 ht5 (newton_step hc2 ht4 (newton_step hc3 ht3 (newton_step hc4 ht2 (newton_last hc5 ht1)))))) hb

private theorem sound_7 {c t : ℕ → ℤ} {t1 t2 t3 t4 t5 t6 t7 a1 a2 a3 a4 a5 a6 a7 : ℕ}
    (hc0 : c 0 = 1)
    (hc1 : c 1 = (a1:ℤ)-nt) (ht1 : t 1 = (t1:ℤ)-nt)
    (hc2 : c 2 = (a2:ℤ)-nt) (ht2 : t 2 = (t2:ℤ)-nt)
    (hc3 : c 3 = (a3:ℤ)-nt) (ht3 : t 3 = (t3:ℤ)-nt)
    (hc4 : c 4 = (a4:ℤ)-nt) (ht4 : t 4 = (t4:ℤ)-nt)
    (hc5 : c 5 = (a5:ℤ)-nt) (ht5 : t 5 = (t5:ℤ)-nt)
    (hc6 : c 6 = (a6:ℤ)-nt) (ht6 : t 6 = (t6:ℤ)-nt)
    (hc7 : c 7 = (a7:ℤ)-nt) (ht7 : t 7 = (t7:ℤ)-nt)
    (hb :
    let u7 :=  (Nat.add t7 (Nat.add (Nat.add (Nat.mul a1 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a6 t1) (Nat.mul nt nt))))))))
    let v7 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a6 nt) (Nat.mul nt t1))))))))
    Nat.beq (Nat.add (Nat.mul 7 a7) u7) (Nat.add (Nat.mul 7 nt) v7) = true) :
    chk c t 6 = true := by
  let u7 :=  (Nat.add t7 (Nat.add (Nat.add (Nat.mul a1 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a6 t1) (Nat.mul nt nt))))))))
  let v7 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a6 nt) (Nat.mul nt t1))))))))
  exact newton_row (c:=c) (t:=t) (j:=6) (u:=u7) (v:=v7) hc7
      (newton_start hc0 ht7 (newton_step hc1 ht6 (newton_step hc2 ht5 (newton_step hc3 ht4 (newton_step hc4 ht3 (newton_step hc5 ht2 (newton_last hc6 ht1))))))) hb

private theorem sound_8 {c t : ℕ → ℤ} {t1 t2 t3 t4 t5 t6 t7 t8 a1 a2 a3 a4 a5 a6 a7 a8 : ℕ}
    (hc0 : c 0 = 1)
    (hc1 : c 1 = (a1:ℤ)-nt) (ht1 : t 1 = (t1:ℤ)-nt)
    (hc2 : c 2 = (a2:ℤ)-nt) (ht2 : t 2 = (t2:ℤ)-nt)
    (hc3 : c 3 = (a3:ℤ)-nt) (ht3 : t 3 = (t3:ℤ)-nt)
    (hc4 : c 4 = (a4:ℤ)-nt) (ht4 : t 4 = (t4:ℤ)-nt)
    (hc5 : c 5 = (a5:ℤ)-nt) (ht5 : t 5 = (t5:ℤ)-nt)
    (hc6 : c 6 = (a6:ℤ)-nt) (ht6 : t 6 = (t6:ℤ)-nt)
    (hc7 : c 7 = (a7:ℤ)-nt) (ht7 : t 7 = (t7:ℤ)-nt)
    (hc8 : c 8 = (a8:ℤ)-nt) (ht8 : t 8 = (t8:ℤ)-nt)
    (hb :
    let u8 :=  (Nat.add t8 (Nat.add (Nat.add (Nat.mul a1 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a7 t1) (Nat.mul nt nt)))))))))
    let v8 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a7 nt) (Nat.mul nt t1)))))))))
    Nat.beq (Nat.add (Nat.mul 8 a8) u8) (Nat.add (Nat.mul 8 nt) v8) = true) :
    chk c t 7 = true := by
  let u8 :=  (Nat.add t8 (Nat.add (Nat.add (Nat.mul a1 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a7 t1) (Nat.mul nt nt)))))))))
  let v8 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a7 nt) (Nat.mul nt t1)))))))))
  exact newton_row (c:=c) (t:=t) (j:=7) (u:=u8) (v:=v8) hc8
      (newton_start hc0 ht8 (newton_step hc1 ht7 (newton_step hc2 ht6 (newton_step hc3 ht5 (newton_step hc4 ht4 (newton_step hc5 ht3 (newton_step hc6 ht2 (newton_last hc7 ht1)))))))) hb

private theorem sound_9 {c t : ℕ → ℤ} {t1 t2 t3 t4 t5 t6 t7 t8 t9 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℕ}
    (hc0 : c 0 = 1)
    (hc1 : c 1 = (a1:ℤ)-nt) (ht1 : t 1 = (t1:ℤ)-nt)
    (hc2 : c 2 = (a2:ℤ)-nt) (ht2 : t 2 = (t2:ℤ)-nt)
    (hc3 : c 3 = (a3:ℤ)-nt) (ht3 : t 3 = (t3:ℤ)-nt)
    (hc4 : c 4 = (a4:ℤ)-nt) (ht4 : t 4 = (t4:ℤ)-nt)
    (hc5 : c 5 = (a5:ℤ)-nt) (ht5 : t 5 = (t5:ℤ)-nt)
    (hc6 : c 6 = (a6:ℤ)-nt) (ht6 : t 6 = (t6:ℤ)-nt)
    (hc7 : c 7 = (a7:ℤ)-nt) (ht7 : t 7 = (t7:ℤ)-nt)
    (hc8 : c 8 = (a8:ℤ)-nt) (ht8 : t 8 = (t8:ℤ)-nt)
    (hc9 : c 9 = (a9:ℤ)-nt) (ht9 : t 9 = (t9:ℤ)-nt)
    (hb :
    let u9 :=  (Nat.add t9 (Nat.add (Nat.add (Nat.mul a1 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a8 t1) (Nat.mul nt nt))))))))))
    let v9 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a8 nt) (Nat.mul nt t1))))))))))
    Nat.beq (Nat.add (Nat.mul 9 a9) u9) (Nat.add (Nat.mul 9 nt) v9) = true) :
    chk c t 8 = true := by
  let u9 :=  (Nat.add t9 (Nat.add (Nat.add (Nat.mul a1 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a8 t1) (Nat.mul nt nt))))))))))
  let v9 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a8 nt) (Nat.mul nt t1))))))))))
  exact newton_row (c:=c) (t:=t) (j:=8) (u:=u9) (v:=v9) hc9
      (newton_start hc0 ht9 (newton_step hc1 ht8 (newton_step hc2 ht7 (newton_step hc3 ht6 (newton_step hc4 ht5 (newton_step hc5 ht4 (newton_step hc6 ht3 (newton_step hc7 ht2 (newton_last hc8 ht1))))))))) hb

private theorem sound_10 {c t : ℕ → ℤ} {t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : ℕ}
    (hc0 : c 0 = 1)
    (hc1 : c 1 = (a1:ℤ)-nt) (ht1 : t 1 = (t1:ℤ)-nt)
    (hc2 : c 2 = (a2:ℤ)-nt) (ht2 : t 2 = (t2:ℤ)-nt)
    (hc3 : c 3 = (a3:ℤ)-nt) (ht3 : t 3 = (t3:ℤ)-nt)
    (hc4 : c 4 = (a4:ℤ)-nt) (ht4 : t 4 = (t4:ℤ)-nt)
    (hc5 : c 5 = (a5:ℤ)-nt) (ht5 : t 5 = (t5:ℤ)-nt)
    (hc6 : c 6 = (a6:ℤ)-nt) (ht6 : t 6 = (t6:ℤ)-nt)
    (hc7 : c 7 = (a7:ℤ)-nt) (ht7 : t 7 = (t7:ℤ)-nt)
    (hc8 : c 8 = (a8:ℤ)-nt) (ht8 : t 8 = (t8:ℤ)-nt)
    (hc9 : c 9 = (a9:ℤ)-nt) (ht9 : t 9 = (t9:ℤ)-nt)
    (hc10 : c 10 = (a10:ℤ)-nt) (ht10 : t 10 = (t10:ℤ)-nt)
    (hb :
    let u10 :=  (Nat.add t10 (Nat.add (Nat.add (Nat.mul a1 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a9 t1) (Nat.mul nt nt)))))))))))
    let v10 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a9 nt) (Nat.mul nt t1)))))))))))
    Nat.beq (Nat.add (Nat.mul 10 a10) u10) (Nat.add (Nat.mul 10 nt) v10) = true) :
    chk c t 9 = true := by
  let u10 :=  (Nat.add t10 (Nat.add (Nat.add (Nat.mul a1 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a9 t1) (Nat.mul nt nt)))))))))))
  let v10 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a9 nt) (Nat.mul nt t1)))))))))))
  exact newton_row (c:=c) (t:=t) (j:=9) (u:=u10) (v:=v10) hc10
      (newton_start hc0 ht10 (newton_step hc1 ht9 (newton_step hc2 ht8 (newton_step hc3 ht7 (newton_step hc4 ht6 (newton_step hc5 ht5 (newton_step hc6 ht4 (newton_step hc7 ht3 (newton_step hc8 ht2 (newton_last hc9 ht1)))))))))) hb

private theorem sound_11 {c t : ℕ → ℤ} {t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : ℕ}
    (hc0 : c 0 = 1)
    (hc1 : c 1 = (a1:ℤ)-nt) (ht1 : t 1 = (t1:ℤ)-nt)
    (hc2 : c 2 = (a2:ℤ)-nt) (ht2 : t 2 = (t2:ℤ)-nt)
    (hc3 : c 3 = (a3:ℤ)-nt) (ht3 : t 3 = (t3:ℤ)-nt)
    (hc4 : c 4 = (a4:ℤ)-nt) (ht4 : t 4 = (t4:ℤ)-nt)
    (hc5 : c 5 = (a5:ℤ)-nt) (ht5 : t 5 = (t5:ℤ)-nt)
    (hc6 : c 6 = (a6:ℤ)-nt) (ht6 : t 6 = (t6:ℤ)-nt)
    (hc7 : c 7 = (a7:ℤ)-nt) (ht7 : t 7 = (t7:ℤ)-nt)
    (hc8 : c 8 = (a8:ℤ)-nt) (ht8 : t 8 = (t8:ℤ)-nt)
    (hc9 : c 9 = (a9:ℤ)-nt) (ht9 : t 9 = (t9:ℤ)-nt)
    (hc10 : c 10 = (a10:ℤ)-nt) (ht10 : t 10 = (t10:ℤ)-nt)
    (hc11 : c 11 = (a11:ℤ)-nt) (ht11 : t 11 = (t11:ℤ)-nt)
    (hb :
    let u11 :=  (Nat.add t11 (Nat.add (Nat.add (Nat.mul a1 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a10 t1) (Nat.mul nt nt))))))))))))
    let v11 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a10 nt) (Nat.mul nt t1))))))))))))
    Nat.beq (Nat.add (Nat.mul 11 a11) u11) (Nat.add (Nat.mul 11 nt) v11) = true) :
    chk c t 10 = true := by
  let u11 :=  (Nat.add t11 (Nat.add (Nat.add (Nat.mul a1 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a10 t1) (Nat.mul nt nt))))))))))))
  let v11 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a10 nt) (Nat.mul nt t1))))))))))))
  exact newton_row (c:=c) (t:=t) (j:=10) (u:=u11) (v:=v11) hc11
      (newton_start hc0 ht11 (newton_step hc1 ht10 (newton_step hc2 ht9 (newton_step hc3 ht8 (newton_step hc4 ht7 (newton_step hc5 ht6 (newton_step hc6 ht5 (newton_step hc7 ht4 (newton_step hc8 ht3 (newton_step hc9 ht2 (newton_last hc10 ht1))))))))))) hb

private theorem sound_12 {c t : ℕ → ℤ} {t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : ℕ}
    (hc0 : c 0 = 1)
    (hc1 : c 1 = (a1:ℤ)-nt) (ht1 : t 1 = (t1:ℤ)-nt)
    (hc2 : c 2 = (a2:ℤ)-nt) (ht2 : t 2 = (t2:ℤ)-nt)
    (hc3 : c 3 = (a3:ℤ)-nt) (ht3 : t 3 = (t3:ℤ)-nt)
    (hc4 : c 4 = (a4:ℤ)-nt) (ht4 : t 4 = (t4:ℤ)-nt)
    (hc5 : c 5 = (a5:ℤ)-nt) (ht5 : t 5 = (t5:ℤ)-nt)
    (hc6 : c 6 = (a6:ℤ)-nt) (ht6 : t 6 = (t6:ℤ)-nt)
    (hc7 : c 7 = (a7:ℤ)-nt) (ht7 : t 7 = (t7:ℤ)-nt)
    (hc8 : c 8 = (a8:ℤ)-nt) (ht8 : t 8 = (t8:ℤ)-nt)
    (hc9 : c 9 = (a9:ℤ)-nt) (ht9 : t 9 = (t9:ℤ)-nt)
    (hc10 : c 10 = (a10:ℤ)-nt) (ht10 : t 10 = (t10:ℤ)-nt)
    (hc11 : c 11 = (a11:ℤ)-nt) (ht11 : t 11 = (t11:ℤ)-nt)
    (hc12 : c 12 = (a12:ℤ)-nt) (ht12 : t 12 = (t12:ℤ)-nt)
    (hb :
    let u12 :=  (Nat.add t12 (Nat.add (Nat.add (Nat.mul a1 t11) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a10 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a11 t1) (Nat.mul nt nt)))))))))))))
    let v12 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t11)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a10 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a11 nt) (Nat.mul nt t1)))))))))))))
    Nat.beq (Nat.add (Nat.mul 12 a12) u12) (Nat.add (Nat.mul 12 nt) v12) = true) :
    chk c t 11 = true := by
  let u12 :=  (Nat.add t12 (Nat.add (Nat.add (Nat.mul a1 t11) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a10 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a11 t1) (Nat.mul nt nt)))))))))))))
  let v12 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t11)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a10 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a11 nt) (Nat.mul nt t1)))))))))))))
  exact newton_row (c:=c) (t:=t) (j:=11) (u:=u12) (v:=v12) hc12
      (newton_start hc0 ht12 (newton_step hc1 ht11 (newton_step hc2 ht10 (newton_step hc3 ht9 (newton_step hc4 ht8 (newton_step hc5 ht7 (newton_step hc6 ht6 (newton_step hc7 ht5 (newton_step hc8 ht4 (newton_step hc9 ht3 (newton_step hc10 ht2 (newton_last hc11 ht1)))))))))))) hb

private theorem sound_13 {c t : ℕ → ℤ} {t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : ℕ}
    (hc0 : c 0 = 1)
    (hc1 : c 1 = (a1:ℤ)-nt) (ht1 : t 1 = (t1:ℤ)-nt)
    (hc2 : c 2 = (a2:ℤ)-nt) (ht2 : t 2 = (t2:ℤ)-nt)
    (hc3 : c 3 = (a3:ℤ)-nt) (ht3 : t 3 = (t3:ℤ)-nt)
    (hc4 : c 4 = (a4:ℤ)-nt) (ht4 : t 4 = (t4:ℤ)-nt)
    (hc5 : c 5 = (a5:ℤ)-nt) (ht5 : t 5 = (t5:ℤ)-nt)
    (hc6 : c 6 = (a6:ℤ)-nt) (ht6 : t 6 = (t6:ℤ)-nt)
    (hc7 : c 7 = (a7:ℤ)-nt) (ht7 : t 7 = (t7:ℤ)-nt)
    (hc8 : c 8 = (a8:ℤ)-nt) (ht8 : t 8 = (t8:ℤ)-nt)
    (hc9 : c 9 = (a9:ℤ)-nt) (ht9 : t 9 = (t9:ℤ)-nt)
    (hc10 : c 10 = (a10:ℤ)-nt) (ht10 : t 10 = (t10:ℤ)-nt)
    (hc11 : c 11 = (a11:ℤ)-nt) (ht11 : t 11 = (t11:ℤ)-nt)
    (hc12 : c 12 = (a12:ℤ)-nt) (ht12 : t 12 = (t12:ℤ)-nt)
    (hc13 : c 13 = (a13:ℤ)-nt) (ht13 : t 13 = (t13:ℤ)-nt)
    (hb :
    let u13 :=  (Nat.add t13 (Nat.add (Nat.add (Nat.mul a1 t12) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t11) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a10 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a11 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a12 t1) (Nat.mul nt nt))))))))))))))
    let v13 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t12)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t11)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a10 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a11 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a12 nt) (Nat.mul nt t1))))))))))))))
    Nat.beq (Nat.add (Nat.mul 13 a13) u13) (Nat.add (Nat.mul 13 nt) v13) = true) :
    chk c t 12 = true := by
  let u13 :=  (Nat.add t13 (Nat.add (Nat.add (Nat.mul a1 t12) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t11) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a10 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a11 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a12 t1) (Nat.mul nt nt))))))))))))))
  let v13 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t12)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t11)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a10 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a11 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a12 nt) (Nat.mul nt t1))))))))))))))
  exact newton_row (c:=c) (t:=t) (j:=12) (u:=u13) (v:=v13) hc13
      (newton_start hc0 ht13 (newton_step hc1 ht12 (newton_step hc2 ht11 (newton_step hc3 ht10 (newton_step hc4 ht9 (newton_step hc5 ht8 (newton_step hc6 ht7 (newton_step hc7 ht6 (newton_step hc8 ht5 (newton_step hc9 ht4 (newton_step hc10 ht3 (newton_step hc11 ht2 (newton_last hc12 ht1))))))))))))) hb

private theorem sound_14 {c t : ℕ → ℤ} {t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : ℕ}
    (hc0 : c 0 = 1)
    (hc1 : c 1 = (a1:ℤ)-nt) (ht1 : t 1 = (t1:ℤ)-nt)
    (hc2 : c 2 = (a2:ℤ)-nt) (ht2 : t 2 = (t2:ℤ)-nt)
    (hc3 : c 3 = (a3:ℤ)-nt) (ht3 : t 3 = (t3:ℤ)-nt)
    (hc4 : c 4 = (a4:ℤ)-nt) (ht4 : t 4 = (t4:ℤ)-nt)
    (hc5 : c 5 = (a5:ℤ)-nt) (ht5 : t 5 = (t5:ℤ)-nt)
    (hc6 : c 6 = (a6:ℤ)-nt) (ht6 : t 6 = (t6:ℤ)-nt)
    (hc7 : c 7 = (a7:ℤ)-nt) (ht7 : t 7 = (t7:ℤ)-nt)
    (hc8 : c 8 = (a8:ℤ)-nt) (ht8 : t 8 = (t8:ℤ)-nt)
    (hc9 : c 9 = (a9:ℤ)-nt) (ht9 : t 9 = (t9:ℤ)-nt)
    (hc10 : c 10 = (a10:ℤ)-nt) (ht10 : t 10 = (t10:ℤ)-nt)
    (hc11 : c 11 = (a11:ℤ)-nt) (ht11 : t 11 = (t11:ℤ)-nt)
    (hc12 : c 12 = (a12:ℤ)-nt) (ht12 : t 12 = (t12:ℤ)-nt)
    (hc13 : c 13 = (a13:ℤ)-nt) (ht13 : t 13 = (t13:ℤ)-nt)
    (hc14 : c 14 = (a14:ℤ)-nt) (ht14 : t 14 = (t14:ℤ)-nt)
    (hb :
    let u14 :=  (Nat.add t14 (Nat.add (Nat.add (Nat.mul a1 t13) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t12) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t11) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a10 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a11 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a12 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a13 t1) (Nat.mul nt nt)))))))))))))))
    let v14 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t13)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t12)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t11)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a10 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a11 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a12 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a13 nt) (Nat.mul nt t1)))))))))))))))
    Nat.beq (Nat.add (Nat.mul 14 a14) u14) (Nat.add (Nat.mul 14 nt) v14) = true) :
    chk c t 13 = true := by
  let u14 :=  (Nat.add t14 (Nat.add (Nat.add (Nat.mul a1 t13) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t12) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t11) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a10 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a11 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a12 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a13 t1) (Nat.mul nt nt)))))))))))))))
  let v14 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t13)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t12)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t11)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a10 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a11 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a12 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a13 nt) (Nat.mul nt t1)))))))))))))))
  exact newton_row (c:=c) (t:=t) (j:=13) (u:=u14) (v:=v14) hc14
      (newton_start hc0 ht14 (newton_step hc1 ht13 (newton_step hc2 ht12 (newton_step hc3 ht11 (newton_step hc4 ht10 (newton_step hc5 ht9 (newton_step hc6 ht8 (newton_step hc7 ht7 (newton_step hc8 ht6 (newton_step hc9 ht5 (newton_step hc10 ht4 (newton_step hc11 ht3 (newton_step hc12 ht2 (newton_last hc13 ht1)))))))))))))) hb

private theorem sound_15 {c t : ℕ → ℤ} {t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : ℕ}
    (hc0 : c 0 = 1)
    (hc1 : c 1 = (a1:ℤ)-nt) (ht1 : t 1 = (t1:ℤ)-nt)
    (hc2 : c 2 = (a2:ℤ)-nt) (ht2 : t 2 = (t2:ℤ)-nt)
    (hc3 : c 3 = (a3:ℤ)-nt) (ht3 : t 3 = (t3:ℤ)-nt)
    (hc4 : c 4 = (a4:ℤ)-nt) (ht4 : t 4 = (t4:ℤ)-nt)
    (hc5 : c 5 = (a5:ℤ)-nt) (ht5 : t 5 = (t5:ℤ)-nt)
    (hc6 : c 6 = (a6:ℤ)-nt) (ht6 : t 6 = (t6:ℤ)-nt)
    (hc7 : c 7 = (a7:ℤ)-nt) (ht7 : t 7 = (t7:ℤ)-nt)
    (hc8 : c 8 = (a8:ℤ)-nt) (ht8 : t 8 = (t8:ℤ)-nt)
    (hc9 : c 9 = (a9:ℤ)-nt) (ht9 : t 9 = (t9:ℤ)-nt)
    (hc10 : c 10 = (a10:ℤ)-nt) (ht10 : t 10 = (t10:ℤ)-nt)
    (hc11 : c 11 = (a11:ℤ)-nt) (ht11 : t 11 = (t11:ℤ)-nt)
    (hc12 : c 12 = (a12:ℤ)-nt) (ht12 : t 12 = (t12:ℤ)-nt)
    (hc13 : c 13 = (a13:ℤ)-nt) (ht13 : t 13 = (t13:ℤ)-nt)
    (hc14 : c 14 = (a14:ℤ)-nt) (ht14 : t 14 = (t14:ℤ)-nt)
    (hc15 : c 15 = (a15:ℤ)-nt) (ht15 : t 15 = (t15:ℤ)-nt)
    (hb :
    let u15 :=  (Nat.add t15 (Nat.add (Nat.add (Nat.mul a1 t14) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t13) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t12) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t11) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a10 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a11 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a12 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a13 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a14 t1) (Nat.mul nt nt))))))))))))))))
    let v15 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t14)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t13)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t12)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t11)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a10 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a11 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a12 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a13 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a14 nt) (Nat.mul nt t1))))))))))))))))
    Nat.beq (Nat.add (Nat.mul 15 a15) u15) (Nat.add (Nat.mul 15 nt) v15) = true) :
    chk c t 14 = true := by
  let u15 :=  (Nat.add t15 (Nat.add (Nat.add (Nat.mul a1 t14) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t13) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t12) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t11) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a10 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a11 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a12 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a13 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a14 t1) (Nat.mul nt nt))))))))))))))))
  let v15 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t14)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t13)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t12)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t11)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a10 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a11 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a12 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a13 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a14 nt) (Nat.mul nt t1))))))))))))))))
  exact newton_row (c:=c) (t:=t) (j:=14) (u:=u15) (v:=v15) hc15
      (newton_start hc0 ht15 (newton_step hc1 ht14 (newton_step hc2 ht13 (newton_step hc3 ht12 (newton_step hc4 ht11 (newton_step hc5 ht10 (newton_step hc6 ht9 (newton_step hc7 ht8 (newton_step hc8 ht7 (newton_step hc9 ht6 (newton_step hc10 ht5 (newton_step hc11 ht4 (newton_step hc12 ht3 (newton_step hc13 ht2 (newton_last hc14 ht1))))))))))))))) hb

private theorem sound_16 {c t : ℕ → ℤ} {t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : ℕ}
    (hc0 : c 0 = 1)
    (hc1 : c 1 = (a1:ℤ)-nt) (ht1 : t 1 = (t1:ℤ)-nt)
    (hc2 : c 2 = (a2:ℤ)-nt) (ht2 : t 2 = (t2:ℤ)-nt)
    (hc3 : c 3 = (a3:ℤ)-nt) (ht3 : t 3 = (t3:ℤ)-nt)
    (hc4 : c 4 = (a4:ℤ)-nt) (ht4 : t 4 = (t4:ℤ)-nt)
    (hc5 : c 5 = (a5:ℤ)-nt) (ht5 : t 5 = (t5:ℤ)-nt)
    (hc6 : c 6 = (a6:ℤ)-nt) (ht6 : t 6 = (t6:ℤ)-nt)
    (hc7 : c 7 = (a7:ℤ)-nt) (ht7 : t 7 = (t7:ℤ)-nt)
    (hc8 : c 8 = (a8:ℤ)-nt) (ht8 : t 8 = (t8:ℤ)-nt)
    (hc9 : c 9 = (a9:ℤ)-nt) (ht9 : t 9 = (t9:ℤ)-nt)
    (hc10 : c 10 = (a10:ℤ)-nt) (ht10 : t 10 = (t10:ℤ)-nt)
    (hc11 : c 11 = (a11:ℤ)-nt) (ht11 : t 11 = (t11:ℤ)-nt)
    (hc12 : c 12 = (a12:ℤ)-nt) (ht12 : t 12 = (t12:ℤ)-nt)
    (hc13 : c 13 = (a13:ℤ)-nt) (ht13 : t 13 = (t13:ℤ)-nt)
    (hc14 : c 14 = (a14:ℤ)-nt) (ht14 : t 14 = (t14:ℤ)-nt)
    (hc15 : c 15 = (a15:ℤ)-nt) (ht15 : t 15 = (t15:ℤ)-nt)
    (hc16 : c 16 = (a16:ℤ)-nt) (ht16 : t 16 = (t16:ℤ)-nt)
    (hb :
    let u16 :=  (Nat.add t16 (Nat.add (Nat.add (Nat.mul a1 t15) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t14) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t13) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t12) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t11) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a10 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a11 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a12 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a13 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a14 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a15 t1) (Nat.mul nt nt)))))))))))))))))
    let v16 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t15)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t14)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t13)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t12)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t11)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a10 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a11 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a12 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a13 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a14 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a15 nt) (Nat.mul nt t1)))))))))))))))))
    Nat.beq (Nat.add (Nat.mul 16 a16) u16) (Nat.add (Nat.mul 16 nt) v16) = true) :
    chk c t 15 = true := by
  let u16 :=  (Nat.add t16 (Nat.add (Nat.add (Nat.mul a1 t15) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t14) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t13) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t12) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t11) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a10 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a11 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a12 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a13 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a14 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a15 t1) (Nat.mul nt nt)))))))))))))))))
  let v16 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t15)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t14)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t13)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t12)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t11)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a10 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a11 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a12 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a13 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a14 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a15 nt) (Nat.mul nt t1)))))))))))))))))
  exact newton_row (c:=c) (t:=t) (j:=15) (u:=u16) (v:=v16) hc16
      (newton_start hc0 ht16 (newton_step hc1 ht15 (newton_step hc2 ht14 (newton_step hc3 ht13 (newton_step hc4 ht12 (newton_step hc5 ht11 (newton_step hc6 ht10 (newton_step hc7 ht9 (newton_step hc8 ht8 (newton_step hc9 ht7 (newton_step hc10 ht6 (newton_step hc11 ht5 (newton_step hc12 ht4 (newton_step hc13 ht3 (newton_step hc14 ht2 (newton_last hc15 ht1)))))))))))))))) hb

private theorem sound_17 {c t : ℕ → ℤ} {t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 : ℕ}
    (hc0 : c 0 = 1)
    (hc1 : c 1 = (a1:ℤ)-nt) (ht1 : t 1 = (t1:ℤ)-nt)
    (hc2 : c 2 = (a2:ℤ)-nt) (ht2 : t 2 = (t2:ℤ)-nt)
    (hc3 : c 3 = (a3:ℤ)-nt) (ht3 : t 3 = (t3:ℤ)-nt)
    (hc4 : c 4 = (a4:ℤ)-nt) (ht4 : t 4 = (t4:ℤ)-nt)
    (hc5 : c 5 = (a5:ℤ)-nt) (ht5 : t 5 = (t5:ℤ)-nt)
    (hc6 : c 6 = (a6:ℤ)-nt) (ht6 : t 6 = (t6:ℤ)-nt)
    (hc7 : c 7 = (a7:ℤ)-nt) (ht7 : t 7 = (t7:ℤ)-nt)
    (hc8 : c 8 = (a8:ℤ)-nt) (ht8 : t 8 = (t8:ℤ)-nt)
    (hc9 : c 9 = (a9:ℤ)-nt) (ht9 : t 9 = (t9:ℤ)-nt)
    (hc10 : c 10 = (a10:ℤ)-nt) (ht10 : t 10 = (t10:ℤ)-nt)
    (hc11 : c 11 = (a11:ℤ)-nt) (ht11 : t 11 = (t11:ℤ)-nt)
    (hc12 : c 12 = (a12:ℤ)-nt) (ht12 : t 12 = (t12:ℤ)-nt)
    (hc13 : c 13 = (a13:ℤ)-nt) (ht13 : t 13 = (t13:ℤ)-nt)
    (hc14 : c 14 = (a14:ℤ)-nt) (ht14 : t 14 = (t14:ℤ)-nt)
    (hc15 : c 15 = (a15:ℤ)-nt) (ht15 : t 15 = (t15:ℤ)-nt)
    (hc16 : c 16 = (a16:ℤ)-nt) (ht16 : t 16 = (t16:ℤ)-nt)
    (hc17 : c 17 = (a17:ℤ)-nt) (ht17 : t 17 = (t17:ℤ)-nt)
    (hb :
    let u17 :=  (Nat.add t17 (Nat.add (Nat.add (Nat.mul a1 t16) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t15) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t14) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t13) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t12) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t11) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a10 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a11 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a12 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a13 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a14 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a15 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a16 t1) (Nat.mul nt nt))))))))))))))))))
    let v17 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t16)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t15)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t14)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t13)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t12)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t11)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a10 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a11 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a12 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a13 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a14 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a15 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a16 nt) (Nat.mul nt t1))))))))))))))))))
    Nat.beq (Nat.add (Nat.mul 17 a17) u17) (Nat.add (Nat.mul 17 nt) v17) = true) :
    chk c t 16 = true := by
  let u17 :=  (Nat.add t17 (Nat.add (Nat.add (Nat.mul a1 t16) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t15) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t14) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t13) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t12) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t11) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a10 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a11 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a12 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a13 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a14 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a15 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a16 t1) (Nat.mul nt nt))))))))))))))))))
  let v17 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t16)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t15)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t14)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t13)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t12)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t11)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a10 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a11 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a12 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a13 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a14 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a15 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a16 nt) (Nat.mul nt t1))))))))))))))))))
  exact newton_row (c:=c) (t:=t) (j:=16) (u:=u17) (v:=v17) hc17
      (newton_start hc0 ht17 (newton_step hc1 ht16 (newton_step hc2 ht15 (newton_step hc3 ht14 (newton_step hc4 ht13 (newton_step hc5 ht12 (newton_step hc6 ht11 (newton_step hc7 ht10 (newton_step hc8 ht9 (newton_step hc9 ht8 (newton_step hc10 ht7 (newton_step hc11 ht6 (newton_step hc12 ht5 (newton_step hc13 ht4 (newton_step hc14 ht3 (newton_step hc15 ht2 (newton_last hc16 ht1))))))))))))))))) hb

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem by_rows (c t : ℕ → ℤ) (q : ℕ)
    (t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 : ℕ)
    (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 : ℕ)
    (hc0 : c 0 = 1)
    (hc1 : c 1 = (a1:ℤ)-nt) (ht1 : t 1 = (t1:ℤ)-nt)
    (hc2 : c 2 = (a2:ℤ)-nt) (ht2 : t 2 = (t2:ℤ)-nt)
    (hc3 : c 3 = (a3:ℤ)-nt) (ht3 : t 3 = (t3:ℤ)-nt)
    (hc4 : c 4 = (a4:ℤ)-nt) (ht4 : t 4 = (t4:ℤ)-nt)
    (hc5 : c 5 = (a5:ℤ)-nt) (ht5 : t 5 = (t5:ℤ)-nt)
    (hc6 : c 6 = (a6:ℤ)-nt) (ht6 : t 6 = (t6:ℤ)-nt)
    (hc7 : c 7 = (a7:ℤ)-nt) (ht7 : t 7 = (t7:ℤ)-nt)
    (hc8 : c 8 = (a8:ℤ)-nt) (ht8 : t 8 = (t8:ℤ)-nt)
    (hc9 : c 9 = (a9:ℤ)-nt) (ht9 : t 9 = (t9:ℤ)-nt)
    (hc10 : c 10 = (a10:ℤ)-nt) (ht10 : t 10 = (t10:ℤ)-nt)
    (hc11 : c 11 = (a11:ℤ)-nt) (ht11 : t 11 = (t11:ℤ)-nt)
    (hc12 : c 12 = (a12:ℤ)-nt) (ht12 : t 12 = (t12:ℤ)-nt)
    (hc13 : c 13 = (a13:ℤ)-nt) (ht13 : t 13 = (t13:ℤ)-nt)
    (hc14 : c 14 = (a14:ℤ)-nt) (ht14 : t 14 = (t14:ℤ)-nt)
    (hc15 : c 15 = (a15:ℤ)-nt) (ht15 : t 15 = (t15:ℤ)-nt)
    (hc16 : c 16 = (a16:ℤ)-nt) (ht16 : t 16 = (t16:ℤ)-nt)
    (hc17 : c 17 = (a17:ℤ)-nt) (ht17 : t 17 = (t17:ℤ)-nt)
    (hb :
    let u1 :=  t1
    let v1 :=  nt
    let u2 :=  (Nat.add t2 (Nat.add (Nat.mul a1 t1) (Nat.mul nt nt)))
    let v2 :=  (Nat.add nt (Nat.add (Nat.mul a1 nt) (Nat.mul nt t1)))
    let u3 :=  (Nat.add t3 (Nat.add (Nat.add (Nat.mul a1 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a2 t1) (Nat.mul nt nt))))
    let v3 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a2 nt) (Nat.mul nt t1))))
    let u4 :=  (Nat.add t4 (Nat.add (Nat.add (Nat.mul a1 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a3 t1) (Nat.mul nt nt)))))
    let v4 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a3 nt) (Nat.mul nt t1)))))
    let u5 :=  (Nat.add t5 (Nat.add (Nat.add (Nat.mul a1 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a4 t1) (Nat.mul nt nt))))))
    let v5 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a4 nt) (Nat.mul nt t1))))))
    let u6 :=  (Nat.add t6 (Nat.add (Nat.add (Nat.mul a1 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a5 t1) (Nat.mul nt nt)))))))
    let v6 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a5 nt) (Nat.mul nt t1)))))))
    let u7 :=  (Nat.add t7 (Nat.add (Nat.add (Nat.mul a1 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a6 t1) (Nat.mul nt nt))))))))
    let v7 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a6 nt) (Nat.mul nt t1))))))))
    let u8 :=  (Nat.add t8 (Nat.add (Nat.add (Nat.mul a1 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a7 t1) (Nat.mul nt nt)))))))))
    let v8 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a7 nt) (Nat.mul nt t1)))))))))
    let u9 :=  (Nat.add t9 (Nat.add (Nat.add (Nat.mul a1 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a8 t1) (Nat.mul nt nt))))))))))
    let v9 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a8 nt) (Nat.mul nt t1))))))))))
    let u10 :=  (Nat.add t10 (Nat.add (Nat.add (Nat.mul a1 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a9 t1) (Nat.mul nt nt)))))))))))
    let v10 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a9 nt) (Nat.mul nt t1)))))))))))
    let u11 :=  (Nat.add t11 (Nat.add (Nat.add (Nat.mul a1 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a10 t1) (Nat.mul nt nt))))))))))))
    let v11 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a10 nt) (Nat.mul nt t1))))))))))))
    let u12 :=  (Nat.add t12 (Nat.add (Nat.add (Nat.mul a1 t11) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a10 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a11 t1) (Nat.mul nt nt)))))))))))))
    let v12 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t11)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a10 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a11 nt) (Nat.mul nt t1)))))))))))))
    let u13 :=  (Nat.add t13 (Nat.add (Nat.add (Nat.mul a1 t12) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t11) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a10 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a11 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a12 t1) (Nat.mul nt nt))))))))))))))
    let v13 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t12)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t11)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a10 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a11 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a12 nt) (Nat.mul nt t1))))))))))))))
    let u14 :=  (Nat.add t14 (Nat.add (Nat.add (Nat.mul a1 t13) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t12) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t11) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a10 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a11 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a12 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a13 t1) (Nat.mul nt nt)))))))))))))))
    let v14 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t13)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t12)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t11)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a10 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a11 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a12 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a13 nt) (Nat.mul nt t1)))))))))))))))
    let u15 :=  (Nat.add t15 (Nat.add (Nat.add (Nat.mul a1 t14) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t13) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t12) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t11) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a10 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a11 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a12 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a13 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a14 t1) (Nat.mul nt nt))))))))))))))))
    let v15 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t14)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t13)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t12)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t11)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a10 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a11 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a12 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a13 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a14 nt) (Nat.mul nt t1))))))))))))))))
    let u16 :=  (Nat.add t16 (Nat.add (Nat.add (Nat.mul a1 t15) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t14) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t13) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t12) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t11) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a10 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a11 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a12 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a13 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a14 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a15 t1) (Nat.mul nt nt)))))))))))))))))
    let v16 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t15)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t14)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t13)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t12)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t11)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a10 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a11 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a12 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a13 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a14 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a15 nt) (Nat.mul nt t1)))))))))))))))))
    let u17 :=  (Nat.add t17 (Nat.add (Nat.add (Nat.mul a1 t16) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t15) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t14) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t13) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t12) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t11) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a10 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a11 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a12 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a13 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a14 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a15 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a16 t1) (Nat.mul nt nt))))))))))))))))))
    let v17 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t16)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t15)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t14)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t13)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t12)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t11)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a10 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a11 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a12 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a13 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a14 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a15 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a16 nt) (Nat.mul nt t1))))))))))))))))))
    ((Nat.beq (Nat.add a17 q) nt || Nat.beq (Nat.add nt q) a17) &&
       (Nat.beq (Nat.add (Nat.mul 1 a1) u1) (Nat.add (Nat.mul 1 nt) v1)) &&
       (Nat.beq (Nat.add (Nat.mul 2 a2) u2) (Nat.add (Nat.mul 2 nt) v2)) &&
       (Nat.beq (Nat.add (Nat.mul 3 a3) u3) (Nat.add (Nat.mul 3 nt) v3)) &&
       (Nat.beq (Nat.add (Nat.mul 4 a4) u4) (Nat.add (Nat.mul 4 nt) v4)) &&
       (Nat.beq (Nat.add (Nat.mul 5 a5) u5) (Nat.add (Nat.mul 5 nt) v5)) &&
       (Nat.beq (Nat.add (Nat.mul 6 a6) u6) (Nat.add (Nat.mul 6 nt) v6)) &&
       (Nat.beq (Nat.add (Nat.mul 7 a7) u7) (Nat.add (Nat.mul 7 nt) v7)) &&
       (Nat.beq (Nat.add (Nat.mul 8 a8) u8) (Nat.add (Nat.mul 8 nt) v8)) &&
       (Nat.beq (Nat.add (Nat.mul 9 a9) u9) (Nat.add (Nat.mul 9 nt) v9)) &&
       (Nat.beq (Nat.add (Nat.mul 10 a10) u10) (Nat.add (Nat.mul 10 nt) v10)) &&
       (Nat.beq (Nat.add (Nat.mul 11 a11) u11) (Nat.add (Nat.mul 11 nt) v11)) &&
       (Nat.beq (Nat.add (Nat.mul 12 a12) u12) (Nat.add (Nat.mul 12 nt) v12)) &&
       (Nat.beq (Nat.add (Nat.mul 13 a13) u13) (Nat.add (Nat.mul 13 nt) v13)) &&
       (Nat.beq (Nat.add (Nat.mul 14 a14) u14) (Nat.add (Nat.mul 14 nt) v14)) &&
       (Nat.beq (Nat.add (Nat.mul 15 a15) u15) (Nat.add (Nat.mul 15 nt) v15)) &&
       (Nat.beq (Nat.add (Nat.mul 16 a16) u16) (Nat.add (Nat.mul 16 nt) v16)) &&
       (Nat.beq (Nat.add (Nat.mul 17 a17) u17) (Nat.add (Nat.mul 17 nt) v17))) = true) :
    (c 17).natAbs = q ∧ (List.range 17).all (chk c t) = true := by
  simp only [Bool.and_eq_true] at hb
  have hr : List.range 17 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] := rfl
  simp only [hr, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨newton_output hc17 hb.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1,
    sound_1 hc0 hc1 ht1 hb.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    sound_2 hc0 hc1 ht1 hc2 ht2 hb.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    sound_3 hc0 hc1 ht1 hc2 ht2 hc3 ht3 hb.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    sound_4 hc0 hc1 ht1 hc2 ht2 hc3 ht3 hc4 ht4 hb.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    sound_5 hc0 hc1 ht1 hc2 ht2 hc3 ht3 hc4 ht4 hc5 ht5 hb.1.1.1.1.1.1.1.1.1.1.1.1.2,
    sound_6 hc0 hc1 ht1 hc2 ht2 hc3 ht3 hc4 ht4 hc5 ht5 hc6 ht6 hb.1.1.1.1.1.1.1.1.1.1.1.2,
    sound_7 hc0 hc1 ht1 hc2 ht2 hc3 ht3 hc4 ht4 hc5 ht5 hc6 ht6 hc7 ht7 hb.1.1.1.1.1.1.1.1.1.1.2,
    sound_8 hc0 hc1 ht1 hc2 ht2 hc3 ht3 hc4 ht4 hc5 ht5 hc6 ht6 hc7 ht7 hc8 ht8 hb.1.1.1.1.1.1.1.1.1.2,
    sound_9 hc0 hc1 ht1 hc2 ht2 hc3 ht3 hc4 ht4 hc5 ht5 hc6 ht6 hc7 ht7 hc8 ht8 hc9 ht9 hb.1.1.1.1.1.1.1.1.2,
    sound_10 hc0 hc1 ht1 hc2 ht2 hc3 ht3 hc4 ht4 hc5 ht5 hc6 ht6 hc7 ht7 hc8 ht8 hc9 ht9 hc10 ht10 hb.1.1.1.1.1.1.1.2,
    sound_11 hc0 hc1 ht1 hc2 ht2 hc3 ht3 hc4 ht4 hc5 ht5 hc6 ht6 hc7 ht7 hc8 ht8 hc9 ht9 hc10 ht10 hc11 ht11 hb.1.1.1.1.1.1.2,
    sound_12 hc0 hc1 ht1 hc2 ht2 hc3 ht3 hc4 ht4 hc5 ht5 hc6 ht6 hc7 ht7 hc8 ht8 hc9 ht9 hc10 ht10 hc11 ht11 hc12 ht12 hb.1.1.1.1.1.2,
    sound_13 hc0 hc1 ht1 hc2 ht2 hc3 ht3 hc4 ht4 hc5 ht5 hc6 ht6 hc7 ht7 hc8 ht8 hc9 ht9 hc10 ht10 hc11 ht11 hc12 ht12 hc13 ht13 hb.1.1.1.1.2,
    sound_14 hc0 hc1 ht1 hc2 ht2 hc3 ht3 hc4 ht4 hc5 ht5 hc6 ht6 hc7 ht7 hc8 ht8 hc9 ht9 hc10 ht10 hc11 ht11 hc12 ht12 hc13 ht13 hc14 ht14 hb.1.1.1.2,
    sound_15 hc0 hc1 ht1 hc2 ht2 hc3 ht3 hc4 ht4 hc5 ht5 hc6 ht6 hc7 ht7 hc8 ht8 hc9 ht9 hc10 ht10 hc11 ht11 hc12 ht12 hc13 ht13 hc14 ht14 hc15 ht15 hb.1.1.2,
    sound_16 hc0 hc1 ht1 hc2 ht2 hc3 ht3 hc4 ht4 hc5 ht5 hc6 ht6 hc7 ht7 hc8 ht8 hc9 ht9 hc10 ht10 hc11 ht11 hc12 ht12 hc13 ht13 hc14 ht14 hc15 ht15 hc16 ht16 hb.1.2,
    sound_17 hc0 hc1 ht1 hc2 ht2 hc3 ht3 hc4 ht4 hc5 ht5 hc6 ht6 hc7 ht7 hc8 ht8 hc9 ht9 hc10 ht10 hc11 ht11 hc12 ht12 hc13 ht13 hc14 ht14 hc15 ht15 hc16 ht16 hc17 ht17 hb.2,
    trivial⟩


set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem aligned (q t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 : ℕ)
    (P : List ℤ → Bool → Prop)
    (hp : ∀ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 : ℕ,
      P [1, ↑a1 - (nt : Int), ↑a2 - (nt : Int), ↑a3 - (nt : Int), ↑a4 - (nt : Int), ↑a5 - (nt : Int), ↑a6 - (nt : Int), ↑a7 - (nt : Int), ↑a8 - (nt : Int), ↑a9 - (nt : Int), ↑a10 - (nt : Int), ↑a11 - (nt : Int), ↑a12 - (nt : Int), ↑a13 - (nt : Int), ↑a14 - (nt : Int), ↑a15 - (nt : Int), ↑a16 - (nt : Int), ↑a17 - (nt : Int)] (
      let u1 :=  t1
      let v1 :=  nt
      let u2 :=  (Nat.add t2 (Nat.add (Nat.mul a1 t1) (Nat.mul nt nt)))
      let v2 :=  (Nat.add nt (Nat.add (Nat.mul a1 nt) (Nat.mul nt t1)))
      let u3 :=  (Nat.add t3 (Nat.add (Nat.add (Nat.mul a1 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a2 t1) (Nat.mul nt nt))))
      let v3 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a2 nt) (Nat.mul nt t1))))
      let u4 :=  (Nat.add t4 (Nat.add (Nat.add (Nat.mul a1 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a3 t1) (Nat.mul nt nt)))))
      let v4 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a3 nt) (Nat.mul nt t1)))))
      let u5 :=  (Nat.add t5 (Nat.add (Nat.add (Nat.mul a1 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a4 t1) (Nat.mul nt nt))))))
      let v5 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a4 nt) (Nat.mul nt t1))))))
      let u6 :=  (Nat.add t6 (Nat.add (Nat.add (Nat.mul a1 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a5 t1) (Nat.mul nt nt)))))))
      let v6 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a5 nt) (Nat.mul nt t1)))))))
      let u7 :=  (Nat.add t7 (Nat.add (Nat.add (Nat.mul a1 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a6 t1) (Nat.mul nt nt))))))))
      let v7 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a6 nt) (Nat.mul nt t1))))))))
      let u8 :=  (Nat.add t8 (Nat.add (Nat.add (Nat.mul a1 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a7 t1) (Nat.mul nt nt)))))))))
      let v8 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a7 nt) (Nat.mul nt t1)))))))))
      let u9 :=  (Nat.add t9 (Nat.add (Nat.add (Nat.mul a1 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a8 t1) (Nat.mul nt nt))))))))))
      let v9 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a8 nt) (Nat.mul nt t1))))))))))
      let u10 :=  (Nat.add t10 (Nat.add (Nat.add (Nat.mul a1 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a9 t1) (Nat.mul nt nt)))))))))))
      let v10 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a9 nt) (Nat.mul nt t1)))))))))))
      let u11 :=  (Nat.add t11 (Nat.add (Nat.add (Nat.mul a1 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a10 t1) (Nat.mul nt nt))))))))))))
      let v11 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a10 nt) (Nat.mul nt t1))))))))))))
      let u12 :=  (Nat.add t12 (Nat.add (Nat.add (Nat.mul a1 t11) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a10 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a11 t1) (Nat.mul nt nt)))))))))))))
      let v12 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t11)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a10 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a11 nt) (Nat.mul nt t1)))))))))))))
      let u13 :=  (Nat.add t13 (Nat.add (Nat.add (Nat.mul a1 t12) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t11) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a10 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a11 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a12 t1) (Nat.mul nt nt))))))))))))))
      let v13 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t12)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t11)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a10 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a11 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a12 nt) (Nat.mul nt t1))))))))))))))
      let u14 :=  (Nat.add t14 (Nat.add (Nat.add (Nat.mul a1 t13) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t12) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t11) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a10 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a11 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a12 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a13 t1) (Nat.mul nt nt)))))))))))))))
      let v14 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t13)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t12)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t11)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a10 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a11 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a12 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a13 nt) (Nat.mul nt t1)))))))))))))))
      let u15 :=  (Nat.add t15 (Nat.add (Nat.add (Nat.mul a1 t14) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t13) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t12) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t11) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a10 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a11 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a12 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a13 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a14 t1) (Nat.mul nt nt))))))))))))))))
      let v15 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t14)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t13)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t12)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t11)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a10 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a11 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a12 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a13 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a14 nt) (Nat.mul nt t1))))))))))))))))
      let u16 :=  (Nat.add t16 (Nat.add (Nat.add (Nat.mul a1 t15) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t14) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t13) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t12) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t11) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a10 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a11 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a12 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a13 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a14 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a15 t1) (Nat.mul nt nt)))))))))))))))))
      let v16 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t15)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t14)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t13)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t12)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t11)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a10 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a11 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a12 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a13 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a14 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a15 nt) (Nat.mul nt t1)))))))))))))))))
      let u17 :=  (Nat.add t17 (Nat.add (Nat.add (Nat.mul a1 t16) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a2 t15) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a3 t14) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a4 t13) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a5 t12) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a6 t11) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a7 t10) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a8 t9) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a9 t8) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a10 t7) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a11 t6) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a12 t5) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a13 t4) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a14 t3) (Nat.mul nt nt)) (Nat.add (Nat.add (Nat.mul a15 t2) (Nat.mul nt nt)) (Nat.add (Nat.mul a16 t1) (Nat.mul nt nt))))))))))))))))))
      let v17 :=  (Nat.add nt (Nat.add (Nat.add (Nat.mul a1 nt) (Nat.mul nt t16)) (Nat.add (Nat.add (Nat.mul a2 nt) (Nat.mul nt t15)) (Nat.add (Nat.add (Nat.mul a3 nt) (Nat.mul nt t14)) (Nat.add (Nat.add (Nat.mul a4 nt) (Nat.mul nt t13)) (Nat.add (Nat.add (Nat.mul a5 nt) (Nat.mul nt t12)) (Nat.add (Nat.add (Nat.mul a6 nt) (Nat.mul nt t11)) (Nat.add (Nat.add (Nat.mul a7 nt) (Nat.mul nt t10)) (Nat.add (Nat.add (Nat.mul a8 nt) (Nat.mul nt t9)) (Nat.add (Nat.add (Nat.mul a9 nt) (Nat.mul nt t8)) (Nat.add (Nat.add (Nat.mul a10 nt) (Nat.mul nt t7)) (Nat.add (Nat.add (Nat.mul a11 nt) (Nat.mul nt t6)) (Nat.add (Nat.add (Nat.mul a12 nt) (Nat.mul nt t5)) (Nat.add (Nat.add (Nat.mul a13 nt) (Nat.mul nt t4)) (Nat.add (Nat.add (Nat.mul a14 nt) (Nat.mul nt t3)) (Nat.add (Nat.add (Nat.mul a15 nt) (Nat.mul nt t2)) (Nat.add (Nat.mul a16 nt) (Nat.mul nt t1))))))))))))))))))
      (Nat.beq (Nat.add a17 q) nt || Nat.beq (Nat.add nt q) a17) &&
      (Nat.beq (Nat.add (Nat.mul 1 a1) u1) (Nat.add (Nat.mul 1 nt) v1)) &&
      (Nat.beq (Nat.add (Nat.mul 2 a2) u2) (Nat.add (Nat.mul 2 nt) v2)) &&
      (Nat.beq (Nat.add (Nat.mul 3 a3) u3) (Nat.add (Nat.mul 3 nt) v3)) &&
      (Nat.beq (Nat.add (Nat.mul 4 a4) u4) (Nat.add (Nat.mul 4 nt) v4)) &&
      (Nat.beq (Nat.add (Nat.mul 5 a5) u5) (Nat.add (Nat.mul 5 nt) v5)) &&
      (Nat.beq (Nat.add (Nat.mul 6 a6) u6) (Nat.add (Nat.mul 6 nt) v6)) &&
      (Nat.beq (Nat.add (Nat.mul 7 a7) u7) (Nat.add (Nat.mul 7 nt) v7)) &&
      (Nat.beq (Nat.add (Nat.mul 8 a8) u8) (Nat.add (Nat.mul 8 nt) v8)) &&
      (Nat.beq (Nat.add (Nat.mul 9 a9) u9) (Nat.add (Nat.mul 9 nt) v9)) &&
      (Nat.beq (Nat.add (Nat.mul 10 a10) u10) (Nat.add (Nat.mul 10 nt) v10)) &&
      (Nat.beq (Nat.add (Nat.mul 11 a11) u11) (Nat.add (Nat.mul 11 nt) v11)) &&
      (Nat.beq (Nat.add (Nat.mul 12 a12) u12) (Nat.add (Nat.mul 12 nt) v12)) &&
      (Nat.beq (Nat.add (Nat.mul 13 a13) u13) (Nat.add (Nat.mul 13 nt) v13)) &&
      (Nat.beq (Nat.add (Nat.mul 14 a14) u14) (Nat.add (Nat.mul 14 nt) v14)) &&
      (Nat.beq (Nat.add (Nat.mul 15 a15) u15) (Nat.add (Nat.mul 15 nt) v15)) &&
      (Nat.beq (Nat.add (Nat.mul 16 a16) u16) (Nat.add (Nat.mul 16 nt) v16)) &&
      (Nat.beq (Nat.add (Nat.mul 17 a17) u17) (Nat.add (Nat.mul 17 nt) v17)))) :
    P (ntList t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17) (eqs q t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17) := by
  delta ntList eqs
  extract_lets u1 v1 a1 u2 v2 a2 u3 v3 a3 u4 v4 a4 u5 v5 a5 u6 v6 a6 u7 v7 a7 u8 v8 a8 u9 v9 a9 u10 v10 a10 u11 v11 a11 u12 v12 a12 u13 v13 a13 u14 v14 a14 u15 v15 a15 u16 v16 a16 u17 v17 a17
  exact hp a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17


private def decode (l : List ℤ) (i : ℕ) : ℤ := l[i]?.getD 0

private def good (q : ℕ) (a l : List ℤ) (b : Bool) : Prop :=
  b=true → (decode l 17).natAbs = q ∧ (List.range 17).all (chk (decode l) (directTrace a)) = true

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1300000 in
theorem eqs_sound (q : ℕ) (a : List ℤ) (hlen : a.length = 17) (hp : 0 < q)
    (ht : ∀ i : ℕ, 1 ≤ i → i ≤ 17 → directTrace a i = (traceNat a i : ℤ) - nt)
    (h : eqs q (traceNat a 1) (traceNat a 2) (traceNat a 3) (traceNat a 4) (traceNat a 5) (traceNat a 6) (traceNat a 7) (traceNat a 8) (traceNat a 9) (traceNat a 10) (traceNat a 11) (traceNat a 12) (traceNat a 13) (traceNat a 14) (traceNat a 15) (traceNat a 16) (traceNat a 17) = true) :
    validNorm (q,a) = true := by
  have aux : good q a (newtonList a) (eqs q (traceNat a 1) (traceNat a 2) (traceNat a 3) (traceNat a 4) (traceNat a 5) (traceNat a 6) (traceNat a 7) (traceNat a 8) (traceNat a 9) (traceNat a 10) (traceNat a 11) (traceNat a 12) (traceNat a 13) (traceNat a 14) (traceNat a 15) (traceNat a 16) (traceNat a 17)) := by
    exact aligned q (traceNat a 1) (traceNat a 2) (traceNat a 3) (traceNat a 4) (traceNat a 5) (traceNat a 6) (traceNat a 7) (traceNat a 8) (traceNat a 9) (traceNat a 10) (traceNat a 11) (traceNat a 12) (traceNat a 13) (traceNat a 14) (traceNat a 15) (traceNat a 16) (traceNat a 17) (good q a) (by
      intro a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 hb
      let l : List ℤ := [1, ↑a1 - (nt : Int), ↑a2 - (nt : Int), ↑a3 - (nt : Int), ↑a4 - (nt : Int), ↑a5 - (nt : Int), ↑a6 - (nt : Int), ↑a7 - (nt : Int), ↑a8 - (nt : Int), ↑a9 - (nt : Int), ↑a10 - (nt : Int), ↑a11 - (nt : Int), ↑a12 - (nt : Int), ↑a13 - (nt : Int), ↑a14 - (nt : Int), ↑a15 - (nt : Int), ↑a16 - (nt : Int), ↑a17 - (nt : Int)]
      exact by_rows (decode l) (directTrace a) q
        (traceNat a 1) (traceNat a 2) (traceNat a 3) (traceNat a 4) (traceNat a 5) (traceNat a 6) (traceNat a 7) (traceNat a 8) (traceNat a 9) (traceNat a 10) (traceNat a 11) (traceNat a 12) (traceNat a 13) (traceNat a 14) (traceNat a 15) (traceNat a 16) (traceNat a 17)
        a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 rfl
        rfl (ht 1 (by decide) (by decide))
        rfl (ht 2 (by decide) (by decide))
        rfl (ht 3 (by decide) (by decide))
        rfl (ht 4 (by decide) (by decide))
        rfl (ht 5 (by decide) (by decide))
        rfl (ht 6 (by decide) (by decide))
        rfl (ht 7 (by decide) (by decide))
        rfl (ht 8 (by decide) (by decide))
        rfl (ht 9 (by decide) (by decide))
        rfl (ht 10 (by decide) (by decide))
        rfl (ht 11 (by decide) (by decide))
        rfl (ht 12 (by decide) (by decide))
        rfl (ht 13 (by decide) (by decide))
        rfl (ht 14 (by decide) (by decide))
        rfl (ht 15 (by decide) (by decide))
        rfl (ht 16 (by decide) (by decide))
        rfl (ht 17 (by decide) (by decide))
        hb)
  have hgood := aux h
  unfold validNorm
  exact (Bool.and_eq_true _ _).mpr ⟨
    (Bool.and_eq_true _ _).mpr ⟨
      (Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr hlen,decide_eq_true hp⟩,
      beq_iff_eq.mpr hgood.1⟩, hgood.2⟩

end Fermat517.NormCert
