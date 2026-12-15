import Conjectures.Erdos.Oai14Nagell.Assembly
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace NagellFive

def chi (q : ℕ) : ℤ := if q % 5=1 ∨ q % 5=4 then 1 else -1

namespace Delta

structure V where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ

def sqr (l : ℕ) (u : V) : V :=
  ⟨(u.a*u.a+2*(u.b*u.e+u.c*u.d)) % l,
   (u.d*u.d+2*(u.a*u.b+u.c*u.e)) % l,
   (u.b*u.b+2*(u.a*u.c+u.d*u.e)) % l,
   (u.e*u.e+2*(u.a*u.d+u.b*u.c)) % l,
   (u.c*u.c+2*(u.a*u.e+u.b*u.d)) % l⟩

def step (l x : ℕ) (u : V) : V :=
  ⟨(x*u.a + (l-1)*u.e) % l,
   (x*u.b + (l-1)*u.a) % l,
   (x*u.c + (l-1)*u.b) % l,
   (x*u.d + (l-1)*u.c) % l,
   (x*u.e + (l-1)*u.d) % l⟩

def run (l x : ℕ) : ℕ → ℕ → V
  | 0, _ => ⟨1,0,0,0,0⟩
  | k+1, e =>
    let v := sqr l (run l x k (e/2))
    if e % 2=0 then v else step l x v

def delta (u : V) : ℤ :=
  let b := (u.b:ℤ)-u.e
  let c := (u.c:ℤ)-u.d
  b*b-b*c-c*c

def evalV {S : Type} [CommRing S] (u : V) (z : S) :=
  (u.a:S)+u.b*z+u.c*z^2+u.d*z^3+u.e*z^4

section
variable {S : Type} [CommRing S] {l : ℕ} [CharP S l]

theorem eval_sqr (u : V) (z : S) (h : z^5=1) :
    evalV (sqr l u) z = evalV u z ^ 2 := by
  simp only [evalV,sqr,← CharP.cast_eq_mod S l,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linear_combination -((2*(u.b:S)*u.e+2*(u.c:S)*u.d) +
    (2*(u.c:S)*u.e+(u.d:S)^2)*z + 2*(u.d:S)*u.e*z^2 + (u.e:S)^2*z^3) * h

theorem eval_step (x : ℕ) (u : V) (z : S) (hl : 1 ≤ l) (h : z^5=1) :
    evalV (step l x u) z = evalV u z * ((x:S)-z) := by
  simp only [evalV,step,← CharP.cast_eq_mod S l,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hl,
    CharP.cast_eq_zero S l,Nat.cast_one]
  linear_combination (u.e:S) * h

theorem eval_run (x k e : ℕ) (z : S) (hl : 1 ≤ l) (h : z^5=1) (he : e < 2^k) :
    evalV (run l x k e) z = ((x:S)-z)^e := by
  induction k generalizing e with
  | zero =>
    have he' : e=0 := by simpa using he
    simp [he',run,evalV]
  | succ k ih =>
    rw [pow_succ] at he
    have h' := ih (e/2) (by omega)
    simp only [run]
    split
    · rw [eval_sqr _ _ h,h',← pow_mul,show e/2*2=e by omega]
    · rw [eval_step _ _ _ hl h,eval_sqr _ _ h,h',← pow_mul,← pow_succ,
        show e/2*2+1=e by omega]

end

section
variable {S : Type} [CommRing S] {z : S}

theorem fifth (h : 1+z+z^2+z^3+z^4=0) : z^5=1 := by
  linear_combination (z-1)*h

theorem reduce (h : z^5=1) (a b : ℕ) : (z^a)^b = z^(a*b % 5) := by
  rw [← pow_mul]
  calc
    z^(a*b) = z^(a*b % 5 + 5*(a*b/5)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add,pow_mul,h,one_pow,mul_one]

theorem eval_first (u : V) (h : z^5=1) : evalV u z - evalV u (z^4) =
    ((u.b:S)-u.e)*(z-z^4) + ((u.c:S)-u.d)*(z^2-z^3) := by
  rw [evalV,evalV,reduce h 4 2,reduce h 4 3,reduce h 4 4]
  norm_num
  ring

theorem eval_second (u : V) (h : z^5=1) : evalV u (z^2) - evalV u (z^3) =
    ((u.b:S)-u.e)*(z^2-z^3) - ((u.c:S)-u.d)*(z-z^4) := by
  rw [evalV,evalV,reduce h 2 2,reduce h 2 3,reduce h 2 4,
    reduce h 3 2,reduce h 3 3,reduce h 3 4]
  norm_num
  ring

theorem pair (a b r s : S) (h : s^2-r^2 = -(r*s)) :
    (a*r+b*s)*(a*s-b*r) = (a*a-a*b-b*b)*(r*s) := by
  linear_combination a*b*h

theorem eval_delta (u : V) (h : z^5=1) :
    (evalV u z - evalV u (z^4))*(evalV u (z^2)-evalV u (z^3)) =
      (delta u : S)*((z-z^4)*(z^2-z^3)) := by
  rw [eval_first u h,eval_second u h]
  simp only [delta,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  apply pair
  linear_combination (z^2-z^3)*h

end

def Row (q l e k : ℕ) : Prop :=
  l.Prime ∧ 7 ≤ l ∧ ¬ l∣q ∧ ¬ l∣(q-1) ∧ l % 5 ≠ 1 ∧ e % 2 = 1 ∧
  Nat.ModEq (l^4-1) (q*e) 1 ∧ e < 2^k ∧
  ∀ i : Fin l, i.val=0 ∨ i.val+1=l ∨ ¬ ((l:ℤ)∣(delta (run l i.val k e)-chi q))

instance (q l e k : ℕ) : Decidable (Row q l e k) := by
  unfold Row
  infer_instance

def Result (q : ℕ) : Prop :=
  ∃ l e : ℕ, l.Prime ∧ 7 ≤ l ∧ ¬ l∣q ∧ ¬ l∣(q-1) ∧ l % 5 ≠ 1 ∧ Odd e ∧
    Nat.ModEq (l^4-1) (q*e) 1 ∧
    ∀ {S : Type} [CommRing S] [CharP S l] (z : S), 1+z+z^2+z^3+z^4=0 →
    IsUnit ((z-z^4)*(z^2-z^3)) → ∀ x : ℕ,
    (((x:S)-z)^e-((x:S)-z^4)^e)*(((x:S)-z^2)^e-((x:S)-z^3)^e)=
    (chi q:S)*((z-z^4)*(z^2-z^3)) → l∣x ∨ l∣x+1

theorem from_row {q l e k : ℕ} (row : Row q l e k) : Result q := by
  obtain ⟨hp,h7,hq,hq',h5,ho,he,hk,tab⟩ := row
  refine ⟨l,e,hp,h7,hq,hq',h5,⟨e/2,by omega⟩,he,?_⟩
  intro S _ _ z h hu x hx
  have hz := fifth h
  have hpow (a : ℕ) : (z^a)^5=1 := by
    rw [← pow_mul,mul_comm,pow_mul,hz,one_pow]
  let i : Fin l := ⟨x % l,Nat.mod_lt _ hp.pos⟩
  rcases tab i with h0|h1|hd
  · exact .inl (Nat.dvd_of_mod_eq_zero h0)
  · refine .inr ⟨x/l+1,?_⟩
    have hm := Nat.mod_add_div x l
    change x % l+1=l at h1
    rw [Nat.mul_add,Nat.mul_one]
    omega
  · let u := run l i.val k e
    have eq (t : S) (ht : t^5=1) : evalV u t = ((x:S)-t)^e := by
      rw [CharP.cast_eq_mod S l x]
      exact eval_run i.val k e t (by omega) ht hk
    have d := eval_delta u hz
    rw [eq z hz,eq _ (hpow 4),eq _ (hpow 2),eq _ (hpow 3),hx] at d
    obtain ⟨w,hw⟩ := hu
    rw [← hw] at d
    have ee := congrArg (fun a : S => a * w.inv) d.symm
    exfalso
    apply hd
    rw [← CharP.intCast_eq_zero_iff S l,Int.cast_sub,sub_eq_zero]
    simpa only [mul_assoc,w.val_inv,mul_one] using ee

theorem row7 : Row 7 17 23863 15 := by decide +kernel
theorem row11 : Row 11 17 30371 15 := by decide +kernel
theorem row13 : Row 13 7 1477 11 := by decide +kernel
theorem row17 : Row 17 37 771713 20 := by decide +kernel
theorem row19 : Row 19 13 9019 14 := by decide +kernel
theorem row23 : Row 23 19 62327 16 := by decide +kernel
theorem row29 : Row 29 13 5909 13 := by decide +kernel
theorem row31 : Row 31 23 90271 17 := by decide +kernel
theorem row37 : Row 37 7 973 10 := by decide +kernel
theorem row41 : Row 41 23 204761 18 := by decide +kernel
set_option maxRecDepth 16000 in
theorem row43 : Row 43 59 3945187 22 := by decide +kernel
theorem row47 : Row 47 19 83183 17 := by decide +kernel
theorem row53 : Row 53 19 93437 17 := by decide +kernel
theorem row59 : Row 59 37 1048259 20 := by decide +kernel
theorem row61 : Row 61 13 2341 12 := by decide +kernel
theorem row67 : Row 67 29 580603 20 := by decide +kernel
theorem row71 : Row 71 23 86711 17 := by decide +kernel
theorem row73 : Row 73 7 2137 12 := by decide +kernel
theorem row79 : Row 79 7 1519 11 := by decide +kernel
theorem row83 : Row 83 29 630587 20 := by decide +kernel
theorem row89 : Row 89 19 92249 17 := by decide +kernel
theorem row97 : Row 97 7 1633 11 := by decide +kernel
theorem row101 : Row 101 7 1901 11 := by decide +kernel
theorem row103 : Row 103 19 88567 17 := by decide +kernel
theorem row107 : Row 107 7 2243 12 := by decide +kernel
theorem row109 : Row 109 13 14149 14 := by decide +kernel
theorem row113 : Row 113 13 9857 14 := by decide +kernel
theorem row127 : Row 127 19 7183 13 := by decide +kernel
theorem row131 : Row 131 17 38891 16 := by decide +kernel
theorem row137 : Row 137 13 25433 15 := by decide +kernel
theorem row139 : Row 139 7 259 9 := by decide +kernel
theorem row149 : Row 149 7 1949 11 := by decide +kernel
theorem row151 : Row 151 13 21751 15 := by decide +kernel
theorem row157 : Row 157 19 39013 16 := by decide +kernel
theorem row163 : Row 163 13 26107 15 := by decide +kernel
theorem row167 : Row 167 13 18983 15 := by decide +kernel

theorem domain {q : ℕ} (hp : q.Prime) (lo : 7 ≤ q) (hi : q<168) :
    q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 ∨ q = 47 ∨ q = 53 ∨ q = 59 ∨ q = 61 ∨ q = 67 ∨ q = 71 ∨ q = 73 ∨ q = 79 ∨ q = 83 ∨ q = 89 ∨ q = 97 ∨ q = 101 ∨ q = 103 ∨ q = 107 ∨ q = 109 ∨ q = 113 ∨ q = 127 ∨ q = 131 ∨ q = 137 ∨ q = 139 ∨ q = 149 ∨ q = 151 ∨ q = 157 ∨ q = 163 ∨ q = 167 := by
  have tab : ∀ i : Fin 168, i.val.Prime → 7 ≤ i.val → (i.val = 7 ∨ i.val = 11 ∨ i.val = 13 ∨ i.val = 17 ∨ i.val = 19 ∨ i.val = 23 ∨ i.val = 29 ∨ i.val = 31 ∨ i.val = 37 ∨ i.val = 41 ∨ i.val = 43 ∨ i.val = 47 ∨ i.val = 53 ∨ i.val = 59 ∨ i.val = 61 ∨ i.val = 67 ∨ i.val = 71 ∨ i.val = 73 ∨ i.val = 79 ∨ i.val = 83 ∨ i.val = 89 ∨ i.val = 97 ∨ i.val = 101 ∨ i.val = 103 ∨ i.val = 107 ∨ i.val = 109 ∨ i.val = 113 ∨ i.val = 127 ∨ i.val = 131 ∨ i.val = 137 ∨ i.val = 139 ∨ i.val = 149 ∨ i.val = 151 ∨ i.val = 157 ∨ i.val = 163 ∨ i.val = 167) := by decide +kernel
  exact tab ⟨q,hi⟩ hp lo

end Delta

theorem auxiliary {q : ℕ} (hp : q.Prime) (lo : 7 ≤ q) (hi : q<168) :
  ∃ l e : ℕ, l.Prime ∧ 7 ≤ l ∧ ¬ l∣q ∧ ¬ l∣(q-1) ∧ l % 5 ≠ 1 ∧ Odd e ∧
    Nat.ModEq (l^4-1) (q*e) 1 ∧
    ∀ {S : Type} [CommRing S] [CharP S l] (z : S), 1+z+z^2+z^3+z^4=0 →
    IsUnit ((z-z^4)*(z^2-z^3)) → ∀ x : ℕ,
    (((x:S)-z)^e-((x:S)-z^4)^e)*(((x:S)-z^2)^e-((x:S)-z^3)^e)=
    (chi q:S)*((z-z^4)*(z^2-z^3)) → l∣x ∨ l∣x+1 := by
  rcases Delta.domain hp lo hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Delta.from_row Delta.row7
  · exact Delta.from_row Delta.row11
  · exact Delta.from_row Delta.row13
  · exact Delta.from_row Delta.row17
  · exact Delta.from_row Delta.row19
  · exact Delta.from_row Delta.row23
  · exact Delta.from_row Delta.row29
  · exact Delta.from_row Delta.row31
  · exact Delta.from_row Delta.row37
  · exact Delta.from_row Delta.row41
  · exact Delta.from_row Delta.row43
  · exact Delta.from_row Delta.row47
  · exact Delta.from_row Delta.row53
  · exact Delta.from_row Delta.row59
  · exact Delta.from_row Delta.row61
  · exact Delta.from_row Delta.row67
  · exact Delta.from_row Delta.row71
  · exact Delta.from_row Delta.row73
  · exact Delta.from_row Delta.row79
  · exact Delta.from_row Delta.row83
  · exact Delta.from_row Delta.row89
  · exact Delta.from_row Delta.row97
  · exact Delta.from_row Delta.row101
  · exact Delta.from_row Delta.row103
  · exact Delta.from_row Delta.row107
  · exact Delta.from_row Delta.row109
  · exact Delta.from_row Delta.row113
  · exact Delta.from_row Delta.row127
  · exact Delta.from_row Delta.row131
  · exact Delta.from_row Delta.row137
  · exact Delta.from_row Delta.row139
  · exact Delta.from_row Delta.row149
  · exact Delta.from_row Delta.row151
  · exact Delta.from_row Delta.row157
  · exact Delta.from_row Delta.row163
  · exact Delta.from_row Delta.row167

end NagellFive
