import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.BigOperators

namespace Ref939

def Full (n : ℕ) : Prop := 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p^4 ∣ n

def Rep (n : ℕ) : Prop := ∃ u v w z : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < z ∧
  z^7 * w^6 * v^5 * u^4 = n

theorem Rep.mul {m n : ℕ} (hm : Rep m) (hn : Rep n) : Rep (m*n) := by
  obtain ⟨a,b,c,d,_,_,_,_,rfl⟩ := hm
  obtain ⟨u,v,w,z,_,_,_,_,rfl⟩ := hn
  refine ⟨a*u,b*v,c*w,d*z,by positivity,by positivity,by positivity,by positivity,?_⟩
  simp only [mul_pow]
  ac_rfl

theorem Rep.pow {p e : ℕ} (hp : 0 < p) (he : 4 ≤ e) : Rep (p^e) := by
  let k := (e-4)/4
  have dis : e = 4*k+4 ∨ e = 4*k+5 ∨ e = 4*k+6 ∨ e = 4*k+7 := by unfold k; omega
  rcases dis with ht | ht | ht | ht <;> rw [ht]
  · exact ⟨p^(k+1),1,1,1,by positivity,by decide,by decide,by decide,by
      simp only [one_pow,one_mul,← pow_mul]; congr 1; omega⟩
  · exact ⟨p^k,p,1,1,by positivity,hp,by decide,by decide,by
      simp only [one_pow,one_mul,← pow_mul,← pow_add]; congr 1; omega⟩
  · exact ⟨p^k,1,p,1,by positivity,by decide,hp,by decide,by
      simp only [one_pow,mul_one,one_mul,← pow_mul,← pow_add]; congr 1; omega⟩
  · exact ⟨p^k,1,1,p,by positivity,by decide,by decide,hp,by
      simp only [one_pow,mul_one,← pow_mul,← pow_add]; congr 1; omega⟩

theorem Full.rep {n : ℕ} (h : Full n) : Rep n := by
  suffices aux : ∀ s : Finset ℕ, s ⊆ n.primeFactors → Rep (∏ p ∈ s, p ^ n.factorization p) by
    simpa only [← Nat.prod_primeFactors_pow_factorization h.1.ne'] using aux _ (Finset.Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.prod_empty]
    exact ⟨1,1,1,1,by decide,by decide,by decide,by decide,by decide⟩
  | @insert p s hps ih =>
    intro hs
    rw [Finset.prod_insert hps]
    obtain ⟨hm,hs'⟩ := Finset.insert_subset_iff.mp hs
    have hp := Nat.prime_of_mem_primeFactors hm
    exact (Rep.pow hp.pos ((hp.pow_dvd_iff_le_factorization h.1.ne').mp
      (h.2 p hp (Nat.dvd_of_mem_primeFactors hm)))).mul (ih hs')

structure Sum (a b c : ℕ) : Prop where
  fa : Full a
  fb : Full b
  fc : Full c
  cop : a.Coprime b
  eq : a+b=c

theorem Sum.swap {a b c : ℕ} (h : Sum a b c) : Sum b a c :=
  ⟨h.fb,h.fa,h.fc,h.cop.symm, by rw [add_comm,h.eq]⟩

def OddPair (B : ℕ) : Prop :=
  ∃ x y z : ℕ, x < y ∧ y < B ∧ z < B ∧ x % 2 = 1 ∧ y % 2 = 1 ∧ 16 ∣ z ∧
    x.Coprime y ∧ Rep x ∧ Rep y ∧ Rep z ∧ (x + y = z ∨ x + z = y)

theorem oddPair_of_lt {B a b c : ℕ} (h : Sum a b c) (lt : c < B) : OddPair B := by
  have ha := h.fa.1
  have hb := h.fb.1
  have eq := h.eq
  have cop := h.cop
  have nod : ¬(2 ∣ a ∧ 2 ∣ b) :=
    fun ⟨i,j⟩ => by have hd := Nat.dvd_gcd i j; rw [cop.gcd_eq_one] at hd; omega
  by_cases ea : 2 ∣ a
  · refine ⟨b,c,a,by omega,lt,by omega,by omega,by omega,h.fa.2 2 Nat.prime_two ea,
      ?_,h.fb.rep,h.fc.rep,h.fa.rep,Or.inr (by omega)⟩
    rw [← eq]
    exact Nat.coprime_add_self_right.mpr cop.symm
  by_cases eb : 2 ∣ b
  · refine ⟨a,c,b,by omega,lt,by omega,by omega,by omega,h.fb.2 2 Nat.prime_two eb,
      ?_,h.fa.rep,h.fc.rep,h.fb.rep,Or.inr eq⟩
    rw [← eq]
    exact Nat.coprime_self_add_right.mpr cop
  have ec : 16 ∣ c := h.fc.2 2 Nat.prime_two (by omega)
  have ne : a ≠ b := by
    intro e
    have : a = 1 := cop.eq_one_of_dvd (dvd_of_eq e)
    omega
  rcases ne.lt_or_gt with ab|ab
  · exact ⟨a,b,c,ab,by omega,lt,by omega,by omega,ec,cop,h.fa.rep,h.fb.rep,h.fc.rep,Or.inl eq⟩
  · exact ⟨b,a,c,ab,by omega,lt,by omega,by omega,ec,cop.symm,h.fb.rep,h.fa.rep,h.fc.rep,
      Or.inl (by omega)⟩

end Ref939

namespace Ref939

structure Form (m : ℕ) where
  u : ℕ
  v : ℕ
  w : ℕ
  z : ℕ
  hu : 0 < u
  hv : 0 < v
  hw : 0 < w
  hz : 0 < z
  sf : Squarefree (v*w*z)
  eq : z^7*w^6*v^5*u^4 = m

def Canonical (m : ℕ) := Nonempty (Form m)

theorem Form.support {m : ℕ} (a : Form m) : a.v*a.w*a.z ∣ m := by
  refine dvd_trans ?_ (dvd_of_eq a.eq)
  rw [show a.v*a.w*a.z = a.z*a.w*a.v by ac_rfl]
  exact dvd_mul_of_dvd_left (mul_dvd_mul
    (mul_dvd_mul (dvd_pow_self _ (by decide : 7 ≠ 0)) (dvd_pow_self _ (by decide : 6 ≠ 0)))
    (dvd_pow_self _ (by decide : 5 ≠ 0))) _

theorem Canonical.mul {m n : ℕ} (hm : Canonical m) (hn : Canonical n)
    (cp : m.Coprime n) : Canonical (m*n) := by
  obtain ⟨a⟩ := hm
  obtain ⟨b⟩ := hn
  refine ⟨a.u*b.u,a.v*b.v,a.w*b.w,a.z*b.z,
    Nat.mul_pos a.hu b.hu,Nat.mul_pos a.hv b.hv,Nat.mul_pos a.hw b.hw,
    Nat.mul_pos a.hz b.hz,?_,?_⟩
  · rw [show a.v*b.v*(a.w*b.w)*(a.z*b.z) = (a.v*a.w*a.z)*(b.v*b.w*b.z) by ac_rfl]
    exact (Nat.squarefree_mul ((cp.coprime_dvd_left a.support).coprime_dvd_right b.support)).mpr
      ⟨a.sf,b.sf⟩
  · refine Eq.trans ?_ (congrArg₂ (· * ·) a.eq b.eq)
    simp only [mul_pow]
    ac_rfl

theorem Canonical.pow {p e : ℕ} (hp : p.Prime) (he : 4 ≤ e) : Canonical (p^e) := by
  have hs : Squarefree p := (Nat.squarefree_and_prime_pow_iff_prime.mpr hp).1
  have pp := hp.pos
  let k := (e-4)/4
  have dis : e = 4*k+4 ∨ e = 4*k+5 ∨ e = 4*k+6 ∨ e = 4*k+7 := by unfold k; omega
  rcases dis with h|h|h|h <;> rw [h]
  · exact ⟨p^(k+1),1,1,1,by positivity,by decide,by decide,by decide,by simp,by
      simp only [one_pow,one_mul,← pow_mul]; congr 1; omega⟩
  · exact ⟨p^k,p,1,1,by positivity,pp,by decide,by decide,by simpa using hs,by
      simp only [one_pow,one_mul,← pow_mul,← pow_add]; congr 1; omega⟩
  · exact ⟨p^k,1,p,1,by positivity,by decide,pp,by decide,by simpa using hs,by
      simp only [one_pow,mul_one,one_mul,← pow_mul,← pow_add]; congr 1; omega⟩
  · exact ⟨p^k,1,1,p,by positivity,by decide,by decide,pp,by simpa using hs,by
      simp only [one_pow,mul_one,← pow_mul,← pow_add]; congr 1; omega⟩

theorem Full.canonical {n : ℕ} (h : Full n) : Canonical n := by
  suffices aux : ∀ s : Finset ℕ, s ⊆ n.primeFactors →
      Canonical (∏ p ∈ s, p ^ n.factorization p) by
    simpa only [← Nat.prod_primeFactors_pow_factorization h.1.ne'] using aux _ (Finset.Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.prod_empty]
    exact ⟨1,1,1,1,by decide,by decide,by decide,by decide,by simp,by decide⟩
  | @insert p s hps ih =>
    intro hs
    rw [Finset.prod_insert hps]
    obtain ⟨hm,hs'⟩ := Finset.insert_subset_iff.mp hs
    have hp := Nat.prime_of_mem_primeFactors hm
    refine (Canonical.pow hp ((hp.pow_dvd_iff_le_factorization h.1.ne').mp
      (h.2 p hp (Nat.dvd_of_mem_primeFactors hm)))).mul (ih hs') ?_
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    have pq := (Nat.coprime_primes hp (Nat.prime_of_mem_primeFactors (hs' hq))).mpr
      (show p ≠ q by rintro rfl; contradiction)
    exact (pq.pow_left _).pow_right _

end Ref939

namespace Ref939

/- A complete four-power scan. Each node either cuts off its whole
   interval by a monotone lower bound, or checks both children. -/
def walk (B k a : ℕ) (f : ℕ → Bool) : ℕ → ℕ → Bool :=
  Nat.rec
    (fun i => let x := a.mul (i.pow k); B.ble x || f x)
    (fun b next i => B.ble (a.mul (i.pow k)) ||
      (next i && next (i.add (Nat.shiftLeft 1 b))))

theorem walk_ok {B k a b lo u : ℕ} {f : ℕ → Bool}
    (ok : walk B k a f b lo) (low : lo ≤ u) (high : u < lo+2^b)
    (small : a * u^k < B) : f (a * u^k) := by
  induction b generalizing lo with
  | zero =>
    have e : lo = u := by simp at high; omega
    subst lo
    change (Nat.ble B (a*u^k) || f (a*u^k)) = true at ok
    simpa [Nat.ble_eq, not_le.mpr small] using ok
  | succ b ih =>
    have n : ¬ B ≤ a*lo^k :=
      not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.pow_le_pow_left low _)) small)
    change (Nat.ble B (a*lo^k) ||
      (walk B k a f b lo && walk B k a f b (lo+(1 <<< b)))) = true at ok
    simp only [Nat.ble_eq, Bool.or_eq_true, n, false_or, Bool.and_eq_true,
      Nat.shiftLeft_eq, one_mul] at ok
    rw [pow_succ] at high
    rcases lt_or_ge u (lo+2^b) with h|h
    · exact ih ok.1 low h
    · exact ih ok.2 h (by omega)

def cover (bits : ℕ) (f : ℕ → Bool) : Bool :=
  let B := 2^bits
  let scan (k a : ℕ) (g : ℕ → Bool) := walk B k a g ((bits+k-1)/k) 1
  scan 7 1 fun z => scan 6 z fun w => scan 5 w fun v => scan 4 v f

theorem reach {bits a u k : ℕ} (ha : 0 < a) (hk : 0 < k)
    (small : a*u^k < 2^bits) : u < 1+2^((bits+k-1)/k) := by
  have hpow : bits ≤ (bits+k-1)/k*k := by
    have h := Nat.mod_lt (bits+k-1) hk
    have e := Nat.mod_add_div (bits+k-1) k
    rw [mul_comm _ k]
    omega
  by_contra! h
  have t := Nat.pow_le_pow_right (by decide : 0 < 2) hpow
  rw [pow_mul] at t
  exact small.not_ge (t.trans ((Nat.pow_le_pow_left (by omega : 2^((bits+k-1)/k) ≤ u) k).trans
    (Nat.le_mul_of_pos_left _ ha)))

theorem cover_ok {bits n : ℕ} {f : ℕ → Bool} (ok : cover bits f)
    (rep : Rep n) (small : n < 2^bits) : f n := by
  obtain ⟨u,v,w,z,hu,hv,hw,hz,rfl⟩ := rep
  have h₅ := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos hu 4)) small
  have h₆ := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos hv 5)) h₅
  have h₇ := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos hw 6)) h₆
  have h₇' : 1*z^7 < 2^bits := by rwa [one_mul]
  unfold cover at ok
  dsimp only at ok
  have a := walk_ok ok hz (reach (by decide) (by decide) h₇') h₇'
  rw [one_mul] at a
  have b := walk_ok a hw (reach (by positivity) (by decide) h₆) h₆
  have c := walk_ok b hv (reach (by positivity) (by decide) h₅) h₅
  exact walk_ok c hu (reach (by positivity) (by decide) small) small

/- The position returned by findIx is verified separately. No ordering
   or other invariant of the supplied table is trusted. -/
def findIx (row : ℕ → ℕ) (n : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun i => i) (fun b next i =>
    let j := i.add (Nat.shiftLeft 1 b)
    next (bif (row j).ble n then j else i))

structure Cert where
  size : ℕ → ℕ
  row : ℕ → ℕ → ℕ
  test : ℕ → Bool
  depth : ℕ

namespace Cert
variable (t : Cert)

def entry (n : ℕ) : Bool :=
  let r := n.mod 16
  let i := findIx (fun j => bif (t.size r).ble j then n+1 else t.row r j) n t.depth 0
  (n.mod 2).beq 1 && (i.add 1).ble (t.size r) && (t.row r i).beq n

def accepts (n : ℕ) : Bool :=
  bif (n.mod 2).beq 0 then t.test n else t.entry n

def Has (n : ℕ) : Prop := ∃ i, i < t.size (n % 16) ∧ t.row (n % 16) i = n

theorem has {n : ℕ} (ok : t.accepts n) (odd : n % 2 = 1) : t.Has n := by
  have h : Nat.beq (n.mod 2) 0 = false := by change Nat.beq (n % 2) 0 = false; rw [odd]; rfl
  unfold accepts at ok
  rw [h] at ok
  change t.entry n = true at ok
  simp only [entry, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at ok
  exact ⟨_,ok.1.2,ok.2⟩

theorem hits {n : ℕ} (ok : t.accepts n) (even : 16 ∣ n) : t.test n := by
  have h : Nat.beq (n.mod 2) 0 = true := by rw [Nat.beq_eq]; change n % 2 = 0; omega
  unfold accepts at ok
  rw [h] at ok
  exact ok

end Cert
end Ref939
