import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Rounding

/-! Density evaluation. Row z stores jets at displacement 2z. A column
is indexed by one plus the divided power order, so indices add under
convolution without correction. -/
namespace Disc35.Pack
open Grid Spline Model Integrals

set_option maxHeartbeats 3000000 in
def force {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive:=fun _ => α) (f 0) (fun i _ => f (i+1)) n

@[simp] theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by
  cases n <;> rfl

set_option maxHeartbeats 3000000 in
def fac : ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ) 1 (fun i y => Nat.mul (Nat.add i 1) y)

set_option maxHeartbeats 3000000 in
theorem fac_eq (n : ℕ) : fac n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (n+1)*fac n = _
    rw [Nat.factorial_succ,ih]

set_option maxHeartbeats 3000000 in
def deg (n : ℕ) := Nat.mul 12 n
set_option maxHeartbeats 3000000 in
def stride (n : ℕ) := Nat.add (deg n) 1

set_option maxHeartbeats 3000000 in
theorem order_bound (i : ℕ) (hi : i < 14) (j : Jet) (hj : j ∈ table i) :
    j.k+1 ≤ 12 := by
  have h : (List.range 14).all (fun i => (table i).all (fun j => j.k+1 ≤ 12)) = true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h _ (List.mem_range.mpr hi)) _ hj)

set_option maxHeartbeats 3000000 in
theorem col_bound (p : List ℕ) (hp : Valid p) (j : Jet) (hj : j ∈ product p) :
    j.k+1 ≤ deg p.length := by
  induction p generalizing j with
  | nil => simp [product] at hj
  | cons i p ih =>
    have hi := hp i (by simp)
    cases p with
    | nil => rw [product] at hj; exact order_bound i hi j hj
    | cons k p =>
      rw [product,tensor] at hj
      obtain ⟨a,ha,h'⟩ := List.mem_flatMap.mp hj
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h'
      have h1 := order_bound i hi _ ha
      have h2 := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) _ hb
      change a.k+b.k+1+1 ≤ 12*((k::p).length+1)
      change b.k+1 ≤ 12*(k::p).length at h2
      omega

set_option maxHeartbeats 3000000 in
theorem coords {n : ℕ} {j : Jet} (hj : j.k+1 ≤ deg n) :
    index (stride n) j / stride n = j.z ∧ index (stride n) j % stride n = j.k+1 := by
  let s := stride n
  have hs : j.k+1 < s := Nat.lt_succ_of_le hj
  change (s*j.z+(j.k+1))/s = _ ∧ (s*j.z+(j.k+1)) % s = _
  rw [Nat.add_comm (s*j.z), Nat.add_mul_div_left _ _ (by omega : 0 < s),
    Nat.div_eq_of_lt hs,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hs]
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 3000000 in
def limit (n rows : ℕ) := Nat.mul (stride n) rows

set_option maxHeartbeats 3000000 in
def evalOK (p : List ℕ) (b rows : ℕ) (f : ℕ → ℕ) :=
  Nat.blt (Nat.mul 2 (Nat.mul (across (fun i => size (table i)) p)
    (budget f (limit p.length rows)))) b

set_option maxHeartbeats 3000000 in
def pm (s b m : ℕ) (p : List ℕ) :=
  p.foldr (fun i x => ((encode s b (table i) * x) % (m:ℤ))) 1

set_option maxHeartbeats 3000000 in
theorem pm_eq (s b m : ℕ) (p : List ℕ) :
    Int.ModEq m (pm s b m p) (packed s b p) := by
  induction p with
  | nil => exact Int.ModEq.refl _
  | cons i p ih =>
    show (encode s b (table i) * pm s b m p % (m:ℤ)) % (m:ℤ) =
      (encode s b (table i) * packed s b p) % m
    rw [Int.emod_emod]
    exact ih.mul_left _

set_option maxHeartbeats 3000000 in
theorem Near.mod {b t a : ℕ} {x x' y : ℤ} (h : Near b t x y a)
    (e : Int.ModEq (↑(t*b:ℕ)) x' x) : Near b t x' y a := by
  obtain ⟨h,q,hq⟩ := h
  obtain ⟨r,hr⟩ := Int.modEq_iff_dvd.mp e
  rw [Nat.cast_mul] at hr
  refine ⟨h,q-r,?_⟩
  rw [show x'-(y+(q-r)*b)*t = x-(y+q*b)*t by linarith only [hr]]
  exact hq

set_option maxHeartbeats 3000000 in
def execAt (p : List ℕ) (b rows : ℕ) (f : ℕ → ℕ) :=
  force p.length fun n =>
  let h := limit n rows
  let t := Nat.pow b h
  read b t (pm (stride n) b (Nat.mul t b) p * (b:ℤ) * (dual b f h:ℤ))

set_option maxHeartbeats 3000000 in
theorem exec_eq (p : List ℕ) (hp : p ≠ []) (b rows : ℕ) (f : ℕ → ℕ)
    (hcut : ∀ i, limit p.length rows ≤ i → f i = 0)
    (ok : evalOK p b rows f = true)
    (nn : 0 ≤ test (stride p.length) f (product p)) :
    (execAt p b rows f : ℤ) = test (stride p.length) f (product p) := by
  have h : 2 * (across (fun i => size (table i)) p * budget f (limit p.length rows)) < b :=
    Nat.blt_eq.mp ok
  rw [size_correct p hp] at h
  have hb : 0 < b := by omega
  simp only [execAt,force_eq]
  have r := encode_near (stride p.length) b hb f (limit p.length rows) (product p)
    (fun _ _ => hcut _)
  rw [← packed_correct _ _ _ hp] at r
  apply outward_arithmetic (pow_pos hb _) _ h nn
  exact r.mod (((pm_eq _ _ _ _).mul_right _).mul_right _)

set_option maxHeartbeats 3000000 in
def weights (n t i : ℕ) :=
  let z := Nat.div i (stride n)
  let k := Nat.sub (Nat.mod i (stride n)) 1
  bif Nat.blt (Nat.mul 2 z) t then
    Nat.mul (Nat.pow (Nat.sub t (Nat.mul 2 z)) k) (Nat.div (fac (deg n)) (fac k))
  else 0

set_option maxHeartbeats 3000000 in
def rowsFor (t : ℕ) := Nat.div (Nat.add t 1) 2

set_option maxHeartbeats 3000000 in
theorem cut_weights (n t i : ℕ) (hi : limit n (rowsFor t) ≤ i) : weights n t i = 0 := by
  have hs : 0 < stride n := Nat.succ_pos _
  have hz := (Nat.le_div_iff_mul_le hs).mpr (show rowsFor t * stride n ≤ i by
    rw [Nat.mul_comm]; exact hi)
  have h : ¬2*(i/stride n) < t := by change (t+1)/2 ≤ _ at hz; omega
  unfold weights
  have he : Nat.blt (2*(i/stride n)) t = false := by exact Bool.eq_false_iff.mpr (fun e => h (Nat.blt_eq.mp e))
  change (bif Nat.blt (2*(i/stride n)) t then _ else _) = _
  rw [he];rfl

set_option maxHeartbeats 3000000 in
theorem fac_ratio {k n : ℕ} (hk : k ≤ n) :
    ((fac n / fac k : ℕ):ℝ) = (fac n:ℝ) / k.factorial := by
  rw [fac_eq,fac_eq,Nat.cast_div (Nat.factorial_dvd_factorial hk) (by positivity)]

set_option maxHeartbeats 3000000 in
theorem weight_spec (n t : ℕ) (j : Jet) (hj : j.k+1 ≤ deg n) :
    (weights n t (index (stride n) j):ℝ) =
      (fac (deg n):ℝ) * pulse j.z j.k t := by
  obtain ⟨hz,hk⟩ := coords hj
  unfold weights
  change (↑(bif Nat.blt (2*(index (stride n) j / stride n)) t then
    (t-2*(index (stride n) j / stride n))^(index (stride n) j % stride n - 1) *
    (fac (deg n) / fac (index (stride n) j % stride n - 1)) else 0):ℝ) = _
  rw [hz,hk,Nat.add_sub_cancel,pulse]
  by_cases h : 2*j.z < t
  · have he : 2*(j.z:ℝ) < t := by exact_mod_cast h
    rw [Nat.blt_eq.mpr h,Bool.cond_true,ite_eq_left he,Nat.cast_mul,fac_ratio (by omega),
      Nat.cast_pow,Nat.cast_sub h.le, Nat.cast_mul,Nat.cast_ofNat,dp]
    ring
  have he : ¬2*(j.z:ℝ) < t := by exact_mod_cast h
  have hh : Nat.blt (2*j.z) t = false := by exact Bool.eq_false_iff.mpr (fun e => h (Nat.blt_eq.mp e))
  rw [hh,Bool.cond_false,ite_eq_right he,Nat.cast_zero,mul_zero]

set_option maxHeartbeats 3000000 in
theorem test_slice (n t : ℕ) (l : List Jet) (hl : ∀ j ∈ l, j.k+1 ≤ deg n) :
    (test (stride n) (weights n t) l:ℝ) = (fac (deg n):ℝ) * eval l t := by
  induction l with
  | nil => simp [test,eval_nil]
  | cons j l ih =>
    rw [eval_cons,test,listSum_cons,Int.cast_add,Int.cast_mul,Int.cast_natCast,
      weight_spec n t j (hl j (by simp))]
    unfold test at ih
    rw [ih (fun k hk => hl _ (List.mem_cons_of_mem _ hk)),value]
    ring

set_option maxHeartbeats 3000000 in
/-- Bit widths are only performance hints. Each cell rechecks the
required strict inequality using the actual two coefficient norms. -/
def bits : ℕ → ℕ
  | 2 => 236 | 3 => 331 | 4 => 431 | 5 => 536 | 6 => 645
  | 7 => 760 | 8 => 874 | 9 => 990 | 10 => 1107 | 11 => 1227
  | 12 => 1348 | 13 => 1474 | 14 => 1598 | 15 => 1723 | 16 => 1850
  | 17 => 1977 | 18 => 2105 | 19 => 2234 | 20 => 2365 | 21 => 2496
  | _ => 3000

set_option maxHeartbeats 3000000 in
def base (n : ℕ) := Nat.pow 2 (bits n)

set_option maxHeartbeats 3000000 in
def sliceOK (p : List ℕ) := force p.length fun n =>
  force (64-bottom p) fun t => evalOK p (base n) (rowsFor t) (weights n t)
set_option maxHeartbeats 3000000 in
def sliceInt (p : List ℕ) := force p.length fun n =>
  force (64-bottom p) fun t => execAt p (base n) (rowsFor t) (weights n t)

set_option maxHeartbeats 3000000 in
def divLo (p : List ℕ) := Nat.mul (fac (deg p.length)) (across big p)
set_option maxHeartbeats 3000000 in
def divHi (p : List ℕ) := Nat.mul (fac (deg p.length)) (across small p)

set_option maxHeartbeats 3000000 in
theorem slice_interval (p : List ℕ) (hp : Valid p) (hne : p ≠ []) (ok : sliceOK p = true) :
    Encl (divLo p) (divHi p) (slice p) (sliceInt p) := by
  simp only [sliceOK,force_eq] at ok
  simp only [sliceInt,force_eq]
  let t := 64-bottom p
  have h := density_bound p hp t
  have hs := test_slice p.length t (product p) (col_bound p hp)
  have hnn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (fac (deg p.length))) h.pos
  rw [← hs] at hnn
  have he := exec_eq p hne _ _ _ (cut_weights _ _) ok (by exact_mod_cast hnn)
  rw [← he,Int.cast_natCast] at hs
  have hf : 0 < fac (deg p.length) := by rw [fac_eq]; exact Nat.factorial_pos _
  have res := (show Encl (fac (deg p.length)) (fac (deg p.length)) 1
    (fac (deg p.length)) from ⟨hf,hf,by norm_num,by simp,by simp⟩).mul h
  rw [one_mul,←hs] at res
  exact res

end Disc35.Pack
