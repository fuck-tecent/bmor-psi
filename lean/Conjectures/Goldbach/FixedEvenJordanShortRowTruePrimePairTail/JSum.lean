import Conjectures.Goldbach.FixedEvenJordanShortRowTruePrimePairTail.JWeight
open Real Finset JordanPeel
open scoped Classical
noncomputable section
namespace JT
open RootPrime (H)
variable {x p q r : ℕ} {s d C : ℝ}

def keys (x : ℕ) (d : ℝ) := ⌊exp (d*log x)⌋₊.primesLE
def eligible (x : ℕ) (d : ℝ) := (Icc 1 x).filter fun r => 0<u x r ∧ u x r ≤ d
def fiber (x : ℕ) (d : ℝ) (p : ℕ) := (eligible x d).filter fun r => p∈P x r
def together (x : ℕ) (d : ℝ) (p q : ℕ) := (fiber x d p).filter fun r => q∈(P x r).erase p
def pair (x : ℕ) (s : ℝ) (r p q : ℕ) := weight x s r * (a x (p*r)*a x (q*r))
def rest (x : ℕ) (s : ℝ) (r p : ℕ) := ∑ q∈(P x r).erase p, pair x s r p q
def charge (x : ℕ) (s : ℝ) (r p : ℕ) := weight x s r*a x (p*r)+rest x s r p/m x r

lemma switch (U : Finset ℕ) (T : ℕ→Finset ℕ) (A : Finset ℕ)
    (ht : ∀r∈U, T r ⊆ A) (f : ℕ→ℕ→ℝ) :
    (∑r∈U, ∑p∈T r, f r p) = ∑p∈A, ∑r∈U.filter (fun r => p∈T r),f r p := by
  simp_rw [sum_filter]
  rw [sum_comm (s:=A)]
  refine sum_congr rfl fun r hr => ?_
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (ht r hr)]

lemma cover (hx : 16≤(x:ℝ)) (hr : r∈eligible x d) : P x r ⊆ keys x d := by
  intro p hp
  obtain ⟨ha,hb,hc⟩ := prime_mem hp
  have hx0 := log_pos (show 1<(x:ℝ) by linarith)
  have h1 := (div_le_iff₀ hx0).mp (mem_filter.mp hr).2.2
  have h2 := log_le_log (Nat.cast_pos.mpr ha.pos) hc
  exact Nat.mem_primesLE.mpr ⟨Nat.le_floor ((exp_log (Nat.cast_pos.mpr ha.pos : (0:ℝ)<p)).symm.le.trans
    (exp_le_exp.mpr (h2.trans h1))),ha⟩

lemma key_small (hx : 16≤(x:ℝ)) (hd : d≤1663/10000) (hp : p∈keys x d) :
    (p:ℝ) ≤ √x := by
  have hx0 : (0:ℝ)<x := by linarith
  have h1 := (Nat.cast_le (α:=ℝ) |>.mpr (Nat.mem_primesLE.mp hp).1).trans (Nat.floor_le (exp_pos _).le)
  apply h1.trans
  rw [show √x = exp (log x/2) by rw [exp_half,exp_log hx0]]
  exact exp_le_exp.mpr (by nlinarith [log_pos (show 1<(x:ℝ) by linarith)])

lemma check_fiber (h : r∈fiber x d p) : 1≤r ∧ 0<u x r ∧ p∈P x r := by
  obtain ⟨he,hp⟩ := mem_filter.mp h
  obtain ⟨hr,hu,_⟩ := mem_filter.mp he
  exact ⟨(mem_Icc.mp hr).1,hu,hp⟩

lemma first (hx : 16≤(x:ℝ)) (hs : 1 ≤ s) (hd : d≤1663/10000) (hp : p∈keys x d) :
    (∑ r∈fiber x d p, weight x s r*a x (p*r)) ≤ fee x s p := by
  have h := (Nat.mem_primesLE.mp hp).2
  have hh : diffs (fun _ : Fin 1 => p) 0 :=
    fun i j hij => (hij (Subsingleton.elim i j)).elim
  have ht := weighted (U:=fiber x d p) hx hs le_rfl (by decide) hh (fun _ => h) h.pos
    (key_small hx hd hp) (fun _ hr => by
      obtain ⟨h1,h2,h3⟩ := check_fiber hr
      exact ⟨h1,h2,h3,fun _ => h3⟩)
  simpa [H,RootPrime.fac] using ht

lemma second (hx : 16≤(x:ℝ)) (hs : 1 ≤ s) (hd : d≤1663/10000)
    (hp : p∈keys x d) (hq : q∈nbr p) :
    (∑ r∈together x d p q,pair x s r p q) ≤ fee x s p*H (Nat.dist p q) := by
  have h := (Nat.mem_primesLE.mp hp).2
  obtain ⟨hne,hq'⟩ := mem_erase.mp hq
  have hq0 := (mem_filter.mp hq').2.1
  let v := ![p,q]
  have hh : diffs v (Nat.dist p q) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [v,Nat.dist] at * <;> omega
  have hp' : ∀ i, (v i).Prime := by intro i; fin_cases i <;> simp [v,h,hq0]
  have ht := weighted (U:=together x d p q) hx hs (by decide) le_rfl hh hp' h.pos
    (key_small hx hd hp) (fun _ hr => by
      obtain ⟨h1,h2⟩ := mem_filter.mp hr
      obtain ⟨h3,h4,h5⟩ := check_fiber h1
      refine ⟨h3,h4,h5,?_⟩
      have h6 := (mem_erase.mp h2).2
      intro i
      fin_cases i <;> simp [v,h5,h6])
  simpa [Fin.prod_univ_two,v,pair] using ht

lemma all_neighbors (hx : 16≤(x:ℝ)) (hs : 1 ≤ s) (hd : d≤1663/10000)
    (hp : p∈keys x d) :
    (∑r∈fiber x d p, rest x s r p) ≤ fee x s p * mass p := by
  unfold rest
  rw [switch _ (fun r => (P x r).erase p) (nbr p) (fun r h _ hq => qmem (check_fiber h).2.2 hq)]
  apply le_trans (sum_le_sum fun q hq => second hx hs hd hp hq)
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (fee_pos _ _ _)

end JT
