import Mathlib

/- Prescribed-carry representations, following Yanqi Chen, Theorem 3 and (4.12).

   The input AP estimate is whymustihaveaname's PcFixedShiftApDistribution
   (afaba8e95). We use the arbitrary-mass linear sieve and the Mertens
   and prime-sum results of ChenProgressionsNThirtieth (8f3c205c8).
   We retain a fixed small loss of level to absorb the pre-sieve. Each
   modulus can be charged at most five times in the marked sums.
   The weight has a positive numerical margin after lowering the sifting
   threshold for the largest marks. The squarefree estimate uses a separate
   expansion over finite prime sets and a uniform tail bound.
-/

namespace Pc4
open Finset Real
noncomputable section
def z0 : ℝ := 33/625
def lev : ℝ := 33/125
def topP : ℝ := 6567/25000
def lev' : ℝ := 4.99999 * z0
def zed (X : ℕ) : ℝ := (X:ℝ)^z0
def frac (X p : ℕ) : ℝ := log (p:ℝ)/log (X:ℝ)
def wt (X p : ℕ) : ℝ := 1 - frac X p / topP

def oddPr (B : ℕ) (z : ℝ) : Finset ℕ :=
  (range ⌈z⌉₊).filter (fun p => p.Prime ∧ 2 < p ∧ ¬ p ∣ B)
def vprod (B : ℕ) (z : ℝ) : ℝ := ∏ p ∈ oddPr B z, (1 - 1 / ((p:ℝ)-1))
def sing (N : ℕ) : ℝ := ∏ p ∈ N.primeFactors.filter (2 < ·), (p:ℝ)/((p:ℝ)-1)
def sift (I : Finset ℕ) (B : ℕ) (z : ℝ) : Finset ℕ :=
  I.filter (fun n => ∀ p ∈ oddPr B z, ¬p ∣ n)
def smass (I : Finset ℕ) (a : ℕ → ℝ) (B : ℕ) (z : ℝ) (e : ℕ) : ℝ :=
  ∑ n ∈ sift (I.filter (fun n => e ∣ n)) B z, a n

def mods (X B : ℕ) : Finset ℕ :=
  (Icc 1 ⌊(X:ℝ)^lev⌋₊).filter (fun d => d.Coprime B)
def err (I : Finset ℕ) (a : ℕ → ℝ) (M : ℝ) (d : ℕ) : ℝ :=
  |(∑ n ∈ I.filter (fun n => d ∣ n), a n) - M / (d.totient:ℝ)|
def totErr (X B : ℕ) (I : Finset ℕ) (a : ℕ → ℝ) (M : ℝ) : ℝ :=
  ∑ d ∈ mods X B, err I a M d
def piece (X B : ℕ) (I : Finset ℕ) (a : ℕ → ℝ) (M : ℝ) (e : ℕ) : ℝ :=
  ∑ d ∈ (mods X B).filter (fun d => e ∣ d), err I a M d
def marks (X B : ℕ) : Finset ℕ :=
  (Ico ⌈zed X⌉₊ ⌈(X:ℝ)^topP⌉₊).filter (fun p => p.Prime ∧ ¬ p ∣ B)
theorem mem_marks {X B p : ℕ} : p ∈ marks X B ↔ p.Prime ∧ ¬p ∣ B ∧
    zed X ≤ p ∧ (p:ℝ) < (X:ℝ)^topP := by
  simp only [marks,mem_filter,mem_Ico,Nat.ceil_le,Nat.lt_ceil]
  tauto
theorem mark_range {X B p : ℕ} (hx : 1 < (X:ℝ)) (hp : p ∈ marks X B) :
    z0 ≤ frac X p ∧ frac X p < topP := by
  obtain ⟨h,_,hl,hu⟩ := mem_marks.mp hp
  have h0 : 0 < (X:ℝ) := by linarith
  have h1 : 0 < (p:ℝ) := by exact_mod_cast h.pos
  have ha := log_le_log (rpow_pos_of_pos h0 _) hl
  have hb := log_lt_log h1 hu
  rw [log_rpow h0] at ha hb
  exact ⟨(le_div_iff₀ (log_pos hx)).mpr ha, (div_lt_iff₀ (log_pos hx)).mpr hb⟩

theorem mark_wt {X B p : ℕ} (hx : 1 < (X:ℝ)) (hp : p ∈ marks X B) :
    0 ≤ wt X p ∧ wt X p ≤ 1 := by
  have hr := mark_range hx hp
  unfold wt
  unfold topP z0 at *
  constructor <;> linarith [hr.1,hr.2]

theorem piece_one (X B : ℕ) (I : Finset ℕ) (a : ℕ → ℝ) (M : ℝ) :
    piece X B I a M 1 = totErr X B I a M := by
  simp [piece,totErr]

theorem mark_count {X B d : ℕ} (hx : 1 < (X:ℝ)) (hd : d ∈ mods X B) :
    ((marks X B).filter (fun p => p ∣ d)).card ≤ 5 := by
  let S := (marks X B).filter (fun p => p ∣ d)
  obtain ⟨⟨hd1, hd2⟩,_⟩ := (show (1 ≤ d ∧ d ≤ ⌊(X:ℝ)^lev⌋₊) ∧ d.Coprime B by
    simpa only [mods,mem_filter,mem_Icc] using hd)
  have sub : S ⊆ d.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_marks.mp (mem_filter.mp hp).1).1,
      (mem_filter.mp hp).2,by omega⟩
  have hl : (∏ p ∈ S, p) ≤ d := Nat.le_of_dvd hd1
    ((prod_dvd_prod_of_subset S d.primeFactors (fun p => p) sub).trans
        (Nat.prod_primeFactors_dvd d))
  have h0 : 0 < (X:ℝ) := by linarith
  have hh : (X:ℝ) ^ (z0 * (S.card:ℝ)) ≤ (X:ℝ)^lev := by
    rw [Real.rpow_mul_natCast h0.le, ← prod_const]
    calc
      _ ≤ ∏ p ∈ S, (p:ℝ) := prod_le_prod₀ (fun _ _ => (Real.rpow_pos_of_pos h0 z0).le)
        (fun p hp => (mem_marks.mp (mem_filter.mp hp).1).2.2.1)
      _ ≤ (d:ℝ) := by rw [← Nat.cast_prod]; exact_mod_cast hl
      _ ≤ _ := (Nat.le_floor_iff (by positivity)).mp hd2
  have hh' := (Real.rpow_le_rpow_left_iff hx).mp hh
  change S.card ≤ 5
  unfold lev z0 at hh'
  exact_mod_cast (show (S.card:ℝ) ≤ 5 by linarith)

theorem mark_piece {X B : ℕ} (hx : 1 < (X:ℝ)) (I : Finset ℕ) (a : ℕ → ℝ) (M : ℝ) :
    ∑ p ∈ marks X B, wt X p * piece X B I a M p ≤ 5 * totErr X B I a M := by
  unfold piece totErr
  simp_rw [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_le_sum fun d hd => ?_
  rw [← sum_filter]
  have he : 0 ≤ err I a M d := abs_nonneg _
  calc
    _ ≤ ∑ _p ∈ (marks X B).filter (fun p => p ∣ d), err I a M d :=
        sum_le_sum fun p hp => mul_le_of_le_one_left he (mark_wt hx (mem_filter.mp hp).1).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast mark_count hx hd) he

end
end Pc4

namespace Pc4
open Finset
noncomputable section

def primeW (x : ℕ) : ℝ := if x.Prime then Real.log x else 0
def p4 (X : ℕ) (I : Finset ℕ) := I.filter (fun n => Squarefree n ∧
  (∀ p : ℕ, p ∈ n.primeFactors → zed X ≤ (p:ℝ)) ∧ n.factorization.sum (fun _ k => k) ≤ 4)

def APhyp (b dstep K H : ℕ) (A c : ℝ) : Prop := by
  classical
  let P := primeW
  exact
        ∀ (h : ℕ) (σ : Fin h → ℤ) (ℓ r : Fin h → ℕ) (u₀ : ℕ) (a : ℤ),
          (hh : H ≤ h) → (hpos : 0 < h) → (∀ j : Fin h, σ j = 1 ∨ σ j = -1) →
          (∀ j : Fin h, r j ≤ K) →
          (∀ j : Fin h, (dstep = 1 ∧ K = 1 → ℓ j ≤ 1) ∧
            (101 ≤ b ∧ Odd b ∧ dstep = 2 ∧ K = 1 → ℓ j = 0) ∧
            (4001 ≤ b ∧ dstep = 2 ∧ 2 ≤ K → ℓ j + K ≤ b / 50)) →
          let j₀ : Fin h := ⟨0, hpos⟩
          let a_dig : Fin h → ℤ := fun j => (b : ℤ) - 1 + σ j * ((dstep * (ℓ j + r j) : ℕ) : ℤ)
          let I_lo : Fin h → ℕ := fun j => Int.toNat (max 0 (a_dig j - (b : ℤ) + 1))
          let I_hi : Fin h → ℕ := fun j => Int.toNat (min ((b : ℤ) - 1) (a_dig j))
          I_lo j₀ ≤ u₀ → u₀ ≤ I_hi j₀ → Nat.Coprime u₀ b →
          let box_u := Fintype.piFinset (fun j : Fin h =>
            if j = j₀ then {u₀} else Finset.Icc (I_lo j) (I_hi j))
          let val : (Fin h → ℕ) → ℕ := fun x => ∑ j : Fin h, x j * b ^ (j : ℕ)
          let X : ℕ := b ^ h
          let D_u : ℕ := box_u.card
          ∑ d ∈ (Finset.Icc 1 (Nat.floor ((X : ℝ) ^ ((33 / 125 : ℝ))))).filter
              (fun d => Nat.Coprime d (a.natAbs * b)),
            |∑ x ∈ box_u.filter (fun x => (d : ℤ) ∣ ((val x : ℤ) - a)), P (val x) -
              ((b : ℝ) / (Nat.totient b : ℝ)) * ((D_u : ℝ) / (Nat.totient d : ℝ))| ≤
            A * (D_u : ℝ) * Real.exp (-c * Real.sqrt (Real.log (X : ℝ)))

def ApConv (b dstep K H : ℕ) (A c : ℝ) : Prop := by
  classical
  let P := primeW
  exact
        ∀ (h : ℕ) (σ : Fin h → ℤ) (ℓ r : Fin h → ℕ) (eps : ℤ),
          (hh : H ≤ h) → (hpos : 0 < h) → (∀ j : Fin h, σ j = 1 ∨ σ j = -1) →
          (∀ j : Fin h, r j ≤ K) →
          (∀ j : Fin h, (dstep = 1 ∧ K = 1 → ℓ j ≤ 1) ∧
            (101 ≤ b ∧ Odd b ∧ dstep = 2 ∧ K = 1 → ℓ j = 0) ∧
            (4001 ≤ b ∧ dstep = 2 ∧ 2 ≤ K → ℓ j + K ≤ b / 50)) →
          (eps = -1 ∨ eps = 1) →
          let j₀ : Fin h := ⟨0, hpos⟩
          let a_dig : Fin h → ℤ := fun j => (b : ℤ) - 1 + σ j * ((dstep * (ℓ j + r j) : ℕ) : ℤ)
          let I_lo : Fin h → ℕ := fun j => Int.toNat (max 0 (a_dig j - (b : ℤ) + 1))
          let I_hi : Fin h → ℕ := fun j => Int.toNat (min ((b : ℤ) - 1) (a_dig j))
          let T : ℤ := ∑ j : Fin h, σ j * ((dstep * (ℓ j + r j) : ℕ) : ℤ) * (b : ℤ) ^ (j : ℕ)
          let X : ℕ := b ^ h
          let N : ℤ := if eps = -1 then (X : ℤ) - 1 + T else -T
          let m₀ : ℕ := (Finset.Icc (I_lo j₀) (I_hi j₀)).card
          let good_u := (Finset.Icc (I_lo j₀) (I_hi j₀)).filter
            (fun u => Nat.Coprime u b ∧ Int.gcd ((N + eps * (u : ℤ))) (b : ℤ) = 1)
          let ρ : ℝ := (good_u.card : ℝ) / (m₀ : ℝ)
          N ≠ 0 → Even N → 0 < ρ →
          let box := Fintype.piFinset (fun j : Fin h => Finset.Icc (I_lo j) (I_hi j))
          let val : (Fin h → ℕ) → ℕ := fun x => ∑ j : Fin h, x j * b ^ (j : ℕ)
          let D : ℕ := box.card
          let L : ℝ := Real.log (X : ℝ)
          let p4_set := box.filter (fun x =>
            Nat.Prime (val x) ∧
            let yZ : ℤ := N + eps * (val x : ℤ)
            1 < yZ ∧ Squarefree yZ.natAbs ∧
            (∀ p ∈ yZ.natAbs.primeFactors, (X : ℝ) ^ ((33 / 625 : ℝ)) ≤ (p : ℝ)) ∧
            yZ.natAbs.factorization.sum (fun _ k => k) ≤ 4)
          let R_pair := (box.filter (fun x =>
            Nat.Prime (val x) ∧
            let yZ : ℤ := N + eps * (val x : ℤ)
            2 ≤ yZ ∧ Nat.Prime yZ.natAbs)).card
          let G : ℝ := ∑ x ∈ box,
            let yZ : ℤ := N + eps * (val x : ℤ)
            if 0 < yZ ∧ Nat.Coprime yZ.natAbs b ∧ Squarefree yZ.natAbs then P (val x) else 0
          let B := N.natAbs * b
          let M := ρ * ((b : ℝ) / (Nat.totient b : ℝ)) * (D : ℝ)
          let E := 100 * ((b:ℝ) + L)^3
          let Z := zed X
          N.natAbs ≤ 2*X ∧
          1 / (b:ℝ) ≤ ρ ∧ ρ ≤ 1 ∧
          (X:ℝ)^((99/100:ℝ)) ≤ (D:ℝ) ∧ D ≤ X ∧
          ∃ (I : Finset ℕ) (a : ℕ → ℝ),
            (∀ n ∈ I, 1 < n ∧ n ≤ X ∧ n.Coprime B ∧ 0 ≤ a n ∧ a n ≤ L) ∧
            totErr X B I a M ≤ A * (D:ℝ) * Real.exp (-c * Real.sqrt L) + (X:ℝ)^lev * E ∧
            |G - ∑ n ∈ I.filter Squarefree, a n| ≤ E ∧
            (p4 X I).card ≤ p4_set.card ∧
            (R_pair:ℝ) ≤ 2 * Z + E + smass I a B Z 1 / Real.log Z

end
end Pc4

namespace Pc4

open Finset

noncomputable def subWeight (X : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors, max 0 (1 - Real.log p / ((6567/25000:ℝ)*Real.log X))

theorem extract {n : ℕ} {X : ℝ} (hn : 1 < n) (hX : 1 < X) (hle : (n:ℝ) ≤ X)
    (hsf : Squarefree n) (hw : subWeight X n < 119/100) :
    n.factorization.sum (fun _ k => k) ≤ 4 := by
  have hpos : 0 < Real.log X := Real.log_pos hX
  have hlog : (∑ p ∈ n.primeFactors, Real.log (p:ℝ)) ≤ Real.log X := by
    have hp (p) (hp : p ∈ n.primeFactors) : (p:ℝ) ≠ 0 := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [← Real.log_prod hp, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsf]
    exact Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) hle
  have hb : (n.primeFactors.card:ℝ) - 25000/6567 ≤ subWeight X n := by
    calc
      _ ≤ (n.primeFactors.card:ℝ) - (∑ p ∈ n.primeFactors, Real.log (p:ℝ)) /
          ((6567/25000:ℝ)*Real.log X) := by
        apply sub_le_sub_left
        rw [div_le_iff₀ (by positivity : 0 < (6567/25000:ℝ)*Real.log X)]
        linarith only [hlog]
      _ = ∑ p ∈ n.primeFactors, (1 - Real.log (p:ℝ) / ((6567/25000:ℝ)*Real.log X)) := by
        rw [sum_sub_distrib, ← sum_div, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ _ := sum_le_sum fun _ _ => le_max_right _ _
  have hc : n.primeFactors.card < 5 := by
    exact_mod_cast (show (n.primeFactors.card:ℝ) < 5 by linarith only [hb,hw])
  rw [Finsupp.sum, Nat.support_factorization]
  calc
    _ ≤ ∑ _p ∈ n.primeFactors, 1 := sum_le_sum fun p _ => hsf.natFactorization_le_one p
    _ ≤ 4 := by simpa using (show n.primeFactors.card ≤ 4 by omega)

end Pc4

namespace Pc4

open Finset Filter
open scoped Topology

noncomputable def sfC (B : ℕ) :=
  ∏' p : ℕ, (if Nat.Prime p ∧ ¬ p ∣ B then 1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)) else 1)

private def sfProd (Q : Finset ℕ) := ∏ p ∈ Q, p
private def sfSq (Q : Finset ℕ) := (sfProd Q)^2
private noncomputable def sfFac (p : ℕ) : ℝ := 1 / ((p : ℝ) * (p - 1))
private noncomputable def sfWt (Q : Finset ℕ) : ℝ := 1 / ((sfSq Q).totient:ℝ)
private noncomputable def sfSum (I : Finset ℕ) (a : ℕ → ℝ) (d : ℕ) :=
  ∑ n ∈ I.filter (fun n => d ∣ n), a n

private theorem sf_pos {Q : Finset ℕ} (hq : ∀ p ∈ Q, Nat.Prime p) : 0 < sfProd Q :=
  prod_pos (fun p hp => (hq p hp).pos)

private theorem sf_sq_coprime {p : ℕ} {Q : Finset ℕ} (hp : Nat.Prime p) (hn : p ∉ Q)
    (hq : ∀ q ∈ Q, Nat.Prime q) : Nat.Coprime (p^2) (sfSq Q) := by
  unfold sfSq sfProd
  have hc : Nat.Coprime p (∏ q ∈ Q, q) := Nat.coprime_prod_right_iff.mpr (fun q hq' =>
    (Nat.coprime_primes hp (hq q hq')).mpr (by rintro rfl; contradiction))
  exact (hc.pow_left _).pow_right _

private theorem sf_sq_dvd {Q : Finset ℕ} (hq : ∀ p ∈ Q, Nat.Prime p) (n : ℕ) :
    (∀ p ∈ Q, p^2 ∣ n) ↔ sfSq Q ∣ n := by
  induction Q using Finset.induction_on with
  | empty => simp [sfSq,sfProd]
  | @insert p Q hn ih =>
    have hq' : ∀ q ∈ Q, Nat.Prime q := fun q h => hq q (mem_insert_of_mem h)
    have hc := sf_sq_coprime (hq p (mem_insert_self ..)) hn hq'
    have he : sfSq (insert p Q) = p^2 * sfSq Q := by
      rw [sfSq,sfProd,prod_insert hn,mul_pow]; rfl
    rw [he, forall_mem_insert, ih hq']
    exact ⟨fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2,
      fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩⟩

private theorem sf_wt_prod {Q : Finset ℕ} (hq : ∀ p ∈ Q, Nat.Prime p) :
    (∏ p ∈ Q, sfFac p) = sfWt Q := by
  induction Q using Finset.induction_on with
  | empty => simp [sfWt,sfSq,sfProd]
  | @insert p Q hn ih =>
    have hq' : ∀ q ∈ Q, Nat.Prime q := fun q h => hq q (mem_insert_of_mem h)
    have hp := hq p (mem_insert_self ..)
    have hc := sf_sq_coprime hp hn hq'
    have he : sfSq (insert p Q) = p^2 * sfSq Q := by
      rw [sfSq,sfProd,prod_insert hn,mul_pow]; rfl
    rw [prod_insert hn, ih hq', sfWt, sfWt, he, Nat.totient_mul hc,
      Nat.totient_prime_pow_succ hp 1, pow_one, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub hp.one_le, Nat.cast_one, sfFac, one_div, one_div, one_div]
    simp only [mul_inv]

private theorem sf_sum_expand (I : Finset ℕ) (a : ℕ → ℝ) (T : Finset ℕ)
    (ht : ∀ p ∈ T, Nat.Prime p)
    (hT : ∀ n ∈ I, ∀ p : ℕ, Nat.Prime p → p^2 ∣ n → p ∈ T) :
    (∑ n ∈ I.filter Squarefree, a n) =
    ∑ Q ∈ T.powerset, (-1:ℝ)^Q.card * sfSum I a (sfSq Q) := by
  let f (n p : ℕ) : ℝ := if p^2 ∣ n then -1 else 0
  have h (n) (hn : n ∈ I) :
      (if Squarefree n then a n else 0) = (∏ p ∈ T, (1+f n p))*a n := by
    by_cases hs : Squarefree n
    · have h1 : (∏ p ∈ T, (1+f n p)) = 1 := by
        refine prod_eq_one (fun p hp => ?_)
        have hnd : ¬ p^2 ∣ n := by
          rw [sq]
          exact Nat.squarefree_iff_prime_squarefree.mp hs p (ht p hp)
        simp [f,hnd]
      rw [h1,one_mul,ite_eq_left hs]
    · obtain ⟨p,hp,hd⟩ : ∃ p : ℕ, Nat.Prime p ∧ p^2 ∣ n := by
        simp only [Nat.squarefree_iff_prime_squarefree, not_forall, not_not] at hs
        obtain ⟨p,hp,hd⟩ := hs
        exact ⟨p,hp,by rwa [sq]⟩
      have h0 : (∏ p ∈ T, (1+f n p)) = 0 :=
        prod_eq_zero (hT n hn p hp hd) (by simp [f,hd])
      rw [h0,zero_mul,ite_eq_right hs]
  rw [sum_filter, sum_congr rfl h]
  simp_rw [prod_one_add, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun Q hQ => ?_
  have hq : ∀ p ∈ Q, Nat.Prime p := fun p hp => ht p (mem_powerset.mp hQ hp)
  rw [sfSum, sum_filter, mul_sum]
  apply sum_congr rfl
  intro n _
  simp only [f, prod_ite_zero, sf_sq_dvd hq n, prod_const]
  split <;> simp

private theorem sf_main_expand (T : Finset ℕ) (ht : ∀ p ∈ T, Nat.Prime p) (M : ℝ) :
    (∏ p ∈ T, (1-sfFac p))*M = ∑ Q ∈ T.powerset, (-1:ℝ)^Q.card * (M*sfWt Q) := by
  simp only [sub_eq_add_neg, prod_one_add, sum_mul]
  refine sum_congr rfl fun Q hQ => ?_
  rw [prod_neg, sf_wt_prod (fun p hp => ht p (mem_powerset.mp hQ hp))]
  ring


private noncomputable def sfCost (p : ℕ) := 2 * (1 / (p:ℝ) ^ (3/2:ℝ))

private theorem sf_cost_sum : Summable sfCost :=
  (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ)<3/2)).mul_left 2

private theorem sf_cost_nonneg (p : ℕ) : 0 ≤ sfCost p := by unfold sfCost; positivity

private theorem sf_cost {p : ℕ} (hp : Nat.Prime p) :
    0 ≤ sfFac p ∧ sfFac p ≤ Real.sqrt p * sfFac p ∧
      Real.sqrt p * sfFac p ≤ sfCost p := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have ha : (0:ℝ) < p := by linarith
  have hb : (0:ℝ) < p-1 := by linarith
  have h0 : 0 ≤ sfFac p := by unfold sfFac; positivity
  refine ⟨h0,le_mul_of_one_le_left h0 (Real.le_sqrt_of_sq_le (by linarith)),?_⟩
  have hs : (p:ℝ)^(3/2:ℝ) = (p:ℝ)*Real.sqrt p := by
    rw [show (3/2:ℝ) = 1+1/2 by norm_num, Real.rpow_add ha, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [sfFac,sfCost,hs,mul_one_div,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [← mul_assoc, mul_comm (Real.sqrt p), mul_assoc, ← sq, Real.sq_sqrt ha.le]
  nlinarith

private theorem sf_limit (B : ℕ) :
    Tendsto (fun R : ℕ => ∏ p ∈ (range R).filter (fun p => Nat.Prime p ∧ ¬p ∣ B),
      (1-sfFac p)) atTop (𝓝 (sfC B)) := by
  let f (p : ℕ) := if Nat.Prime p ∧ ¬ p ∣ B then sfFac p else 0
  have hf (p : ℕ) : 0 ≤ f p ∧ f p ≤ sfCost p := by
    unfold f
    split
    next h => exact ⟨(sf_cost h.1).1,(sf_cost h.1).2.1.trans (sf_cost h.1).2.2⟩
    next => exact ⟨le_rfl,sf_cost_nonneg p⟩
  have hsum : Summable f :=
    Summable.of_nonneg_of_le (fun p => (hf p).1) (fun p => (hf p).2) sf_cost_sum
  let g (p : ℕ) := if Nat.Prime p ∧ ¬ p ∣ B then 1-sfFac p else 1
  have hg : Multipliable g := by
    refine (Real.multipliable_one_add_of_summable hsum.neg).congr (fun p => ?_)
    unfold g f
    split <;> simp [sub_eq_add_neg]
  refine (hg.hasProd.tendsto_prod_nat).congr fun R => ?_
  rw [prod_filter]

private theorem sf_weighted (T : Finset ℕ) (ht : ∀ p ∈ T, Nat.Prime p) :
    (∑ Q ∈ T.powerset, Real.sqrt (sfProd Q) * sfWt Q) ≤ Real.exp (∑' p, sfCost p) := by
  calc
    _ = ∏ p ∈ T, (1 + Real.sqrt p * sfFac p) := by
      rw [prod_one_add]
      refine sum_congr rfl fun Q hQ => ?_
      rw [prod_mul_distrib, sf_wt_prod (fun p hp => ht p (mem_powerset.mp hQ hp)),
        sfProd,Nat.cast_prod, Real.sqrt_prod Q (fun _ _ => Nat.cast_nonneg _)]
    _ ≤ ∏ p ∈ T, Real.exp (sfCost p) := by
      apply prod_le_prod₀
      · intro p hp
        exact add_nonneg zero_le_one (mul_nonneg (Real.sqrt_nonneg _) (sf_cost (ht p hp)).1)
      intro p hp
      linarith only [(sf_cost (ht p hp)).2.2,Real.add_one_le_exp (sfCost p)]
    _ ≤ _ := by
      rw [← Real.exp_sum,Real.exp_le_exp]
      exact sf_cost_sum.sum_le_tsum T fun p _ => sf_cost_nonneg p


private theorem sf_multiple_bound {I : Finset ℕ} {X B : ℕ} {a : ℕ → ℝ}
    (hx : 2 ≤ X) (hi : ∀ n ∈ I, 0 < n ∧ n ≤ X ∧ n.Coprime B ∧ 0 ≤ a n ∧ a n ≤ Real.log X)
    {d : ℕ} (hd : 0 < d) :
    0 ≤ sfSum I a d ∧ sfSum I a d ≤ ((X:ℝ)*Real.log X) * (1/(d.totient:ℝ)) := by
  have h1 : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hl := Real.log_nonneg h1
  have hg : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  let U := I.filter (fun n => d ∣ n)
  have hc : U.card ≤ X/d := by
    have h : U.card ≤ (Icc 1 (X/d)).card := by
      apply card_le_card_of_injOn (fun n => n/d)
      · intro n hn
        obtain ⟨hn',hdn⟩ := mem_filter.mp hn
        exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (hi n hn').1 hdn) hd,
          Nat.div_le_div_right (hi n hn').2.1⟩
      intro n hn m hm he
      exact (Nat.div_mul_cancel (mem_filter.mp hn).2).symm.trans
        ((congrArg (· * d) he).trans (Nat.div_mul_cancel (mem_filter.mp hm).2))
    simpa using h
  have hc' : (U.card:ℝ) ≤ (X:ℝ)/d.totient := by
    apply (le_div_iff₀ hg).mpr
    exact_mod_cast (Nat.mul_le_mul hc (Nat.totient_le d)).trans (Nat.div_mul_le_self X d)
  refine ⟨sum_nonneg (fun n hn => (hi n (mem_filter.mp hn).1).2.2.2.1), ?_⟩
  calc
    _ ≤ ∑ _n ∈ U, Real.log X :=
      sum_le_sum (fun n hn => (hi n (mem_filter.mp hn).1).2.2.2.2)
    _ ≤ ((X:ℝ)/d.totient)*Real.log X := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc' hl
    _ = _ := by ring

private theorem sf_far {I : Finset ℕ} {X B : ℕ} {a : ℕ → ℝ} {M : ℝ}
    (hx : 2 ≤ X) (hm : 0 ≤ M) (hm' : M ≤ (X:ℝ)^(101/100:ℝ))
    (hi : ∀ n ∈ I, 0 < n ∧ n ≤ X ∧ n.Coprime B ∧ 0 ≤ a n ∧ a n ≤ Real.log X)
    {Q : Finset ℕ} (hq : ∀ p ∈ Q, Nat.Prime p) (hd : (X:ℝ)^(1/10:ℝ) < sfProd Q) :
    |sfSum I a (sfSq Q) - M * sfWt Q| ≤
      35 * (X:ℝ)^(98/100:ℝ) * (Real.sqrt (sfProd Q) * sfWt Q) := by
  have h1 : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have h0 := zero_lt_one.trans_le h1
  have hsq : 0 < sfSq Q := pow_pos (sf_pos hq) _
  have hq' : 0 ≤ sfWt Q := by unfold sfWt; positivity
  obtain ⟨ha,hb⟩ := sf_multiple_bound hx hi hsq
  have hl : (X:ℝ)*Real.log X ≤ 34*(X:ℝ)^(103/100:ℝ) := by
    rw [show (103/100:ℝ) = 1 + 3/100 by norm_num, Real.rpow_add h0, Real.rpow_one]
    have hr := Real.log_le_rpow_div h0.le (show (0:ℝ) < 3/100 by norm_num)
    have hp := Real.rpow_nonneg h0.le (3/100:ℝ)
    linarith only [mul_le_mul_of_nonneg_left hr h0.le,mul_nonneg h0.le hp]
  have hM : M ≤ (X:ℝ)^(103/100:ℝ) :=
    hm'.trans (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))
  have hr : (X:ℝ)^(1/20:ℝ) ≤ Real.sqrt (sfProd Q) := by
    apply Real.le_sqrt_of_sq_le
    rw [← Real.rpow_mul_natCast h0.le, show (1/20:ℝ)*(2:ℕ) = 1/10 by norm_num]
    exact hd.le
  calc
    _ ≤ ((X:ℝ)*Real.log X+M)*sfWt Q := by
      rw [add_mul]
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg ha,abs_of_nonneg (mul_nonneg hm hq')]
        exact add_le_add_left hb _)
    _ ≤ 35*(X:ℝ)^(103/100:ℝ)*sfWt Q :=
      mul_le_mul_of_nonneg_right (by linarith only [hl,hM]) hq'
    _ = 35 * (X:ℝ)^(98/100:ℝ) * ((X:ℝ)^(1/20:ℝ)*sfWt Q) := by
      rw [show (103/100:ℝ) = 98/100 + 1/20 by norm_num, Real.rpow_add h0]
      ring
    _ ≤ _ := by gcongr


private noncomputable def sfRange (X B : ℕ) :=
  (Icc 1 ⌊(X:ℝ) ^ (33/125:ℝ)⌋₊).filter (fun d => d.Coprime B)

private theorem sf_near {T : Finset ℕ} {X B : ℕ} (hx : 2 ≤ X)
    (ht : ∀ p ∈ T, Nat.Prime p ∧ ¬ p ∣ B) (I : Finset ℕ) (a : ℕ → ℝ) (M : ℝ) :
    (∑ Q ∈ T.powerset.filter (fun Q => (sfProd Q:ℝ) ≤ (X:ℝ)^(1/10:ℝ)),
      |sfSum I a (sfSq Q) - M * sfWt Q|) ≤
    ∑ d ∈ sfRange X B, |sfSum I a d - M/(d.totient:ℝ)| := by
  let U := T.powerset.filter (fun Q => (sfProd Q:ℝ) ≤ (X:ℝ)^(1/10:ℝ))
  have hp (Q : Finset ℕ) (hQ : Q ∈ U) : ∀ p ∈ Q, Nat.Prime p := fun p h =>
    (ht p (mem_powerset.mp (mem_filter.mp hQ).1 h)).1
  have hinj : Set.InjOn sfSq U := by
    intro Q hQ R hR he
    have he' : sfProd Q = sfProd R := Nat.pow_left_injective (by decide : 2 ≠ 0) he
    exact (Nat.primeFactors_prod (hp Q hQ)).symm.trans
      ((congrArg Nat.primeFactors he').trans (Nat.primeFactors_prod (hp R hR)))
  refine sum_le_sum_of_injOn sfSq hinj ?_ ?_ ?_
  · apply image_subset_iff.mpr
    intro Q hQ
    have hq := hp Q hQ
    have h0 := sf_pos hq
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨pow_pos h0 _,?_⟩,?_⟩
    · have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
      apply Nat.le_floor
      rw [sfSq,Nat.cast_pow]
      apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (mem_filter.mp hQ).2 2).trans
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X)]
      exact Real.rpow_le_rpow_of_exponent_le hx' (by norm_num)
    · have hc : Nat.Coprime (sfProd Q) B := Nat.coprime_prod_left_iff.mpr fun p h =>
        (hq p h).coprime_iff_not_dvd.mpr (ht p (mem_powerset.mp (mem_filter.mp hQ).1 h)).2
      exact hc.pow_left 2
  · intro Q _
    rw [sfWt,mul_one_div]
  · exact fun _ _ _ => abs_nonneg _

private theorem sf_fin {I : Finset ℕ} {X B : ℕ} {a : ℕ → ℝ} {M : ℝ}
    (hx : 2 ≤ X) (hm : 0 ≤ M) (hm' : M ≤ (X:ℝ)^(101/100:ℝ))
    (hi : ∀ n ∈ I, 0 < n ∧ n ≤ X ∧ n.Coprime B ∧ 0 ≤ a n ∧ a n ≤ Real.log X)
    (T : Finset ℕ) (ht : ∀ p ∈ T, Nat.Prime p ∧ ¬ p ∣ B)
    (hT : ∀ n ∈ I, ∀ p : ℕ, Nat.Prime p → p^2 ∣ n → p ∈ T) :
    |(∑ n ∈ I.filter Squarefree, a n) - (∏ p ∈ T, (1-sfFac p))*M| ≤
      (∑ d ∈ sfRange X B, |sfSum I a d - M/(d.totient:ℝ)|)
      + (35 * Real.exp (∑' p, sfCost p)) * (X:ℝ)^(98/100:ℝ) := by
  have ht' : ∀ p ∈ T, Nat.Prime p := fun p h => (ht p h).1
  rw [sf_sum_expand I a T ht' hT, sf_main_expand T ht' M, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  simp only [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [← sum_filter_add_sum_filter_not _ (fun Q => (sfProd Q:ℝ) ≤ (X:ℝ)^(1/10:ℝ))]
  refine add_le_add (sf_near hx ht I a M) ?_
  let L := T.powerset.filter (fun Q => ¬ (sfProd Q:ℝ) ≤ (X:ℝ)^(1/10:ℝ))
  have hw : (∑ Q ∈ L, Real.sqrt (sfProd Q)*sfWt Q) ≤ Real.exp (∑' p, sfCost p) := by
    apply le_trans _ (sf_weighted T ht')
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by unfold sfWt; positivity)
  calc
    _ ≤ ∑ Q ∈ L, 35*(X:ℝ)^(98/100:ℝ) * (Real.sqrt (sfProd Q)*sfWt Q) := by
      refine sum_le_sum fun Q hQ => sf_far hx hm hm' hi ?_ (lt_of_not_ge (mem_filter.mp hQ).2)
      exact fun p hp => ht' p (mem_powerset.mp (mem_filter.mp hQ).1 hp)
    _ ≤ 35*(X:ℝ)^(98/100:ℝ) * Real.exp (∑' p, sfCost p) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by ring

theorem sf_est : ∃ K : ℝ, 0 < K ∧ ∀ (X B : ℕ) (I : Finset ℕ) (a : ℕ → ℝ) (M : ℝ),
    2 ≤ X → 0 ≤ M → M ≤ (X:ℝ)^(101/100:ℝ) →
    (∀ n ∈ I, 0 < n ∧ n ≤ X ∧ n.Coprime B ∧ 0 ≤ a n ∧ a n ≤ Real.log X) →
    |(∑ n ∈ I.filter Squarefree, a n) - sfC B * M| ≤
      (∑ d ∈ (Icc 1 ⌊(X:ℝ) ^ (33/125:ℝ)⌋₊).filter (fun d => d.Coprime B),
        |(∑ n ∈ I.filter (fun n => d ∣ n), a n) - M/(d.totient:ℝ)|)
      + K * (X:ℝ)^(98/100:ℝ) := by
  refine ⟨35 * Real.exp (∑' p, sfCost p), by positivity, ?_⟩
  intro X B I a M hx hm hm' hi
  apply le_of_tendsto (tendsto_const_nhds.sub ((sf_limit B).mul_const M)).abs
  filter_upwards [eventually_gt_atTop X] with R hr
  refine sf_fin hx hm hm' hi ((range R).filter (fun p => Nat.Prime p ∧ ¬ p ∣ B))
    (fun p hp => (mem_filter.mp hp).2) ?_
  intro n hn p hp hd
  have hpn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd
  obtain ⟨hn0,hnX,hc,_⟩ := hi n hn
  refine mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd hn0 hpn).trans_lt (hnX.trans_lt hr)),hp,?_⟩
  exact hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_left hpn)

end Pc4

namespace Pc4
open Finset Filter

def MainResult (b : ℕ) (A c : ℝ) : Prop :=
  ∃ cb Cb : ℝ, 0 < cb ∧ 0 < Cb ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (N D P R : ℕ) (ρ G : ℝ), 0 < N → Even N →
      let B := N*b
      let L := Real.log X
      let M := ρ * ((b : ℝ) / (Nat.totient b : ℝ)) * (D : ℝ)
      let E := 100 * ((b:ℝ) + L)^3
      let Z := zed X
      N ≤ 2*X → 1 / (b:ℝ) ≤ ρ → ρ ≤ 1 →
      (X:ℝ)^(99/100:ℝ) ≤ (D:ℝ) → D ≤ X →
      ∀ (I : Finset ℕ) (a : ℕ → ℝ),
        (∀ n ∈ I, 1 < n ∧ n ≤ X ∧ n.Coprime B ∧ 0 ≤ a n ∧ a n ≤ L) →
        totErr X B I a M ≤ A * (D:ℝ) * Real.exp (-c * Real.sqrt L) + (X:ℝ)^lev * E →
        |G - ∑ n ∈ I.filter Squarefree, a n| ≤ E →
        (p4 X I).card ≤ P →
        (R:ℝ) ≤ 2 * Z + E + smass I a B Z 1 / Real.log Z →
        cb * sing N * (D:ℝ) / L^2 ≤ (P:ℝ) ∧
        (R:ℝ) ≤ Cb * sing N * (D:ℝ) / L^2 ∧
        |(D:ℝ)⁻¹ * G - ρ * ((b:ℝ)/(Nat.totient b:ℝ)) * sfC B| ≤
          Cb * Real.exp (-cb * Real.sqrt L)

end Pc4

namespace Pc4
open Set intervalIntegral
open MeasureTheory (volume)

noncomputable def major (t : ℝ) : ℝ :=
  (1 - t / (6567/25000:ℝ)) / (1 - t / (33/125:ℝ)) *
    (1 + (max 0 (2 - 5 * (t / (33/125:ℝ))))^2 / 4)

theorem major_cont : ContinuousOn major (Set.Icc (33/625) (6567/25000)) := by
  have h : ∀ t ∈ Set.Icc (33/625:ℝ) (6567/25000), 1 - t/(33/125:ℝ) ≠ 0 := by
    intro t ht
    linarith [ht.2]
  have hc (x : ℝ) : Continuous (fun t : ℝ => 1 - t/x) :=
    continuous_const.sub (continuous_id.div_const _)
  have hk : Continuous (fun t : ℝ => 2 - 5 * (t / (33/125:ℝ))) :=
    continuous_const.sub (continuous_const.mul (continuous_id.div_const _))
  have hl : Continuous (fun t : ℝ => 1 + (max 0 (2 - 5 * (t / (33/125:ℝ))))^2 / 4) :=
    continuous_const.add (((continuous_const.max hk).pow 2).div_const _)
  exact ((hc _).continuousOn.div (hc _).continuousOn h).mul hl.continuousOn

private theorem rich_integrable {a b : ℝ} (ha : 33/625 ≤ a) (hb : b ≤ 6567/25000)
    (hab : a ≤ b) : IntervalIntegrable (fun t => (1/t)*major t) volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  apply ContinuousOn.mul _ (major_cont.mono (Icc_subset_Icc ha hb))
  exact continuousOn_const.div continuousOn_id (fun _ ht => by linarith [ht.1])

private theorem rich_left_pt (t : ℝ) (ht : t ∈ Set.Icc (33/625:ℝ) (66/625)) :
    (1/t)*major t ≤
      2*(1/t) - 5/(33/125:ℝ) + (25/(4*(33/125:ℝ)^2))*t := by
  have ht0 : 0 < t := by linarith [ht.1]
  have hp : 0 < 1 - t/(33/125:ℝ) := by linarith [ht.2]
  have hq : (1 - t/(6567/25000:ℝ))/(1 - t/(33/125:ℝ)) ≤ 1 :=
    (div_le_one hp).mpr (by linarith)
  have hmax : 0 ≤ 2 - 5*(t/(33/125:ℝ)) := by linarith [ht.2]
  rw [major,max_eq_right hmax]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hq (by positivity)) (by positivity : 0 ≤ 1/t)).trans_eq ?_
  field_simp
  ring

private theorem rich_left : (∫ t in (33/625:ℝ)..(66/625), (1/t)*major t) ≤
    2*Real.log 2 - 5/8 := by
  have h : (33/625:ℝ) ≤ 66/625 := by norm_num
  have ha : IntervalIntegrable (fun t : ℝ => 1/t) volume (33/625) (66/625) := by
    apply ContinuousOn.intervalIntegrable_of_Icc h
    exact continuousOn_const.div continuousOn_id (fun _ ht => by linarith [ht.1])
  have hc : IntervalIntegrable (fun _ : ℝ => 5/(33/125:ℝ)) volume (33/625) (66/625) :=
    intervalIntegrable_const
  have hb : IntervalIntegrable (fun t : ℝ => (25/(4*(33/125:ℝ)^2))*t)
      volume (33/625) (66/625) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hu := ha.const_mul 2
  refine (integral_mono_on h (rich_integrable le_rfl (by norm_num) h)
    ((hu.sub hc).add hb) rich_left_pt).trans_eq ?_
  rw [integral_add (hu.sub hc) hb,integral_sub hu hc,integral_const_mul,integral_const,
    integral_const_mul,integral_id,integral_one_div_of_pos (by norm_num) (by norm_num),
    smul_eq_mul]
  norm_num
  ring

private theorem rich_right_pt (t : ℝ) (ht : t ∈ Set.Icc (66/625:ℝ) (6567/25000)) :
    (1/t)*major t = 1/t - (1/199:ℝ)*(1/(33/125-t)) := by
  have ht0 : 0 < t := by linarith [ht.1]
  have hp : (33:ℝ)-t*125 ≠ 0 := by linarith [ht.2]
  rw [major,max_eq_left (by linarith [ht.1] : 2-5*(t/(33/125:ℝ)) ≤ 0),
    show 1-t/(33/125:ℝ) = (33-t*125)/33 by ring,
    show (33/125:ℝ)-t = (33-t*125)/125 by ring]
  field_simp [hp]
  ring

private theorem rich_right :
    (∫ t in (66/625:ℝ)..(6567/25000), (1/t)*major t) =
      Real.log (199/80) - (1/199:ℝ)*Real.log 120 := by
  have h : (66/625:ℝ) ≤ 6567/25000 := by norm_num
  have ha : IntervalIntegrable (fun t : ℝ => 1/t) volume (66/625) (6567/25000) := by
    apply ContinuousOn.intervalIntegrable_of_Icc h
    exact continuousOn_const.div continuousOn_id (fun _ ht => by linarith [ht.1])
  have hb : IntervalIntegrable (fun t : ℝ => 1/(33/125-t)) volume (66/625) (6567/25000) := by
    apply ContinuousOn.intervalIntegrable_of_Icc h
    have hw : Continuous (fun t : ℝ => (33/125:ℝ) - t) := continuous_const.sub continuous_id
    exact continuousOn_const.div hw.continuousOn (fun t ht => by
      change (33/125:ℝ) - t ≠ 0
      linarith [ht.2])
  calc
    _ = ∫ t in (66/625:ℝ)..(6567/25000), (1/t - (1/199:ℝ)*(1/(33/125-t))) := by
      apply integral_congr
      rw [uIcc_of_le h]
      exact rich_right_pt
    _ = _ := by
      rw [integral_sub ha (hb.const_mul _),integral_one_div_of_pos (by norm_num) (by norm_num),
        integral_const_mul,integral_comp_sub_left (fun t : ℝ => 1/t) (33/125),
        integral_one_div_of_pos (by norm_num) (by norm_num)]
      norm_num

theorem major_integral :
    (∫ t in (33/625:ℝ)..(6567/25000:ℝ), (1/t)*major t) ≤ 1.649 := by
  rw [← integral_add_adjacent_intervals
    (rich_integrable (a:=33/625) (b:=66/625) le_rfl (by norm_num) (by norm_num))
    (rich_integrable (b:=6567/25000) (by norm_num) le_rfl (by norm_num)),rich_right]
  have hu : Real.log (199/80) ≤ Real.log 5 - Real.log 2 - 1/200 := by
    rw [show (199/80:ℝ) = (5/2)*(199/200) by norm_num,
      Real.log_mul (by norm_num) (by norm_num),Real.log_div (by norm_num) (by norm_num)]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0 < (199/200:ℝ))]
  have hl : Real.log 120 = 3*Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (120:ℝ) = 2^3*3*5 by norm_num,Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  linarith only [rich_left,hu,hl,Real.log_two_lt_d9,Real.log_three_gt_d9,Real.log_five_lt_d9,
    Real.log_five_gt_d9,Real.log_two_gt_d9]

end Pc4

namespace Pc4
open MeasureTheory

private theorem buch_inv_int {a s : ℝ} (ha : 2 ≤ a) (hs : a ≤ s) :
    IntervalIntegrable (fun t : ℝ => 1 / (t-1)) volume a s :=
  (continuousOn_const.div (continuousOn_id.sub continuousOn_const)
    (fun x hx => by change x - 1 ≠ 0; linarith [hx.1])).intervalIntegrable_of_Icc hs

private theorem buch_inv {a s : ℝ} (ha : 2 ≤ a) (hs : a ≤ s) :
    (∫ t in a..s, 1 / (t-1)) = Real.log (s-1) - Real.log (a-1) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => Real.log (x-1)) _ (buch_inv_int ha hs)
  intro t ht
  rw [Set.uIcc_of_le hs] at ht
  simpa using ((hasDerivAt_id t).sub_const 1).log (by linarith [ht.1] : t - 1 ≠ 0)

private theorem buch_int {F : ℝ → ℝ} (hc : ContinuousOn F (Set.Ioi 0))
    {a s : ℝ} (ha : 2 ≤ a) (hs : a ≤ s) :
    IntervalIntegrable (fun t : ℝ => F (t-1)/(t-1)) volume a s := by
  have ht : ContinuousOn (fun t : ℝ => t - 1) (Set.Icc a s) := by fun_prop
  have hu : Set.MapsTo (fun t : ℝ => t-1) (Set.Icc a s) (Set.Ioi 0) :=
    fun t h => show 0 < t-1 by linarith [h.1]
  exact ((hc.comp ht hu).div ht (fun t h => (show 0 < t-1 from hu h).ne')).intervalIntegrable_of_Icc hs

private theorem buch_lin (s a : ℝ) :
    (∫ t in (3:ℝ)..s, a*(t-3)) = a*(s-3)^2/2 := by
  have hd (x : ℝ) (_ : x ∈ Set.uIcc 3 s) :
      HasDerivAt (fun t : ℝ => a*(t-3)^2/2) (a*(x-3)) x := by
    convert! ((((hasDerivAt_id' x).sub_const 3).pow 2).const_mul a).div_const 2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((show Continuous (fun t : ℝ => a*(t-3)) by fun_prop).intervalIntegrable _ _)]
  norm_num

private theorem buch_quad (s : ℝ) :
    (∫ t in (4:ℝ)..s, (t-4)^2/36) = (s-4)^3/108 := by
  have hd (x : ℝ) (_ : x ∈ Set.uIcc 4 s) :
      HasDerivAt (fun t : ℝ => (t-4)^3/108) ((x-4)^2/36) x := by
    convert! (((hasDerivAt_id' x).sub_const 4).pow 3).div_const 108 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((show Continuous (fun t : ℝ => (t-4)^2/36) by fun_prop).intervalIntegrable _ _)]
  norm_num

private theorem buch_log {x : ℝ} (hx : 3 ≤ x) (hx' : x ≤ 4) :
    (2/3)*(x-3) ≤ Real.log (x-2) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (by norm_num : (1:ℝ) ∈ Set.Ioi 0) (by norm_num : (2:ℝ) ∈ Set.Ioi 0)
    (by linarith : 0 ≤ 4-x) (by linarith : 0 ≤ x-3) (by ring)
  simp only [smul_eq_mul,Real.log_one,mul_zero,zero_add,
    show (4-x)*1+(x-3)*2=x-2 by ring] at h
  refine le_trans ?_ h
  rw [mul_comm (x-3)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.log_two_gt_d9]) (by linarith)

private theorem buch_log_end : (1.386:ℝ) ≤ Real.log (4.9999-1) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2^2/(4.9999-1))
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_pow,Nat.cast_ofNat] at h
  linarith [Real.log_two_gt_d9]

section
variable (F f : ℝ → ℝ)
    (hF3 : ∀ {s : ℝ}, 0 < s → s ≤ 3 → F s = 1)
    (hf2 : ∀ {s : ℝ}, s ≤ 2 → f s = 0)
    (hFI : ∀ {a s : ℝ}, 2 ≤ a → a ≤ s →
      F s - F a = ∫ t in a..s, f (t-1)/(t-1))
    (hfI : ∀ {a s : ℝ}, 2 ≤ a → a ≤ s →
      f s - f a = ∫ t in a..s, F (t-1)/(t-1))
    (hFc : ContinuousOn F (Set.Ioi 0))
    (hfc : ContinuousOn f (Set.Ioi 0))

include hF3 hf2 hfI in
private theorem buch_first {s : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 4) :
    f s = Real.log (s-1) := by
  have hi := hfI le_rfl hs
  have he : (∫ t in (2:ℝ)..s, F (t-1)/(t-1)) = ∫ t in (2:ℝ)..s, 1/(t-1) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hs] at hx
    rw [hF3 (by linarith [hx.1]) (by linarith [hx.2])]
  rw [hf2 le_rfl,sub_zero,he,buch_inv le_rfl hs] at hi
  rw [show (2:ℝ)-1=1 by norm_num,Real.log_one,sub_zero] at hi
  exact hi

include hF3 hf2 hFI hfI hfc in
private theorem buch_F_band {s : ℝ} (hs : 3 ≤ s) (hs' : s ≤ 4) :
    1+(s-3)^2/9 ≤ F s ∧ F s ≤ 1+(s-3)^2/4 := by
  have hi := hFI (by norm_num) hs
  rw [hF3 (by norm_num) le_rfl] at hi
  have hint := buch_int hfc (by norm_num) hs
  have hp (x : ℝ) (hx : x ∈ Set.Icc 3 s) :
      (2/9)*(x-3) ≤ f (x-1)/(x-1) ∧ f (x-1)/(x-1) ≤ (1/2)*(x-3) := by
    have hx' := hx.2.trans hs'
    have hx0 := hx.1
    have hp : 0 < x-1 := by linarith
    rw [buch_first F f hF3 hf2 hfI (by linarith) (by linarith),
      show x-1-1=x-2 by ring,le_div_iff₀ hp,div_le_iff₀ hp]
    constructor
    · nlinarith [buch_log hx0 hx']
    · nlinarith [Real.log_le_sub_one_of_pos (by linarith : 0 < x-2)]
  have ht (a : ℝ) := (show Continuous (fun x : ℝ => a*(x-3)) by fun_prop).intervalIntegrable 3 s
    (μ:=volume)
  have h1 := intervalIntegral.integral_mono_on hs (ht (2/9)) hint (fun x hx => (hp x hx).1)
  have h2 := intervalIntegral.integral_mono_on hs hint (ht (1/2)) (fun x hx => (hp x hx).2)
  rw [buch_lin] at h1 h2
  constructor <;> linarith

include hF3 hf2 hFI hfI hFc hfc in
theorem uf_low : 1.395 ≤ f 4.9999 := by
  have hs : (4:ℝ) ≤ 4.9999 := by norm_num
  have hint := buch_int hFc (by norm_num) hs
  have hv := buch_inv_int (by norm_num) hs
  have hw := (show Continuous (fun x : ℝ => (x-4)^2/36) by fun_prop).intervalIntegrable 4 4.9999
    (μ:=volume)
  have he : (∫ t in (4:ℝ)..4.9999, 1/(t-1)+(t-4)^2/36) ≤
      ∫ t in (4:ℝ)..4.9999, F (t-1)/(t-1) := by
    refine intervalIntegral.integral_mono_on hs (hv.add hw) hint ?_
    intro x hx
    have hx' : x-1 ≤ 4 := by linarith [hx.2]
    have hp := (buch_F_band F f hF3 hf2 hFI hfI hfc (by linarith [hx.1]) hx').1
    rw [show x-1-3=x-4 by ring] at hp
    have hxp : 0 < x-1 := by linarith [hx.1]
    rw [le_div_iff₀ hxp,add_mul,div_mul_cancel₀ _ hxp.ne']
    linarith only [hp,mul_le_mul_of_nonneg_left hx' (show 0 ≤ (x-4)^2/36 by positivity)]
  rw [intervalIntegral.integral_add hv hw,buch_inv (by norm_num) hs,buch_quad,
    ← hfI (by norm_num) hs,buch_first F f hF3 hf2 hfI (by norm_num) le_rfl] at he
  linarith only [he,buch_log_end]

include hF3 hf2 hFI hfI hfc in
theorem uF_high (s : ℝ) (hs : 0 < s) (hs4 : s ≤ 4) :
    F s ≤ 1 + (max 0 (s-3))^2/4 := by
  rcases le_total s 3 with h|h
  · rw [hF3 hs h]
    exact le_add_of_nonneg_right (by positivity)
  rw [max_eq_right (sub_nonneg.mpr h)]
  exact (buch_F_band F f hF3 hf2 hFI hfI hfc h hs4).2

end
end Pc4

namespace Pc4
open Real Finset
noncomputable section
def AA : ℝ := 2 * exp eulerMascheroniConstant
def slope (t : ℝ) : ℝ := (lev' - t) / z0
def wid (t : ℝ) : ℝ := min z0 (lev' - t)
def shape (s : ℝ) : ℝ := 1 + (max 0 (s-3))^2 / 4

theorem AA_ge : 1 ≤ AA := by
  have h := Real.one_le_exp (show (0:ℝ) ≤ eulerMascheroniConstant by
    linarith [Real.one_half_lt_eulerMascheroniConstant])
  unfold AA
  linarith
theorem AA_pos : 0 < AA := zero_lt_one.trans_le AA_ge

theorem slope_bds {t : ℝ} (hl : z0 ≤ t) (hu : t ≤ topP) :
    0 < slope t ∧ slope t ≤ 4 ∧
    4.998 * (1 - t / lev) ≤ slope t ∧ slope t - 3 ≤ 2 - 5 * (t / lev) := by
  unfold slope lev' at *
  unfold topP lev z0 at *
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem wid_lem {t : ℝ} (hu : t ≤ topP) :
    0.001 ≤ wid t ∧ wid t ≤ z0 ∧ wid t ≤ lev'-t ∧
    (lev'-t) / wid t = max 1 (slope t) ∧
    z0 / wid t = max 1 (slope t) / slope t := by
  have hz : 0 < z0 := by unfold z0; norm_num
  have hd : 0 < lev'-t := by unfold lev' z0; unfold topP at hu; linarith
  have hs : 0 < slope t := div_pos hd hz
  refine ⟨le_min ?_ ?_, min_le_left _ _,min_le_right _ _,?_⟩
  · unfold z0; norm_num
  · unfold lev' z0; unfold topP at hu; linarith
  rcases le_total z0 (lev'-t) with h|h
  · rw [wid, min_eq_left h, max_eq_right (show 1 ≤ slope t from (one_le_div hz).mpr h),
        div_self hz.ne', div_self hs.ne']
    exact ⟨rfl,rfl⟩
  · rw [wid, min_eq_right h, max_eq_left (show slope t ≤ 1 from (div_le_one hz).mpr h),
        div_self hd.ne',slope,one_div,inv_div]
    exact ⟨rfl,rfl⟩

set_option maxHeartbeats 800000 in
theorem numeric_upper {t F : ℝ} (hl : z0 ≤ t) (hu : t < topP)
    (hF : F ≤ shape (max 1 (slope t))) :
    (1-t/topP) * ((AA * F / (max 1 (slope t)) + 0.00001) *
      (1.00001 * (z0 / wid t))) ≤ 0.2002 * AA * major t := by
  obtain ⟨hpos,hup,hlo,hdiff⟩ := slope_bds hl hu.le
  have h1 : 0 < 1-t/lev := by unfold topP at hu; unfold lev; linarith
  have h2 : 0 < 1-t/topP := by unfold topP at *; linarith
  set s := max 1 (slope t)
  have hs : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h4 : s ≤ 4 := max_le (by norm_num) hup
  set f := 1 + (max 0 (2 - 5 * (t / lev)))^2 / 4
  have hf : 1 ≤ f := by unfold f; linarith [sq_nonneg (max 0 (2 - 5 * (t / lev)))]
  have hf1 : F ≤ f := by
    refine hF.trans ?_
    unfold shape f
    have h : max 0 (max 1 (slope t) - 3) ≤ max 0 (2 - 5 * (t / lev)) := by
      refine max_le (le_max_left _ _) (sub_le_iff_le_add.mpr (max_le ?_ ?_))
      · linarith [le_max_left (0:ℝ) (2 - 5 * (t / lev))]
      linarith [le_max_right (0:ℝ) (2 - 5 * (t / lev))]
    gcongr
  have ha := AA_ge
  have hc : AA * F + 0.00001 * s ≤ 1.00004 * AA * f := by
    linarith only [mul_le_mul_of_nonneg_left hf1 (show 0 ≤ AA by linarith),
      h4, one_le_mul_of_one_le_of_one_le ha hf]
  rw [(wid_lem hu.le).2.2.2.2]
  change (1-t/topP) * ((AA * F / s + 0.00001) * (1.00001 * (s / slope t))) ≤
    0.2002 * AA * ((1-t/topP) / (1-t/lev) * f)
  calc
    _ = (1-t/topP) * ((AA * F + 0.00001 * s) * 1.00001 / slope t) := by field_simp
    _ ≤ (1-t/topP) * (1.00004 * AA * f * 1.00001 / (4.998 * (1-t/lev))) := by
      have hf0 : 0 < f := lt_of_lt_of_le zero_lt_one hf
      have ha0 := AA_pos
      gcongr
    _ = (1.00004 * 1.00001 / 4.998) * (AA * ((1-t/topP) / (1-t/lev) * f)) := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
    _ ≤ _ := by
      rw [mul_assoc 0.2002]
      exact mul_le_mul_of_nonneg_right (by norm_num)
        (mul_nonneg AA_pos.le (mul_nonneg (div_nonneg h2.le h1.le) (by linarith)))

end
end Pc4

namespace Pc4

open Filter Real

private theorem rate_poly {b X : ℝ} (hb : 100 ≤ b) (hx : 1 ≤ X) (hl : b ≤ log X) :
    100*(b+log X)^3 ≤ 800000 * X^(3/10:ℝ) := by
  have h : b + log X ≤ 20 * X^(1/10:ℝ) := by
    linarith only [hl, log_le_rpow_div (zero_le_one.trans hx) (show (0:ℝ)<1/10 by norm_num)]
  have hx' := zero_le_one.trans hx
  have ht := pow_le_pow_left₀ (by linarith : 0 ≤ b+log X) h 3
  rw [mul_pow, ← Real.rpow_mul_natCast hx', show (1/10:ℝ)*(3:ℕ)=3/10 by norm_num] at ht
  linarith only [ht]

private theorem rate_poly_exp {X D c : ℝ} (hx : 1 ≤ X)
    (hD : X^(99/100:ℝ) ≤ D) (hc : 100*c ≤ Real.sqrt (log X)) :
    X^(98/100:ℝ) ≤ D * Real.exp (-c * Real.sqrt (log X)) := by
  have hx0 := zero_lt_one.trans_le hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le)
  rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hx0, ← Real.exp_add, Real.exp_le_exp]
  have h := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg (log X))
  rw [← sq, Real.sq_sqrt (Real.log_nonneg hx)] at h
  linarith only [h]

private theorem rate_exp_decay {L c η : ℝ} (hL : 1 ≤ L) (hc : 0 < c) (hη : 0 < η)
    (ht : 1 / (η*(c/10)^5) ≤ Real.sqrt L) :
    Real.exp (-(c/2) * Real.sqrt L) ≤ η / L^2 := by
  have hL0 := zero_lt_one.trans_le hL
  let u := c/10 * Real.sqrt L
  have hu : 0 < u := by unfold u; positivity
  have he := pow_le_pow_left₀ hu.le (show u ≤ Real.exp u by
    linarith only [Real.add_one_le_exp u]) 5
  rw [← Real.exp_nat_mul, show (5:ℕ)*u = c/2*Real.sqrt L by unfold u; push_cast; ring] at he
  have hh : L^2 ≤ η*u^5 := by
    have h := (div_le_iff₀ (by positivity : 0 < η*(c/10)^5)).mp ht
    have heq : u^5 = (c/10)^5 * (L^2 * Real.sqrt L) := by
      unfold u
      rw [mul_pow, show Real.sqrt L ^ 5 = (Real.sqrt L ^ 2)^2 * Real.sqrt L by ring,
        Real.sq_sqrt hL0.le]
    rw [heq]
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg L)]
  rw [neg_mul,Real.exp_neg,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  exact hh.trans (mul_le_mul_of_nonneg_left he hη.le)

private theorem rate_grow {X b : ℝ} (hx : 1 ≤ X) (hb : 100*b ≤ log X)
    {D : ℝ} (hd : D ≤ X) (hb0 : 0 < b) : b*D ≤ X^(101/100:ℝ) := by
  have hx0 := zero_lt_one.trans_le hx
  rw [show (101/100:ℝ)=1/100+1 by norm_num,Real.rpow_add hx0,Real.rpow_one]
  have hr := Real.log_le_rpow_div hx0.le (show (0:ℝ)<1/100 by norm_num)
  exact (mul_le_mul_of_nonneg_left hd hb0.le).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hr,hb]) hx0.le)

private theorem rate_R {b A c K D : ℝ} {X : ℕ}
    (hb : 100 ≤ b) (hk : 0<K) (hx : 1 ≤ (X:ℝ))
    (hD : (X:ℝ)^(99/100:ℝ) ≤ D)
    (hL : b ≤ Real.log X) (hc : 100*c ≤ Real.sqrt (Real.log X)) :
    let L := Real.log X
    let E := 100 * (b + L)^3
    let T := A*D*Real.exp (-c * Real.sqrt L) + (X:ℝ)^lev * E
    let R := 2 * zed X + E + K * (X:ℝ) ^ (98/100:ℝ) + 10*T
    R ≤ (K+9000000+10*A)*D*Real.exp (-c * Real.sqrt L) := by
  intro L E T R
  have hp : E ≤ 800000 * (X:ℝ)^(3/10:ℝ) := rate_poly hb hx hL
  have hq : (X:ℝ)^lev * E ≤ 800000 * (X:ℝ)^(98/100:ℝ) := by
    have hx0 := zero_lt_one.trans_le hx
    calc
      _ ≤ (X:ℝ)^lev * (800000 * (X:ℝ)^(3/10:ℝ)) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = 800000 * (X:ℝ)^(lev+3/10:ℝ) := by rw [Real.rpow_add hx0]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx (by norm_num [lev])) (by norm_num)
  have hp' : E ≤ 800000 * (X:ℝ)^(98/100:ℝ) :=
    hp.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
      (by norm_num))
  have hz : zed X ≤ (X:ℝ)^(98/100:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num [z0])
  have he : (X:ℝ)^(98/100:ℝ) ≤ D * Real.exp (-c * Real.sqrt L) := rate_poly_exp hx hD hc
  unfold R T
  linarith only [hp',hq,hz,he,mul_le_mul_of_nonneg_left he hk.le,
    Real.rpow_nonneg (Nat.cast_nonneg X) (98/100:ℝ)]


theorem small_errors {b A c K η : ℝ} (hb : 100 ≤ b) (hA : 0<A) (hc : 0<c)
    (hk : 0<K) (hη : 0<η) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ D : ℝ, (X:ℝ)^(99/100:ℝ) ≤ D → D ≤ X →
      let L := Real.log X
      let E := 100 * (b + L)^3
      let T := A*D*Real.exp (-c * Real.sqrt L) + (X:ℝ)^lev * E
      let R := 2 * zed X + E + K * (X:ℝ) ^ (98/100:ℝ) + 10*T
      1 ≤ L ∧ b*D ≤ (X:ℝ)^(101/100:ℝ) ∧ R ≤ η * D / L^2 ∧
        R ≤ D * Real.exp (-(c/2) * Real.sqrt L) := by
  let C := K+9000000+10*A
  have hC : 0 < C := by unfold C; positivity
  have hl : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun X : ℕ => Real.sqrt (Real.log X)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hl
  filter_upwards [eventually_ge_atTop 1, hl.eventually (eventually_ge_atTop (100*b)),
    hs.eventually (eventually_ge_atTop (100*c)),
    hs.eventually (eventually_ge_atTop (1/(η*(c/10)^5))),
    hs.eventually (eventually_ge_atTop (Real.log C / (c/2)))] with X hx hL hLc hLη hLC
  intro D hD hDX L E T R
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hlb : b ≤ Real.log X := by linarith only [hb,hL]
  have hl1 : 1 ≤ L := by unfold L; linarith only [hb,hlb]
  have hd : 0 ≤ D := (Real.rpow_nonneg (Nat.cast_nonneg X) _).trans hD
  have he : C ≤ Real.exp (c/2 * Real.sqrt L) := by
    apply (Real.log_le_iff_le_exp hC).mp
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < c/2)).mp hLC
  have hR : R ≤ D * Real.exp (-(c/2)*Real.sqrt L) := by
    calc
      _ ≤ C*D*Real.exp (-c * Real.sqrt L) := rate_R (A := A) hb hk hx' hD hlb hLc
      _ ≤ Real.exp (c/2 * Real.sqrt L)*D*Real.exp (-c * Real.sqrt L) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hd) (Real.exp_pos _).le
      _ = _ := by
        rw [mul_comm (Real.exp (c/2*Real.sqrt L)),mul_assoc,← Real.exp_add]
        congr 2
        ring
  refine ⟨hl1,rate_grow hx' hL hDX (by linarith),hR.trans ?_,hR⟩
  rw [mul_comm η, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (rate_exp_decay hl1 hc hη hLη) hd

end Pc4

namespace Pc4
open Finset Real
open scoped Topology

private noncomputable def vpW (p : ℕ) := (p:ℝ)/((p:ℝ)-1)
private noncomputable def vpT (p : ℕ) := ((p:ℝ)-2)*p/((p:ℝ)-1)^2
private noncomputable def vpP (z : ℝ) := (range ⌈z⌉₊).filter Nat.Prime
private noncomputable def vpO (B : ℕ) (z : ℝ) := vpP z \ oddPr B z

private theorem vpW_bounds {p : ℕ} (hp : 2 ≤ p) : 1 ≤ vpW p ∧ vpW p ≤ 2 := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hd : 0 < (p:ℝ)-1 := by linarith
  exact ⟨(one_le_div hd).mpr (by linarith), (div_le_iff₀ hd).mpr (by linarith)⟩

theorem sing_one (N : ℕ) : 1 ≤ sing N :=
  one_le_prod₀ fun _ h => (vpW_bounds (mem_filter.mp h).2.le).1

private theorem vpT_bounds {p : ℕ} (hp : 2 < p) : 0 ≤ vpT p ∧ vpT p ≤ 1 := by
  have h2 : (2:ℝ) < p := by exact_mod_cast hp
  have hd : 0 < (p:ℝ)-1 := by linarith
  unfold vpT
  exact ⟨div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity),
    (div_le_one (by positivity)).mpr (by nlinarith)⟩

private theorem vpT_all (n : ℕ) :
    ∏ p ∈ Icc 3 (n+2), vpT p = ((n:ℝ)+2)/(2*((n:ℝ)+1)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have he : Icc 3 (n.succ+2) = insert (n+3) (Icc 3 (n+2)) := by
      ext p
      simp only [mem_Icc,mem_insert]
      omega
    rw [he,prod_insert (by simp only [mem_Icc]; omega),ih,vpT]
    push_cast
    have hp : 0 < (n:ℝ) + 3 - 1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    field_simp
    ring

private theorem vpT_prod (B : ℕ) (z : ℝ) :
    1/2 ≤ (∏ p ∈ oddPr B z, vpT p) ∧ (∏ p ∈ oddPr B z, vpT p) ≤ 1 := by
  have ha : oddPr B z ⊆ Icc 3 (⌈z⌉₊+2) := by
    intro p hp
    obtain ⟨h,_,h2,_⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨h2, by have := mem_range.mp h; omega⟩
  constructor
  · refine le_trans ?_ (prod_le_prod_of_subset_of_le_one₀ ha
      (fun p hp => (vpT_bounds (mem_Icc.mp hp).1).1)
      (fun p hp _ => (vpT_bounds (mem_Icc.mp hp).1).2))
    rw [vpT_all,le_div_iff₀ (by positivity)]
    linarith
  · exact prod_le_one₀ (fun p hp => (vpT_bounds (mem_filter.mp hp).2.2.1).1)
      (fun p hp => (vpT_bounds (mem_filter.mp hp).2.2.1).2)

private theorem vpO_factor (B : ℕ) (z : ℝ) :
    vprod B z = (∏ p ∈ vpP z, (1 - 1/(p:ℝ))) * (∏ p ∈ vpO B z, vpW p) *
      ∏ p ∈ oddPr B z, vpT p := by
  have sub : oddPr B z ⊆ vpP z := fun p h =>
    mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  have he : (∏ p ∈ vpO B z, (1 - 1/(p:ℝ))) * (∏ p ∈ vpO B z, vpW p) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun p hp => ?_
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp (mem_sdiff.mp hp).1).2.two_le
    have hp0 : (p:ℝ) ≠ 0 := by linarith
    have hp1 : (p:ℝ)-1 ≠ 0 := by linarith
    unfold vpW
    field_simp
  unfold vpO at he ⊢
  rw [← prod_sdiff sub, mul_right_comm (∏ p ∈ vpP z \ oddPr B z, (1 - 1/(p:ℝ))),
    he,one_mul,← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have h2 : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.2.1
  have hp0 : (p:ℝ) ≠ 0 := by linarith
  have hp1 : (p:ℝ)-1 ≠ 0 := by linarith
  unfold vpT
  field_simp
  ring

private theorem vp_missing (U V : Finset ℕ) (k : ℕ) (hu : ∀ p ∈ U, 2 ≤ p)
    (hv : ∀ p ∈ V, 2 ≤ p) (hk : (U \ V).card ≤ k) :
    (∏ p ∈ U, vpW p) ≤ (∏ p ∈ V, vpW p) * 2^k := by
  have hp (p : ℕ) (h : p ∈ U \ V) := vpW_bounds (hu p (mem_sdiff.mp h).1)
  have he : U ⊆ (U \ V) ∪ V := by
    intro p h
    by_cases h' : p ∈ V
    · exact mem_union_right _ h'
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,h'⟩)
  have hw : ∀ p ∈ (U \ V) ∪ V, 1 ≤ vpW p := by
    intro p h
    rcases mem_union.mp h with h|h
    · exact (hp p h).1
    · exact (vpW_bounds (hv p h)).1
  refine le_trans (prod_le_prod_of_subset_of_one_le₀ he
    (fun p h => zero_le_one.trans (hw p (he h))) (fun p h _ => hw p h)) ?_
  rw [prod_union sdiff_disjoint,mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun p h => zero_le_one.trans (vpW_bounds (hv p h)).1)
  refine le_trans (prod_le_prod₀ (fun p h => zero_le_one.trans (hp p h).1)
    (fun p h => (hp p h).2)) ?_
  rw [prod_const]
  exact pow_le_pow_right₀ (by norm_num) hk

private theorem vpO_bounds {N X b : ℕ} (hx : (2:ℝ) ≤ X) (hb : 100 ≤ b)
    (hn : 0 < N) (hN : N ≤ 2*X) :
    sing N / 2^38 ≤ (∏ p ∈ vpO (N*b) (zed X), vpW p) ∧
      (∏ p ∈ vpO (N*b) (zed X), vpW p) ≤ sing N * 2^(b+1) := by
  let U := N.primeFactors.filter (2 < ·)
  let V := vpO (N*b) (zed X)
  have hu (p : ℕ) (hp : p ∈ U) : 2 ≤ p := (mem_filter.mp hp).2.le
  have hv (p : ℕ) (hp : p ∈ V) : 2 ≤ p :=
    (mem_filter.mp (mem_sdiff.mp hp).1).2.two_le
  constructor
  · apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^38)).mpr
    refine vp_missing U V 38 hu hv ?_
    have hm (p : ℕ) (hp : p ∈ U \ V) : zed X ≤ (p:ℝ) := by
      obtain ⟨hpU,hpV⟩ := mem_sdiff.mp hp
      obtain ⟨hpN,h2⟩ := mem_filter.mp hpU
      obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hpN
      by_contra! h
      have hr := mem_range.mpr (Nat.lt_ceil.mpr h)
      apply hpV
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hr,hpr⟩,fun hh => ?_⟩
      exact (mem_filter.mp hh).2.2.2 (dvd_mul_of_dvd_left hd _)
    have hsub : U \ V ⊆ N.primeFactors := sdiff_subset.trans (filter_subset _ _)
    have hl : (∏ p ∈ U \ V, p) ≤ N := Nat.le_of_dvd hn
      ((prod_dvd_prod_of_subset _ _ (fun p => p) hsub).trans (Nat.prod_primeFactors_dvd N))
    have he : (X:ℝ)^(z0*((U \ V).card:ℝ)) ≤ (X:ℝ)^(2:ℝ) := by
      rw [Real.rpow_mul_natCast (by positivity), ← prod_const, Real.rpow_two]
      calc
        _ ≤ ∏ p ∈ U \ V, (p:ℝ) := prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg X) z0) hm
        _ ≤ (N:ℝ) := by rw [← Nat.cast_prod]; exact_mod_cast hl
        _ ≤ 2*(X:ℝ) := by exact_mod_cast hN
        _ ≤ (X:ℝ)^2 := by nlinarith
    have ht := (Real.rpow_le_rpow_left_iff (show 1 < (X:ℝ) by linarith)).mp he
    unfold z0 at ht
    exact_mod_cast (show ((U \ V).card:ℝ) ≤ 38 by linarith)
  · refine vp_missing V U (b+1) hv hu ?_
    have hsub : V \ U ⊆ range (b+1) := by
      intro p hp
      obtain ⟨hpV,hpU⟩ := mem_sdiff.mp hp
      obtain ⟨hpP,hpa⟩ := mem_sdiff.mp hpV
      obtain ⟨hr,hprime⟩ := mem_filter.mp hpP
      apply mem_range.mpr
      by_contra! h
      have h2 : 2 < p := by omega
      have hd : p ∣ N*b := by
        by_contra h'
        exact hpa (mem_filter.mpr ⟨hr,hprime,h2,h'⟩)
      rcases hprime.dvd_mul.mp hd with hN'|hb'
      · exact hpU (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime,hN',hn.ne'⟩,h2⟩)
      · have := Nat.le_of_dvd (by omega : 0 < b) hb'
        omega
    exact (card_le_card hsub).trans_eq (card_range _)

open Filter

theorem vp_scale
    (hm : Tendsto (fun z : ℝ => (Real.log z) * ∏ p ∈ (Finset.range (Nat.ceil z)).filter Nat.Prime,
        (1 - 1 / (p : ℝ))) atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))))
    (b : ℕ) (hb : 100 ≤ b) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ N : ℕ, 0<N → N ≤ 2*X →
      c * sing N / Real.log X ≤ vprod (N*b) (zed X) ∧
      vprod (N*b) (zed X) ≤ C * sing N / Real.log X := by
  let e := Real.exp (-Real.eulerMascheroniConstant)
  have he : 0 < e := Real.exp_pos _
  have hz : 0 < z0 := by norm_num [z0]
  have ht : Tendsto zed atTop atTop :=
    (tendsto_rpow_atTop hz).comp tendsto_natCast_atTop_atTop
  have hm' : Tendsto (fun X : ℕ => Real.log (zed X) *
      ∏ p ∈ vpP (zed X), (1-1/(p:ℝ))) atTop (𝓝 e) := hm.comp ht
  refine ⟨e/(4*z0*2^38),2*e/z0 * 2^(b+1),by positivity,by positivity,?_⟩
  filter_upwards [hm'.eventually (lt_mem_nhds (show e/2 < e by linarith)),
    hm'.eventually (gt_mem_nhds (show e < 2*e by linarith)),
    eventually_ge_atTop (2:ℕ)] with X h1 h2 hX
  intro N hn hN
  have hx : (2:ℝ) ≤ X := by exact_mod_cast hX
  have h0 : 0 < (X:ℝ) := by linarith
  have hl : 0 < log X := log_pos (by linarith)
  let P := ∏ p ∈ vpP (zed X), (1-1/(p:ℝ))
  change e/2 < log (zed X) * P at h1
  change log (zed X) * P < 2*e at h2
  rw [zed,log_rpow h0] at h1 h2
  have hp1 : (e/2)/(z0*log X) ≤ P := (div_le_iff₀' (by positivity)).mpr h1.le
  have hp2 : P ≤ (2*e)/(z0*log X) := (le_div_iff₀' (by positivity)).mpr h2.le
  have hs : 0 ≤ sing N := zero_le_one.trans (sing_one _)
  obtain ⟨ho,ho'⟩ := vpO_bounds hx hb hn hN
  obtain ⟨hw,hw'⟩ := vpT_prod (N*b) (zed X)
  rw [vpO_factor]
  constructor
  · calc
      _ = (e/2)/(z0*log X) * (sing N / 2^38) * (1/2) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul hp1 ho (by positivity)
        ((show 0 ≤ (e/2)/(z0*log X) by positivity).trans hp1))
          hw (by norm_num) (mul_nonneg ((show 0 ≤ (e/2)/(z0*log X) by positivity).trans hp1)
            ((show 0 ≤ sing N / 2^38 by positivity).trans ho))
  · calc
      _ ≤ (2*e)/(z0*log X) * (sing N * 2^(b+1)) * 1 :=
        mul_le_mul (mul_le_mul hp2 ho' ((show 0 ≤ sing N / 2^38 by positivity).trans ho)
          (by positivity)) hw' (by linarith only [hw]) (by positivity)
      _ = _ := by ring

end Pc4

namespace Pc4

open Finset

private noncomputable def richSum (X B n : ℕ) :=
  ∑ p ∈ (marks X B).filter (fun p => p ∣ n), wt X p

private theorem rich_expand (X B : ℕ) (I : Finset ℕ) (a : ℕ → ℝ) :
    (119/100) * smass I a B (zed X) 1 -
        (∑ p ∈ marks X B, wt X p * smass I a B (zed X) p) =
      ∑ n ∈ sift I B (zed X), (119/100 - richSum X B n)*a n := by
  let U := sift I B (zed X)
  have he (p : ℕ) : smass I a B (zed X) p = ∑ n ∈ U.filter (fun n => p ∣ n), a n := by
    unfold smass U sift
    rw [filter_filter,filter_filter]
    simp only [and_comm]
  have h1 : smass I a B (zed X) 1 = ∑ n ∈ U, a n := by simp [he]
  rw [h1]
  simp_rw [he, sum_filter, mul_sum]
  rw [sum_comm (s := marks X B), ← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  simp only [sub_mul, richSum, sum_filter, sum_mul, ite_mul, mul_ite, zero_mul, mul_zero]

private theorem rich_rough {X B n : ℕ} {I : Finset ℕ} (he : Even B) (hc : n.Coprime B)
    (hn : n ∈ sift I B (zed X)) (p : ℕ) (hp : p ∈ n.primeFactors) :
    zed X ≤ p := by
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have hb := hpr.coprime_iff_not_dvd.mp (hc.coprime_dvd_left hd)
  have hp2 : 2 < p := by
    by_contra h
    have hp' : p = 2 := le_antisymm (by omega) hpr.two_le
    exact hb (hp'.symm ▸ even_iff_two_dvd.mp he)
  by_contra! hl
  have hp' : p ∈ oddPr B (zed X) :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hl),hpr,hp2,hb⟩
  exact (mem_filter.mp hn).2 p hp' hd

private theorem rich_eq {X B n : ℕ} {I : Finset ℕ} (hx : 1 < (X:ℝ))
    (he : Even B) (hc : n.Coprime B) (hn0 : 1 < n) (hn : n ∈ sift I B (zed X)) :
    subWeight X n = richSum X B n := by
  let T := (marks X B).filter (fun p => p ∣ n)
  have hs : T ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hm,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_marks.mp hm).1,hd,by omega⟩
  have hw (p : ℕ) : 1 - Real.log p / ((6567/25000:ℝ)*Real.log X) = wt X p := by
    unfold wt frac topP
    ring
  unfold subWeight
  simp_rw [hw]
  calc
    _ = ∑ p ∈ T, max 0 (wt X p) := by
      refine (sum_subset hs ?_).symm
      intro p hp hn'
      obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
      have hb := hpr.coprime_iff_not_dvd.mp (hc.coprime_dvd_left hd)
      have hu : (X:ℝ)^topP ≤ (p:ℝ) := le_of_not_gt fun h =>
        hn' (mem_filter.mpr ⟨mem_marks.mpr ⟨hpr,hb,rich_rough he hc hn p hp,h⟩,hd⟩)
      have hx0 : 0 < (X:ℝ) := zero_lt_one.trans hx
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hu
      rw [Real.log_rpow hx0] at hlog
      refine max_eq_left (sub_nonpos.mpr ?_)
      exact (le_div_iff₀ (by norm_num [topP] : 0 < topP)).mpr
        (by rw [one_mul]; exact (le_div_iff₀ (Real.log_pos hx)).mpr hlog)
    _ = _ := sum_congr rfl fun _ hp => max_eq_right (mark_wt hx (mem_filter.mp hp).1).1

private theorem rich_term {X B n : ℕ} {I : Finset ℕ} {a : ℕ → ℝ}
    (hx : 1 < (X:ℝ)) (he : Even B)
    (hi : ∀ n ∈ I, 1 < n ∧ n ≤ X ∧ n.Coprime B ∧ 0 ≤ a n ∧ a n ≤ Real.log X)
    (hn : n ∈ sift I B (zed X)) :
    (119/100-richSum X B n)*a n ≤
      (if n ∈ p4 X I then 2*Real.log X else 0) +
      (if Squarefree n then 0 else 2*Real.log X) := by
  have hnI := (mem_filter.mp hn).1
  obtain ⟨hn1,hnX,hc,ha,ha'⟩ := hi n hnI
  have hw : 0 ≤ richSum X B n := sum_nonneg fun _ hp => (mark_wt hx (mem_filter.mp hp).1).1
  have hub : (119/100-richSum X B n)*a n ≤ 2*Real.log X := by
    linarith only [mul_nonneg hw ha,ha,ha']
  have hl := Real.log_pos hx
  by_cases hs : Squarefree n
  · rw [ite_eq_left hs,add_zero]
    by_cases h4 : n ∈ p4 X I
    · rwa [ite_eq_left h4]
    rw [ite_eq_right h4]
    have h : 119/100 ≤ richSum X B n := by
      by_contra! h
      rw [← rich_eq hx he hc hn1 hn] at h
      exact h4 (mem_filter.mpr ⟨hnI,hs,rich_rough he hc hn,
        extract hn1 hx (by exact_mod_cast hnX) hs h⟩)
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ha
  · rw [ite_eq_right hs]
    exact hub.trans (le_add_of_nonneg_left (by split <;> positivity))


private theorem rich_tail_card {X B : ℕ} {I : Finset ℕ} {a : ℕ → ℝ}
    (he : Even B)
    (hi : ∀ n ∈ I, 1 < n ∧ n ≤ X ∧ n.Coprime B ∧ 0 ≤ a n ∧ a n ≤ Real.log X) :
    (((sift I B (zed X)).filter (fun n => ¬Squarefree n)).card:ℝ) ≤
      ∑ p ∈ (Icc 1 X).filter (fun p : ℕ => zed X ≤ p), (X:ℝ)/(p:ℝ)^2 := by
  let T := (Icc 1 X).filter (fun p : ℕ => zed X ≤ p)
  let U := (sift I B (zed X)).filter (fun n => ¬Squarefree n)
  let V (p : ℕ) := (Icc 1 X).filter (fun n => p^2 ∣ n)
  have hs : U ⊆ T.biUnion V := by
    intro n hn
    obtain ⟨hn',hsq⟩ := mem_filter.mp hn
    obtain ⟨hn1,hnX,hc,_⟩ := hi n (mem_filter.mp hn').1
    simp only [Nat.squarefree_iff_prime_squarefree, not_forall, not_not] at hsq
    obtain ⟨p,hp,hd⟩ := hsq
    have hd' : p ∣ n := dvd_of_mul_right_dvd hd
    have hp' : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd',by omega⟩
    have hpx : p ≤ X := (Nat.le_of_dvd (by omega : 0 < n) hd').trans hnX
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,hpx⟩, rich_rough he hc hn' p hp'⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hnX⟩,by rwa [sq]⟩⟩
  have hc (p : ℕ) (hp : p ∈ T) : (V p).card ≤ X / p^2 := by
    have hp0 : 0 < p := (mem_Icc.mp (mem_filter.mp hp).1).1
    have h : (V p).card ≤ (Icc 1 (X/p^2)).card := by
      apply card_le_card_of_injOn (fun n => n/p^2)
      · intro n hn
        obtain ⟨hn',hdn⟩ := mem_filter.mp hn
        obtain ⟨hn1,hnX⟩ := mem_Icc.mp hn'
        exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hdn) (by positivity),
          Nat.div_le_div_right hnX⟩
      intro n hn m hm heq
      exact (Nat.div_mul_cancel (mem_filter.mp hn).2).symm.trans
        ((congrArg (· * p^2) heq).trans (Nat.div_mul_cancel (mem_filter.mp hm).2))
    simpa using h
  have h : U.card ≤ ∑ p ∈ T, (V p).card := (card_le_card hs).trans card_biUnion_le
  calc
    _ ≤ ∑ p ∈ T, ((V p).card:ℝ) := by exact_mod_cast h
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      have hp0 : 0 < p := (mem_Icc.mp (mem_filter.mp hp).1).1
      rw [le_div_iff₀ (by positivity : (0:ℝ) < (p:ℝ)^2)]
      exact_mod_cast (Nat.mul_le_mul_right _ (hc p hp)).trans (Nat.div_mul_le_self X _)

private theorem rich_tail_point {X p : ℕ} (hx : 1 < (X:ℝ)) (hp : 1 ≤ p)
    (hz : zed X ≤ p) :
    2*Real.log X * ((X:ℝ)/(p:ℝ)^2) ≤
      400 * (X:ℝ)^(98/100:ℝ) * (1 / (p:ℝ)^(3/2:ℝ)) := by
  have hx0 := zero_lt_one.trans hx
  have hp0 : (0:ℝ) < p := by exact_mod_cast (show 0 < p from hp)
  have hl := Real.log_le_rpow_div hx0.le (show (0:ℝ)<1/200 by norm_num)
  have hz' : (X:ℝ)^(z0/2) ≤ Real.sqrt p := by
    apply Real.le_sqrt_of_sq_le
    rw [← Real.rpow_mul_natCast hx0.le, show z0/2*(2:ℕ) = z0 by norm_num]
    exact hz
  have h1 : 2*Real.log X * (X:ℝ) ≤ 400*(X:ℝ)^(98/100:ℝ) * Real.sqrt p := by
    calc
      _ ≤ 400 * (X:ℝ)^(1/200+1:ℝ) := by
        rw [Real.rpow_add hx0,Real.rpow_one]
        linarith only [mul_le_mul_of_nonneg_right hl hx0.le]
      _ ≤ 400 * (X:ℝ)^(98/100+z0/2:ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num [z0])) (by norm_num)
      _ ≤ _ := by
        rw [Real.rpow_add hx0, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hz' (by positivity)
  have h2 : (p:ℝ)^2 = Real.sqrt p * (p:ℝ)^(3/2:ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp0, show (1/2+3/2:ℝ) = 2 by norm_num,
      Real.rpow_two]
  rw [← mul_div_assoc, mul_one_div, h2,
    div_le_div_iff₀ (by positivity : 0 < Real.sqrt p * (p:ℝ)^(3/2:ℝ)) (by positivity),
    ← mul_assoc (400 * (X:ℝ)^(98/100:ℝ))]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

theorem rich_sift : ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in Filter.atTop,
    ∀ (B : ℕ) (I : Finset ℕ) (a : ℕ → ℝ), Even B →
    (∀ n ∈ I, 1 < n ∧ n ≤ X ∧ n.Coprime B ∧ 0 ≤ a n ∧ a n ≤ Real.log X) →
    (119/100) * smass I a B (zed X) 1 -
      (∑ p ∈ marks X B, wt X p * smass I a B (zed X) p) ≤
      2 * Real.log X * ((p4 X I).card:ℝ) + K * (X:ℝ)^(98/100:ℝ) := by
  let f (p : ℕ) := 1 / (p:ℝ)^(3/2:ℝ)
  have hf : Summable f := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hf' (p : ℕ) : 0 ≤ f p := by unfold f; positivity
  have ht : 0 ≤ ∑' p, f p := tsum_nonneg hf'
  refine ⟨400 * (1 + ∑' p, f p), by positivity, ?_⟩
  filter_upwards [Filter.eventually_gt_atTop (1:ℕ)] with X hX
  intro B I a he hi
  have hx : 1 < (X:ℝ) := by exact_mod_cast hX
  have hl := Real.log_pos hx
  let T := (Icc 1 X).filter (fun p : ℕ => zed X ≤ p)
  rw [rich_expand]
  apply le_trans (sum_le_sum (fun n hn => rich_term hx he hi hn))
  rw [sum_add_distrib]
  apply add_le_add
  · rw [← sum_filter, sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (card_le_card (fun n hn => (mem_filter.mp hn).2))) (by positivity)
  · simp only [← ite_not (Squarefree _) (2 * Real.log X) 0]
    rw [← sum_filter, sum_const,nsmul_eq_mul,mul_comm]
    calc
      _ ≤ 2*Real.log X * ∑ p ∈ T, (X:ℝ)/(p:ℝ)^2 :=
        mul_le_mul_of_nonneg_left (rich_tail_card he hi) (by positivity)
      _ ≤ 400 * (X:ℝ)^(98/100:ℝ) * ∑ p ∈ T, f p := by
        rw [mul_sum,mul_sum]
        apply sum_le_sum
        intro p hp
        exact rich_tail_point hx (mem_Icc.mp (mem_filter.mp hp).1).1 (mem_filter.mp hp).2
      _ ≤ 400 * (X:ℝ)^(98/100:ℝ) * (1 + ∑' p, f p) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (hf.sum_le_tsum T (fun p _ => hf' p)).trans (le_add_of_nonneg_left zero_le_one)
      _ = _ := by ring

end Pc4

namespace Pc4
open Finset

private def gVal {h : ℕ} (b : ℕ) (x : Fin h → ℕ) := ∑ j : Fin h, x j * b ^ j.val

private theorem gVal_succ {h b : ℕ} (x : Fin (h+1) → ℕ) :
    gVal b x = x 0 + gVal b (fun j : Fin h => x j.succ) * b := by
  unfold gVal
  rw [Fin.sum_univ_succ,Finset.sum_mul]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,mul_assoc]

private theorem gVal_mod {h b : ℕ} (hp : 0 < h) (x : Fin h → ℕ) (hx : ∀ j, x j < b) :
    gVal b x % b = x ⟨0,hp⟩ := by
  cases h with
  | zero => omega
  | succ h =>
    rw [gVal_succ,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (hx _)]
    rfl

private theorem gVal_inj {h b : ℕ} (hb : 0 < b) (x y : Fin h → ℕ)
    (hx : ∀ j, x j < b) (hy : ∀ j, y j < b) (he : gVal b x = gVal b y) : x = y := by
  induction h with
  | zero => exact Subsingleton.elim _ _
  | succ h ih =>
    have he0 : x 0 = y 0 := (gVal_mod (Nat.succ_pos h) x hx).symm.trans
      ((congrArg (· % b) he).trans (gVal_mod (Nat.succ_pos h) y hy))
    rw [gVal_succ,gVal_succ,he0] at he
    have he' := ih (fun j => x j.succ) (fun j => y j.succ)
      (fun j => hx _) (fun j => hy _)
      (Nat.eq_of_mul_eq_mul_right hb (Nat.add_left_cancel he))
    funext j
    exact Fin.cases he0 (fun i => congrFun he' i) j

private theorem gVal_lt {h b : ℕ} (x : Fin h → ℕ) (hx : ∀ j, x j < b) : gVal b x < b^h := by
  induction h with
  | zero => simp [gVal]
  | succ h ih =>
    have hu := ih (fun j => x j.castSucc) (fun j => hx _)
    have hv := Nat.mul_le_mul_right (b^h) (show x (Fin.last h)+1 ≤ b from hx _)
    unfold gVal at hu ⊢
    change (∑ j : Fin h, x j.castSucc * b^j.val) < b^h at hu
    rw [Fin.sum_univ_castSucc,pow_succ']
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [Nat.add_mul,one_mul] at hv
    omega

private theorem geo_len {b m : ℕ} (hb : 100 ≤ b) (hm : 24*b ≤ 25*m) :
    (b:ℝ)^(99/100:ℝ) ≤ (m:ℝ) := by
  have hb' : (100:ℝ) ≤ b := by exact_mod_cast hb
  have hm' : (24:ℝ) * b ≤ 25*m := by exact_mod_cast hm
  refine le_trans ?_ (show (24:ℝ)/25 * b ≤ m by linarith)
  apply le_of_pow_le_pow_left₀ (by decide : (100:ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity),
    show (99/100:ℝ)*↑(100:ℕ) = ↑(99:ℕ) by norm_num, Real.rpow_natCast, mul_pow]
  have ha : (1:ℝ) ≤ (24/25:ℝ)^100 * b := by
    calc
      _ ≤ (24/25:ℝ)^100 * 100 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hb' (by positivity)
  calc
    _ = (1:ℝ) * (b:ℝ)^99 := by rw [one_mul]
    _ ≤ (24/25:ℝ)^100 * b * (b:ℝ)^99 := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = _ := by rw [mul_assoc,← pow_succ']

private theorem geo_digit {b : ℕ} {a : ℤ} (hb : 100 ≤ b)
    (ha : -(b:ℤ) ≤ 25*a ∧ 25*a ≤ (b:ℤ)) :
    let lo := Int.toNat (max 0 ((b:ℤ) - 1 + a - b + 1))
    let hi := Int.toNat (min ((b:ℤ) - 1) ((b:ℤ) - 1 + a))
    let m := (Icc lo hi).card
    24*b ≤ 25*m ∧ m ≤ b ∧ ∀ x ∈ Icc lo hi, x < b ∧ 0 ≤ (x:ℤ)-a ∧ (x:ℤ)-a < b := by
  simp only [Nat.card_Icc,mem_Icc]
  refine ⟨by omega,by omega,?_⟩
  intro x hx
  omega

private theorem geo_shift {h b : ℕ} (x : Fin h → ℕ) (a : Fin h → ℤ)
    (hy : ∀ j, 0 ≤ (x j:ℤ)-a j ∧ (x j:ℤ)-a j < b) :
    0 ≤ (gVal b x : ℤ) - (∑ j, a j * (b:ℤ)^j.val) ∧
      (gVal b x : ℤ) - (∑ j, a j * (b:ℤ)^j.val) < ((b^h:ℕ):ℤ) := by
  let y := fun j => ((x j:ℤ)-a j).toNat
  have hy' : ∀ j, y j < b := by intro j; dsimp only [y]; have := hy j; omega
  have he : (gVal b x : ℤ) - (∑ j, a j * (b:ℤ)^j.val) = (gVal b y : ℤ) := by
    unfold gVal
    rw [Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [Nat.cast_mul,Nat.cast_pow,y,Int.toNat_of_nonneg (hy j).1,sub_mul]
  rw [he]
  exact ⟨by positivity,by exact_mod_cast gVal_lt y hy'⟩


theorem ap_geom {b dstep K h : ℕ} (σ : Fin h → ℤ) (ℓ r : Fin h → ℕ) (eps : ℤ)
    (hbase : (100 ≤ b ∧ dstep = 1 ∧ K = 1) ∨
      (101 ≤ b ∧ Odd b ∧ dstep = 2 ∧ K = 1) ∨
      (4001 ≤ b ∧ Odd b ∧ dstep = 2 ∧ 2 ≤ K ∧ K ≤ b / 50))
    (hh : 2 ≤ h) (hpos : 0 < h) :
          (∀ j : Fin h, σ j = 1 ∨ σ j = -1) →
          (∀ j : Fin h, r j ≤ K) →
          (∀ j : Fin h, (dstep = 1 ∧ K = 1 → ℓ j ≤ 1) ∧
            (101 ≤ b ∧ Odd b ∧ dstep = 2 ∧ K = 1 → ℓ j = 0) ∧
            (4001 ≤ b ∧ dstep = 2 ∧ 2 ≤ K → ℓ j + K ≤ b / 50)) →
          (eps = -1 ∨ eps = 1) →
          let j₀ : Fin h := ⟨0, hpos⟩
          let a_dig : Fin h → ℤ := fun j => (b : ℤ) - 1 + σ j * ((dstep * (ℓ j + r j) : ℕ) : ℤ)
          let I_lo : Fin h → ℕ := fun j => Int.toNat (max 0 (a_dig j - (b : ℤ) + 1))
          let I_hi : Fin h → ℕ := fun j => Int.toNat (min ((b : ℤ) - 1) (a_dig j))
          let T : ℤ := ∑ j : Fin h, σ j * ((dstep * (ℓ j + r j) : ℕ) : ℤ) * (b : ℤ) ^ (j : ℕ)
          let X : ℕ := b ^ h
          let N : ℤ := if eps = -1 then (X : ℤ) - 1 + T else -T
          let m₀ : ℕ := (Finset.Icc (I_lo j₀) (I_hi j₀)).card
          let good_u := (Finset.Icc (I_lo j₀) (I_hi j₀)).filter
            (fun u => Nat.Coprime u b ∧ Int.gcd ((N + eps * (u : ℤ))) (b : ℤ) = 1)
          let ρ : ℝ := (good_u.card : ℝ) / (m₀ : ℝ)
          0 < ρ →
          let box := Fintype.piFinset (fun j : Fin h => Finset.Icc (I_lo j) (I_hi j))
          let val : (Fin h → ℕ) → ℕ := fun x => ∑ j : Fin h, x j * b ^ (j : ℕ)
          let D : ℕ := box.card
          N.natAbs ≤ 2*X ∧ 1 / (b:ℝ) ≤ ρ ∧ ρ ≤ 1 ∧
          (X:ℝ)^((99/100:ℝ)) ≤ (D:ℝ) ∧ D ≤ X ∧
          Set.InjOn val (box : Set (Fin h → ℕ)) ∧
          ∀ x ∈ box, val x < X ∧ 0 ≤ N + eps * (val x : ℤ) ∧
            N + eps * (val x : ℤ) < (X:ℤ) ∧ val x % b = x j₀ := by
  intro hσ hr hℓ heps j₀ a_dig I_lo I_hi T X N m₀ good_u ρ hρ box val D
  have hb : 100 ≤ b := by rcases hbase with h' | h' | h' <;> omega
  have hb' : 0 < b := by omega
  let a : Fin h → ℤ := fun j => σ j * (↑(dstep*(ℓ j+r j)):ℤ)
  have ha (j : Fin h) : -(b:ℤ) ≤ 25*a j ∧ 25*a j ≤ (b:ℤ) := by
    have hlen : 25*(dstep*(ℓ j + r j)) ≤ b := by
      have := hr j
      rcases hbase with ⟨h1,rfl,rfl⟩|⟨h1,h2,rfl,rfl⟩|⟨h1,_,rfl,h2,_⟩
      · have := (hℓ j).1 ⟨rfl,rfl⟩
        omega
      · have := (hℓ j).2.1 ⟨h1,h2,rfl,rfl⟩
        omega
      · have := (hℓ j).2.2 ⟨h1,rfl,h2⟩
        omega
    dsimp only [a]
    rcases hσ j with h1|h1
    · rw [h1,one_mul]; omega
    · rw [h1,neg_one_mul]; omega
  let m : Fin h → ℕ := fun j => (Icc (I_lo j) (I_hi j)).card
  have hgeo (j : Fin h) :
      24*b ≤ 25*m j ∧ m j ≤ b ∧
      ∀ x ∈ Icc (I_lo j) (I_hi j), x < b ∧ 0 ≤ (x:ℤ)-a j ∧ (x:ℤ)-a j < b :=
    geo_digit hb (ha j)
  have hcard : D = ∏ j, m j := Fintype.card_piFinset _
  have hvol : (X:ℝ)^((99/100:ℝ)) ≤ (D:ℝ) := by
    rw [hcard,Nat.cast_prod]
    calc
      _ = ∏ _j : Fin h, (b:ℝ)^(99/100:ℝ) := by
        simp only [prod_const,card_univ,Fintype.card_fin,Real.rpow_pow_comm (Nat.cast_nonneg _),X,
          Nat.cast_pow]
      _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => geo_len hb (hgeo j).1)
  have hvol' : D ≤ X := by
    rw [hcard]
    calc
      _ ≤ ∏ _j : Fin h, b := prod_le_prod (fun j _ => (hgeo j).2.1)
      _ = _ := by simp [X]
  have hxp : 0 < X := pow_pos hb' _
  have hDp : 0 < (D:ℝ) := lt_of_lt_of_le (by positivity) hvol
  have hm : 0 < m₀ := by
    change 0 < m j₀
    have := (hgeo j₀).1
    omega
  have hg : 0 < good_u.card := by
    by_contra! h0
    have h0' : good_u.card = 0 := by omega
    simp [ρ,h0'] at hρ
  have hrho1 : 1 / (b:ℝ) ≤ ρ := div_le_div₀ (Nat.cast_nonneg _)
    (Nat.one_le_cast.mpr hg) (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr (hgeo j₀).2.1)
  have hrho2 : ρ ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hm : (0:ℝ) < m₀)).mpr
      (Nat.cast_le.mpr (show good_u.card ≤ m₀ from card_filter_le _ _))
  have hv (x : Fin h → ℕ) (hx : x ∈ box) (j : Fin h) :
      x j < b ∧ 0 ≤ (x j:ℤ)-a j ∧ (x j:ℤ)-a j < b :=
    (hgeo j).2.2 _ (Fintype.mem_piFinset.mp hx j)
  have hi : Set.InjOn val (box : Set (Fin h → ℕ)) := by
    intro x hx y hy hxy
    exact gVal_inj hb' x y (fun j => (hv x hx j).1) (fun j => (hv y hy j).1) hxy
  have hv' (x : Fin h → ℕ) (hx : x ∈ box) :
      val x < X ∧ 0 ≤ N + eps * (val x : ℤ) ∧
        N + eps * (val x : ℤ) < (X:ℤ) ∧ val x % b = x j₀ := by
    have hx' : ∀ j, x j < b := fun j => (hv x hx j).1
    have hmod := gVal_mod (lt_of_lt_of_le (by decide : 0 < 2) hh) x hx'
    have hy : 0 ≤ (val x:ℤ) - T ∧ (val x:ℤ) - T < X :=
      geo_shift x a (fun j => (hv x hx j).2)
    refine ⟨gVal_lt x hx',?_,?_,hmod⟩ <;> dsimp only [N] <;>
      rcases heps with he|he <;> norm_num [he] <;> omega
  refine ⟨?_,hrho1,hrho2,hvol,hvol',hi,hv'⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < box.card by exact_mod_cast hDp)
  obtain ⟨hx1,hx2,hx3,_⟩ := hv' x hx
  rcases heps with he|he <;> simp only [he,one_mul,neg_one_mul] at hx2 hx3 <;> omega

end Pc4

namespace Pc4
open Finset Real

private theorem ap_wmod {b u p : ℕ} {eps N : ℤ} (hu : p % b = u) :
    u.Coprime b ∧ Int.gcd (N + eps * u) (b:ℤ) = 1 ↔
      p.Coprime b ∧ (N + eps * p).natAbs.Coprime b := by
  have hmod : p ≡ u [MOD b] := by rw [← hu]; exact (Nat.mod_mod p b).symm
  have hm : (N + eps * p) % (b:ℤ) = (N + eps * u) % (b:ℤ) := by
    rw [Int.add_emod,Int.add_emod N (eps * (u:ℤ)),Int.mul_emod,Int.mul_emod eps (u:ℤ),
      ← Int.natCast_emod, ← Int.natCast_emod,show p % b = u % b from hmod]
  have hg : Int.gcd (N + eps * p) (b:ℤ) = Int.gcd (N + eps * u) (b:ℤ) := by
    rw [← Int.gcd_emod, hm, Int.gcd_emod]
  rw [← hg]
  unfold Nat.Coprime
  rw [hmod.gcd_eq]
  rfl

set_option maxHeartbeats 500000 in
theorem ap_split {b X h : ℕ} {N eps : ℤ} {A c : ℝ}
    (T : Fin h → Finset ℕ) (j₀ : Fin h) (v : (Fin h → ℕ) → ℕ)
    (he : eps = -1 ∨ eps = 1) (hA : 0 < A) :
    let U := (T j₀).filter (fun u : ℕ => u.Coprime b ∧ Int.gcd (N + eps * u) (b:ℤ) = 1)
    let q := Fintype.piFinset T
    let R := fun u : ℕ => Fintype.piFinset (fun j : Fin h => if j = j₀ then {u} else T j)
    let ρ := (U.card:ℝ) / ((T j₀).card:ℝ)
    let M := ρ * ((b:ℝ)/b.totient) * q.card
    let L := log (X:ℝ)
    0 < ρ → (∀ x ∈ q, v x % b = x j₀) →
    (∀ u ∈ U, ∀ a : ℤ,
      (∑ d ∈ mods X (a.natAbs*b), |(∑ x ∈ (R u).filter
        (fun x => (d:ℤ) ∣ ((v x:ℤ) - a)), primeW (v x)) -
        ((b:ℝ)/b.totient) * (((R u).card:ℝ) / d.totient)|) ≤
          A * ((R u).card:ℝ) * exp (-c * sqrt L)) →
    (∑ d ∈ mods X (N.natAbs*b), |(∑ x ∈ q.filter (fun x => (v x).Coprime b ∧
      (N + eps * v x).natAbs.Coprime b ∧ d ∣ (N + eps * v x).natAbs), primeW (v x)) -
      M / d.totient|) ≤ A * (q.card:ℝ) * exp (-c * sqrt L) := by
  classical
  intro U q R ρ M L hr hv hap
  have hm : 0 < ((T j₀).card:ℝ) := by
    by_contra! hn
    have hn' := le_antisymm hn (Nat.cast_nonneg _)
    simp [ρ,hn'] at hr
  have hu : ρ ≤ 1 := (div_le_one hm).mpr (by exact_mod_cast card_filter_le (T j₀) _)
  have hCard (u : ℕ) : (R u).card * (T j₀).card = q.card := by
    unfold R q
    rw [Fintype.card_piFinset,Fintype.card_piFinset,
      ← prod_erase_mul _ _ (mem_univ j₀),
      ← prod_erase_mul univ (fun j => (T j).card) (mem_univ j₀)]
    simp only [ite_true,card_singleton,mul_one]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    rw [ite_eq_right (mem_erase.mp hj).1]
  have hmass : (∑ u ∈ U, ((R u).card:ℝ)) = ρ * q.card := by
    apply mul_right_cancel₀ hm.ne'
    rw [sum_mul,show ρ = (U.card:ℝ) / ((T j₀).card:ℝ) from rfl,mul_right_comm,
      div_mul_cancel₀ _ hm.ne']
    simp_rw [← Nat.cast_mul,hCard,sum_const,nsmul_eq_mul]
    rw [Nat.cast_mul]
  have hR (u) (hu : u ∈ U) : R u = q.filter (fun x => x j₀ = u) := by
    ext x
    simp only [R,q,mem_filter,Fintype.mem_piFinset]
    constructor
    · intro hx
      have hx0 : x j₀ = u := by simpa using hx j₀
      refine ⟨fun j => ?_, hx0⟩
      by_cases hj : j = j₀
      · rw [hj,hx0]
        exact (mem_filter.mp hu).1
      simpa [hj] using hx j
    · rintro ⟨h1,h2⟩ j
      split
      next hj => simp [hj,h2]
      next => exact h1 j
  let a := -eps*N
  have ha : a.natAbs = N.natAbs := by rcases he with e|e <;> simp [a,e]
  have hdvd (d p : ℕ) : ((d:ℤ) ∣ ((p:ℤ) - a)) ↔ d ∣ (N + eps * p).natAbs := by
    rw [← Int.natCast_dvd_natCast,Int.natCast_natAbs,dvd_abs]
    rcases he with e|e
    · rw [show (p:ℤ) - a = -(N + eps * p) by unfold a; rw [e]; ring,dvd_neg]
    · rw [show (p:ℤ) - a = N + eps * p by unfold a; rw [e]; ring]
  let errU (u d : ℕ) := (∑ x ∈ (R u).filter (fun x => (d:ℤ) ∣ ((v x:ℤ) - a)), primeW (v x)) -
        ((b:ℝ)/b.totient) * (((R u).card:ℝ) / d.totient)
  have splitEq (d : ℕ) : (∑ x ∈ q.filter (fun x => (v x).Coprime b ∧
      (N + eps * v x).natAbs.Coprime b ∧ d ∣ (N + eps * v x).natAbs), primeW (v x)) -
      M / d.totient = ∑ u ∈ U, errU u d := by
    unfold errU
    rw [sum_sub_distrib,← mul_sum,← sum_div,hmass]
    congr 1
    · let p := fun x => (d:ℤ) ∣ ((v x:ℤ)-a)
      have eq (u) (hu : u ∈ U) : (R u).filter p =
          (q.filter p).filter (fun x => x j₀ = u) := by rw [hR u hu,filter_comm]
      rw [sum_congr rfl (fun u hu => congrArg
        (fun s => ∑ x ∈ s, primeW (v x)) (eq u hu)),
        sum_fiberwise_eq_sum_filter,filter_filter]
      apply sum_congr _ (fun _ _ => rfl)
      apply filter_congr
      intro x hx
      have hmem : x j₀ ∈ T j₀ := Fintype.mem_piFinset.mp hx j₀
      simp only [p,hdvd,U,mem_filter,hmem,true_and,ap_wmod (hv x hx)]
      tauto
    · unfold M
      ring
  simp_rw [splitEq]
  refine (sum_le_sum (fun d _ => abs_sum_le_sum_abs (fun u => errU u d) U)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (g:=fun u => A * ((R u).card:ℝ) * exp (-c * sqrt L)) (fun u hu => ?_)).trans ?_
  · have ht := hap u hu a
    rw [ha] at ht
    exact ht
  rw [← sum_mul,← mul_sum,hmass]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (Nat.cast_nonneg _) hu) hA.le) (exp_pos _).le

end Pc4

namespace Pc4
open Finset Real

private theorem ap_prime_card (B b X : ℕ) (hb : 100 ≤ b) (hx : 1 < X)
    (hp : 0 < B) (hu : B ≤ 2*X*b) :
    (B.primeFactors.card:ℝ) ≤ 3*((b:ℝ)+log X) := by
  have hb' : (100:ℝ) ≤ b := by exact_mod_cast hb
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  have hp' : (0:ℝ) < b := by linarith
  have h0 : (2:ℕ)^B.primeFactors.card ≤ B := by
    rw [← prod_const]
    exact (prod_le_prod (s:=B.primeFactors) (fun p h => (Nat.prime_of_mem_primeFactors h).two_le)).trans
      (Nat.le_of_dvd hp (Nat.prod_primeFactors_dvd B))
  have h1 : (2:ℝ)^B.primeFactors.card ≤ 2*X*b := by exact_mod_cast h0.trans hu
  have h2 := log_le_log (by positivity) h1
  rw [log_pow,log_mul (by positivity) hp'.ne',log_mul (by norm_num) (by positivity)] at h2
  have h3 := Real.log_le_sub_one_of_pos hp'
  have h4 := Real.log_nonneg hx'.le
  nlinarith only [h2,h3,h4,hb',Real.log_two_gt_d9,Real.log_two_lt_d9,
    mul_le_mul_of_nonneg_right (le_of_lt Real.log_two_gt_d9) (Nat.cast_nonneg B.primeFactors.card)]

variable {α : Type} {q : Finset α} {v y : α → ℕ} {X b B : ℕ}

private theorem ap_excep (hv : Set.InjOn v (q:Set α)) (hy : Set.InjOn y (q:Set α))
    (hb : 100 ≤ b) (hx : 1 < X) (hp : 0 < B) (hu : B ≤ 2*X*b) :
    let E := 100 * ((b:ℝ) + log X)^3
    let C := (q.filter (fun x => v x ∈ B.primeFactors ∨ y x ≤ b)).card
    (C:ℝ) ≤ E ∧ (C:ℝ)*log X ≤ E := by
  classical
  intro E C
  have cv : (q.filter (fun x => v x ∈ B.primeFactors)).card ≤ B.primeFactors.card :=
    card_le_card_of_injOn v (fun _ hx => (mem_filter.mp hx).2)
      (hv.mono fun _ hx => (mem_filter.mp hx).1)
  have cy : (q.filter (fun x => y x ≤ b)).card ≤ (Iic b).card :=
    card_le_card_of_injOn y (fun _ hx => mem_Iic.mpr (mem_filter.mp hx).2)
      (hy.mono fun _ hx => (mem_filter.mp hx).1)
  rw [Nat.card_Iic] at cy
  have hC : C ≤ B.primeFactors.card + (b+1) := by
    rw [show C = ((q.filter (fun x => v x ∈ B.primeFactors)) ∪
      (q.filter (fun x => y x ≤ b))).card by simp only [C,filter_or]]
    exact (card_union_le _ _).trans (Nat.add_le_add cv cy)
  have hC' : (C:ℝ) ≤ B.primeFactors.card + ((b:ℝ)+1) := by exact_mod_cast hC
  have hb' : (100:ℝ) ≤ b := by exact_mod_cast hb
  have hL : 0 ≤ log (X:ℝ) := log_nonneg (by exact_mod_cast hx.le)
  let t := (b:ℝ)+log X
  have ht : 1 ≤ t := by unfold t; linarith
  have hC'' : (C:ℝ) ≤ 100*t := by
    unfold t
    linarith only [hC',ap_prime_card B b X hb hx hp hu,hb',hL]
  have hsq : t^2 ≤ t^3 := pow_le_pow_right₀ ht (by norm_num)
  have ht2 : t ≤ t^2 := by nlinarith
  have hg : log (X:ℝ) ≤ t := by unfold t; linarith
  have hmul := mul_le_mul hC'' hg hL (by linarith)
  change (C:ℝ) ≤ 100*t^3 ∧ (C:ℝ)*log X ≤ 100*t^3
  constructor <;> linarith

private theorem ap_small (hv : Set.InjOn v (q:Set α)) {Z : ℝ} (hz : 0 ≤ Z) :
    ((q.filter (fun x => 0 < v x ∧ (v x:ℝ) ≤ Z)).card:ℝ) ≤ Z := by
  have hcard : (q.filter (fun x => 0 < v x ∧ (v x:ℝ) ≤ Z)).card ≤
      (Icc 1 ⌊Z⌋₊).card := by
    apply card_le_card_of_injOn v _ (hv.mono fun _ hx => (mem_filter.mp hx).1)
    intro x hx
    have h := (mem_filter.mp hx).2
    exact mem_Icc.mpr ⟨h.1,(Nat.le_floor_iff hz).mpr h.2⟩
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at hcard
  exact (Nat.le_floor_iff hz).mp hcard

private theorem ap_primeW {v X : ℕ} (hx : 1 < X) (hv : v < X) :
    0 ≤ primeW v ∧ primeW v ≤ log X := by
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  unfold primeW
  split
  next hp =>
    have hv' : (1:ℝ) < v := by exact_mod_cast hp.one_lt
    exact ⟨log_nonneg hv'.le,log_le_log (by linarith) (by exact_mod_cast hv.le)⟩
  next => exact ⟨le_rfl, log_nonneg hx'.le⟩


private theorem ap_pair {Z E : ℝ} {bad : α → Prop} [DecidablePred bad]
    (hv : Set.InjOn v (q:Set α)) (hy : Set.InjOn y (q:Set α))
    (hb : 100 ≤ b) (hz : 1 < Z)
    (hbad : ((q.filter bad).card:ℝ) ≤ E) (hclear : ∀ x ∈ q, ¬ bad x → b < y x)
    (hw : ∀ x ∈ q, 0 ≤ primeW (v x)) (a : ℕ → ℝ)
    (hwa : ∀ x ∈ q, a (y x) = primeW (v x)) :
    let S := q.filter (fun x => (v x).Prime ∧ (y x).Coprime b ∧ ¬ bad x)
    ((q.filter (fun x => (v x).Prime ∧ 2 ≤ y x ∧ (y x).Prime)).card:ℝ) ≤
      2 * Z + E + smass (S.image y) a B Z 1 / log Z := by
  intro S
  let ok := fun n : ℕ => ∀ p ∈ oddPr B Z, ¬p ∣ n
  let small := fun p : ℕ => 0 < p ∧ (p:ℝ) ≤ Z
  let paid := fun x => x ∈ S ∧ ok (y x)
  have hz' : 0 < Z := by linarith
  have hl := log_pos hz
  classical
  have hsum : smass (S.image y) a B Z 1 = ∑ x ∈ q, if paid x then primeW (v x) else 0 := by
    have heq : sift ((S.image y).filter (fun n => 1 ∣ n)) B Z = (q.filter paid).image y := by
      have he : q.filter paid = S.filter (fun x => ok (y x)) := by
        ext x
        simp only [paid,S,mem_filter]
        tauto
      simp only [one_dvd,filter_true,sift,he,filter_image,ok]
    rw [smass,heq,sum_image (hy.mono fun _ hx => (mem_filter.mp hx).1),← sum_filter]
    exact sum_congr rfl fun x hx => hwa x (mem_filter.mp hx).1
  rw [hsum]
  have hpt (x) (hx : x ∈ q) :
      (if (v x).Prime ∧ 2 ≤ y x ∧ (y x).Prime then (1:ℝ) else 0) ≤
      (if small (v x) then 1 else 0) + (if small (y x) then 1 else 0) +
      (if bad x then 1 else 0) + (if paid x then primeW (v x) else 0) / log Z := by
    have h0 : 0 ≤ (if paid x then primeW (v x) else 0) / log Z :=
      div_nonneg (ite_nonneg (hw x hx) le_rfl) hl.le
    have hv0 : (0:ℝ) ≤ (if small (v x) then 1 else 0) := by split <;> norm_num
    have hy0 : (0:ℝ) ≤ (if small (y x) then 1 else 0) := by split <;> norm_num
    have hb0 : (0:ℝ) ≤ (if bad x then 1 else 0) := by split <;> norm_num
    split
    next h =>
      by_cases hvx : small (v x)
      · rw [ite_eq_left hvx]
        linarith
      by_cases hyx : small (y x)
      · rw [ite_eq_left hyx]
        linarith
      by_cases hbx : bad x
      · rw [ite_eq_left hbx]
        linarith
      have hvc : Z < (v x:ℝ) := lt_of_not_ge fun h' => hvx ⟨h.1.pos,h'⟩
      have hyc : Z < (y x:ℝ) := lt_of_not_ge fun h' => hyx ⟨h.2.2.pos,h'⟩
      have hok : paid x := by
        refine ⟨mem_filter.mpr ⟨hx,h.1,h.2.2.coprime_iff_not_dvd.mpr ?_,hbx⟩,?_⟩
        · intro hd
          exact (hclear x hx hbx).not_ge (Nat.le_of_dvd (by omega) hd)
        intro p hp hd
        have heq := (Nat.prime_dvd_prime_iff_eq (mem_filter.mp hp).2.1 h.2.2).mp hd
        have hp' : (p:ℝ) < Z := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hp).1)
        subst p
        exact hp'.not_ge hyc.le
      have hh : 1 ≤ primeW (v x) / log Z := by
        rw [primeW,ite_eq_left h.1]
        exact (one_le_div hl).mpr (log_le_log hz' hvc.le)
      rw [ite_eq_left hok]
      linarith
    next => linarith
  have hh := sum_le_sum hpt
  simp only [sum_add_distrib,← sum_div] at hh
  have eq (p : α → Prop) [DecidablePred p] :
      (∑ x ∈ q, if p x then (1:ℝ) else 0) = (q.filter p).card := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [eq,eq,eq,eq] at hh
  refine hh.trans (add_le_add_left ?_ _)
  have h1 : ((q.filter (fun x => small (v x))).card:ℝ) ≤ Z := ap_small hv hz'.le
  have h2 : ((q.filter (fun x => small (y x))).card:ℝ) ≤ Z := ap_small hy hz'.le
  linarith only [h1,h2,hbad]

private theorem ap_droperr {L E : ℝ} {bad : α → Prop} [DecidablePred bad]
    (hy : Set.InjOn y (q:Set α)) (hw : ∀ x ∈ q, 0 ≤ primeW (v x) ∧ primeW (v x) ≤ L)
    (hbad : ((q.filter bad).card:ℝ)*L ≤ E) (a : ℕ → ℝ)
    (hwa : ∀ x ∈ q, a (y x) = primeW (v x))
    (P : α → Prop) [DecidablePred P] (T : ℕ → Prop) [DecidablePred T]
    (hP : ∀ x ∈ q, (v x).Prime → ¬ bad x → (P x ↔ (y x).Coprime b ∧ T (y x))) :
    let S := q.filter (fun x => (v x).Prime ∧ (y x).Coprime b ∧ ¬ bad x)
    |(∑ x ∈ q.filter P, primeW (v x)) - ∑ n ∈ (S.image y).filter T, a n| ≤ E := by
  intro S
  rw [filter_image,sum_image (hy.mono fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).1)]
  rw [filter_filter,sum_filter,sum_filter,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he : (∑ x ∈ q, if bad x then L else 0) ≤ E := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact hbad
  refine le_trans (sum_le_sum ?_) he
  intro x hx
  obtain ⟨hn,hu⟩ := hw x hx
  rw [hwa x hx]
  by_cases h : bad x
  · simp only [h,not_true_eq_false,and_false,false_and,ite_false,ite_true,sub_zero]
    split
    · rwa [abs_of_nonneg hn]
    · rw [abs_zero]
      exact hn.trans hu
  by_cases hp : (v x).Prime
  · simp [h,hp,hP x hx hp h]
  · simp [h,hp,primeW]

set_option maxHeartbeats 900000 in
theorem ap_trim {N eps : ℤ} {M R : ℝ}
    (hv : Set.InjOn v (q:Set α)) (hb : 100 ≤ b) (hx : 1 < X)
    (he : eps = -1 ∨ eps = 1) (hn : N ≠ 0) (hu : N.natAbs ≤ 2*X)
    (hr : ∀ x ∈ q, v x < X ∧ 0 ≤ N + eps * v x ∧ N + eps * v x < (X:ℤ)) :
    let B := N.natAbs*b
    let w := fun x => N + eps * v x
    let y := fun x => (w x).natAbs
    let L := log (X:ℝ)
    let E := 100 * ((b:ℝ) + L)^3
    let Z := zed X
    let G := ∑ x ∈ q, if 0 < w x ∧ (y x).Coprime b ∧ Squarefree (y x)
                           then primeW (v x) else 0
    let F := q.filter (fun x => (v x).Prime ∧ 1 < w x ∧ Squarefree (y x) ∧
      (∀ p ∈ (y x).primeFactors, Z ≤ (p:ℝ)) ∧
      (y x).factorization.sum (fun _ k => k) ≤ 4)
    let Rpair := (q.filter (fun x => (v x).Prime ∧ 2 ≤ w x ∧ (y x).Prime)).card
    (∑ d ∈ mods X B, |(∑ x ∈ q.filter (fun x => (v x).Coprime b ∧
      (y x).Coprime b ∧ d ∣ y x), primeW (v x)) - M / d.totient|) ≤ R →
    ∃ (I : Finset ℕ) (a : ℕ → ℝ),
      (∀ n ∈ I, 1 < n ∧ n ≤ X ∧ n.Coprime B ∧ 0 ≤ a n ∧ a n ≤ L) ∧
      totErr X B I a M ≤ R + (X:ℝ)^lev * E ∧
      |G - ∑ n ∈ I.filter Squarefree, a n| ≤ E ∧
      (p4 X I).card ≤ F.card ∧
      (Rpair:ℝ) ≤ 2 * Z + E + smass I a B Z 1 / log Z := by
  intro B w y L E Z G F Rpair hap
  have hyz (x) (hx : x ∈ q) : (y x:ℤ) = w x := Int.natAbs_of_nonneg (hr x hx).2.1
  have hvy (x) (hx : x ∈ q) : (N - (y x:ℤ)).natAbs = v x := by
    rw [hyz x hx]
    rcases he with e|e <;> simp [w,e]
  have hy : Set.InjOn y (q:Set α) := by
    intro x hx x' hx' he
    exact hv hx hx' (by rw [← hvy x hx,← hvy x' hx',he])
  have hB : 0 < B := Nat.mul_pos (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hn)) (by omega)
  let bad := fun x => v x ∈ B.primeFactors ∨ y x ≤ b
  let S := q.filter (fun x => (v x).Prime ∧ (y x).Coprime b ∧ ¬ bad x)
  let a := fun n : ℕ => primeW (N - (n:ℤ)).natAbs
  let I := S.image y
  have hwa (x) (hx : x ∈ q) : a (y x) = primeW (v x) := congrArg primeW (hvy x hx)
  have hw (x) (hx' : x ∈ q) : 0 ≤ primeW (v x) ∧ primeW (v x) ≤ L :=
    ap_primeW hx (hr x hx').1
  have hclear (x) (_ : x ∈ q) (hgood : ¬ bad x) : b < y x :=
    lt_of_not_ge fun h => hgood (Or.inr h)
  have hcop (x) (hp : (v x).Prime) (hgood : ¬ bad x) :
      (v x).Coprime N.natAbs ∧ (v x).Coprime b := by
    apply Nat.coprime_mul_iff_right.mp
    exact hp.coprime_iff_not_dvd.mpr (fun hd => hgood
      (Or.inl (Nat.mem_primeFactors.mpr ⟨hp,hd,hB.ne'⟩)))
  have hbad : ((q.filter bad).card:ℝ) ≤ E ∧ ((q.filter bad).card:ℝ)*L ≤ E :=
    ap_excep hv hy hb hx hB (Nat.mul_le_mul_right b hu)
  have hz : 1 < Z := Real.one_lt_rpow (by exact_mod_cast hx) (by unfold z0; norm_num)
  refine ⟨I,a,?_,?_,?_,?_,?_⟩
  · intro n h
    obtain ⟨x,hs,rfl⟩ := mem_image.mp h
    obtain ⟨hx',hp,hcb,hg⟩ := mem_filter.mp hs
    have hys := hclear x hx' hg
    have hyx := (hr x hx').2.2
    rw [← show w x = N + eps * v x from rfl, ← hyz x hx'] at hyx
    rw [hwa x hx']
    refine ⟨by omega,by omega,Nat.Coprime.mul_right ?_ hcb,hw x hx'⟩
    have hgc := (hcop x hp hg).1
    change (v x).gcd N.natAbs = 1 at hgc
    rw [← hvy x hx'] at hgc
    change Int.gcd (N - (y x:ℤ)) N = 1 at hgc
    rw [show N - (y x:ℤ) = -(y x:ℤ) + N by ring,Int.gcd_add_self_left,Int.gcd_def,
      Int.natAbs_neg,Int.natAbs_natCast] at hgc
    exact hgc
  · let r := fun d : ℕ => |(∑ x ∈ q.filter (fun x => (v x).Coprime b ∧
      (y x).Coprime b ∧ d ∣ y x), primeW (v x)) - M / d.totient|
    have hd (d) : err I a M d ≤ r d + E := by
      have herr := ap_droperr (b:=b) hy hw hbad.2 a hwa (fun x => (v x).Coprime b ∧
        (y x).Coprime b ∧ d ∣ y x) (fun n => d ∣ n)
        (fun x _ hp hg => and_iff_right (hcop x hp hg).2)
      unfold err
      rw [abs_sub_comm]
      refine (abs_sub_le _ (∑ x ∈ q.filter (fun x => (v x).Coprime b ∧ (y x).Coprime b ∧
        d ∣ y x), primeW (v x)) _).trans ?_
      rw [abs_sub_comm (M/_)]
      exact add_le_add le_rfl herr
    have hmod : ((mods X B).card:ℝ) ≤ (X:ℝ)^lev := by
      have he : (mods X B).card ≤ (Icc 1 ⌊(X:ℝ)^lev⌋₊).card := card_filter_le _ _
      simp only [Nat.card_Icc,Nat.add_sub_cancel] at he
      exact (Nat.le_floor_iff (by positivity)).mp he
    unfold totErr
    refine (sum_le_sum (fun d _ => hd d)).trans ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    exact add_le_add hap (mul_le_mul_of_nonneg_right hmod
      (le_trans (Nat.cast_nonneg _) hbad.1))
  · unfold G
    rw [← sum_filter]
    refine ap_droperr (b:=b) hy hw hbad.2 a hwa _ Squarefree ?_
    intro x h _ hg
    have h0 : 0 < w x := by rw [← hyz x h]; have := hclear x h hg; omega
    exact and_iff_right h0
  · rw [p4,show I = S.image y from rfl,filter_image]
    refine card_image_le.trans (card_le_card ?_)
    intro x hx'
    obtain ⟨hs,hp⟩ := mem_filter.mp hx'
    obtain ⟨hx',hp',_,hg⟩ := mem_filter.mp hs
    have h1 : 1 < w x := by rw [← hyz x hx']; have := hclear x hx' hg; omega
    exact mem_filter.mpr ⟨hx',hp',h1,hp⟩
  · have heq : Rpair = (q.filter (fun x => (v x).Prime ∧ 2 ≤ y x ∧ (y x).Prime)).card := by
      unfold Rpair
      apply congrArg Finset.card
      refine filter_congr (fun x h => ?_)
      rw [← hyz x h]
      norm_cast
    rw [heq]
    exact ap_pair (B:=B) hv hy hb hz hbad.1 hclear (fun x h => (hw x h).1) a hwa

end Pc4

namespace Pc4
open Finset Real
set_option maxHeartbeats 700000 in
theorem ap_conv {b dstep K H : ℕ} {A c : ℝ}
    (hbase : (100 ≤ b ∧ dstep = 1 ∧ K = 1) ∨
      (101 ≤ b ∧ Odd b ∧ dstep = 2 ∧ K = 1) ∨
      (4001 ≤ b ∧ Odd b ∧ dstep = 2 ∧ 2 ≤ K ∧ K ≤ b / 50))
    (hH : 2 ≤ H) (hA : 0 < A) (_hc : 0 < c) (h : APhyp b dstep K H A c) :
    ApConv b dstep K H A c := by
  classical
  intro m σ ℓ r eps hh hpos hs hr hl he j₀ dig lo hi T X N m₀ good ρ hn _ hρ box val D L p4_set R_pair G B M E Z
  have hb : 100 ≤ b := by omega
  have hx : 1 < X := one_lt_pow₀ (by omega : 1 < b) hpos.ne'
  obtain ⟨hu,hρl,hρu,hD₁,hD₂,hv,hy⟩ :=
    ap_geom σ ℓ r eps hbase (hH.trans hh) hpos hs hr hl he hρ
  refine ⟨hu,hρl,hρu,hD₁,hD₂,?_⟩
  refine ap_trim (N:=N) (M:=M) (R:=A*(D:ℝ)*exp (-c*sqrt L)) hv hb hx he hn hu
    (fun x hx => ⟨(hy x hx).1,(hy x hx).2.1,(hy x hx).2.2.1⟩) ?_
  refine ap_split (b:=b) (X:=X) (N:=N) (c:=c) (fun j => Icc (lo j) (hi j)) j₀ val
    he hA hρ (fun x hx => (hy x hx).2.2.2) ?_
  intro u hu a
  obtain ⟨h1,h2⟩ := mem_filter.mp hu
  exact h m σ ℓ r u a hh hpos hs hr hl (mem_Icc.mp h1).1 (mem_Icc.mp h1).2 h2.1
end Pc4
