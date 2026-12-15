import Conjectures.OddPerfect.RedASoleHubAndWindow.RedAOneStep

/-!
An exact coprime repair by the least square multiple of s and any finite
collection of distinct fresh prime squares. Only the indicated hypotheses
are used. In particular no analytic hypothesis is needed.
-/
namespace RedAMulti
open Finset RedAOneStep
open scoped Classical
noncomputable section

def sig (x : ℕ) := x.divisors.sum id
def phi (p : ℕ) := p^2+p+1
def rows (Z : Finset ℕ) := ∏ p ∈ Z, phi p
def squares (Z : Finset ℕ) := ∏ p ∈ Z, p^2
def oddSet (s : ℕ) := s.primeFactors.filter fun p => Odd (s.factorization p)
def residual (s : ℕ) := ∏ p ∈ oddSet s, p
def negPart (x : ℕ) :=
  x.factorization.prod (fun p e => if p % 3 = 2 then p^e else 1)

structure Seed (j n r s : ℕ) : Prop where
  hj : 3 ≤ j
  hn : 0 < n
  hr : r.Prime
  hjr : j < r
  hrn : r ∣ n
  hs : 0 < s
  cop : s.Coprime n
  rough : ∀ q ∈ s.primeFactors, j < q
  balance : sig n = 2*(n/r)*s

def Fresh (n s : ℕ) (Z : Finset ℕ) : Prop :=
  ∀ p ∈ Z, Nat.Prime p ∧ 3 < p ∧ Nat.Coprime p (n*s)

def Closed (n s : ℕ) (Z : Finset ℕ) : Prop :=
  (n*(sqCover s * squares Z)).Perfect

def Room (j r s : ℕ) : Prop :=
  20*j*sig (sqCover s)*s + s*sqCover s ≤ 20*j*r*sqCover s

variable {j n r s a b p q : ℕ} {Z W : Finset ℕ}

theorem sig_mul (h : a.Coprime b) : sig (a*b) = sig a * sig b :=
  Nat.Coprime.sum_divisors_mul h

theorem sig_pos (h : 0 < a) : 0 < sig a := by
  have he : sig a = ArithmeticFunction.sigma 1 a := by simp [sig, ArithmeticFunction.sigma_apply]
  rw [he]
  exact ArithmeticFunction.sigma_pos 1 a h.ne'

theorem cover_pos (s : ℕ) : 0 < sqCover s :=
  prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem cover_eq (hs : 0 < s) : sqCover s = s * residual s := by
  unfold sqCover residual oddSet
  rw [prod_filter]
  have aux : ∀ p ∈ s.primeFactors,
      p^(2*((s.factorization p+1)/2)) =
      p^s.factorization p * (if Odd (s.factorization p) then p else 1) := by
    intro p _
    by_cases h : Odd (s.factorization p)
    · rw [ite_eq_left h, ← pow_succ]
      obtain ⟨k,hk⟩ := h
      congr 1
      omega
    · rw [ite_eq_right h, mul_one]
      have := Nat.not_odd_iff_even.mp h
      obtain ⟨k,hk⟩ := this
      congr 1
      omega
  rw [prod_congr rfl aux, prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hs.ne']

theorem residual_pos (s : ℕ) : 0 < residual s :=
  prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos

theorem residual_dvd (s : ℕ) : residual s ∣ s :=
  (prod_dvd_prod_of_subset (oddSet s) s.primeFactors (fun x => x)
    (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd s)

theorem squares_pos (f : Fresh n s Z) : 0 < squares Z :=
  prod_pos fun p hp => pow_pos (f p hp).1.pos _

theorem rows_pos (Z : Finset ℕ) : 0 < rows Z :=
  prod_pos fun _ _ => Nat.succ_pos _

theorem normalized (d : Seed j n r s) (f : Fresh n s Z) (c : Closed n s Z) :
    sig (sqCover s) * rows Z = (r*residual s)*squares Z := by
  have hnb : n.Coprime (sqCover s) :=
    Nat.Coprime.prod_right fun _ hq =>
      (d.cop.symm.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hq)).pow_right _
  have hnz : n.Coprime (squares Z) :=
    Nat.Coprime.prod_right fun p hp =>
      ((Nat.coprime_mul_iff_right.mp (f p hp).2.2).1.symm).pow_right _
  have hbz : (sqCover s).Coprime (squares Z) := by
    apply Nat.Coprime.prod_right
    intro p hp
    have hps := (Nat.coprime_mul_iff_right.mp (f p hp).2.2).2
    exact (Nat.Coprime.prod_left fun _ hq =>
      (hps.symm.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hq)).pow_left _).pow_right _
  have hsig : sig (squares Z) = rows Z := sigma_squares fun p hp => (f p hp).1
  have he : sig (n*(sqCover s * squares Z)) = 2*(n*(sqCover s * squares Z)) :=
    (Nat.perfect_iff_sum_divisors_eq_two_mul c.2).mp c
  rw [sig_mul (hnb.mul_right hnz),sig_mul hbz,hsig,d.balance] at he
  have hnq := Nat.div_pos (Nat.le_of_dvd d.hn d.hrn) d.hr.pos
  have hs := d.hs
  apply mul_left_cancel₀ (show 2*(n/r)*s ≠ 0 by positivity)
  rw [he]
  conv_lhs => rw [cover_eq d.hs, ← Nat.div_mul_cancel d.hrn]
  ring

theorem phi_three (hp : p % 3 = 1) : 3 ∣ phi p := by
  have h : p = 3*(p/3)+1 := by omega
  refine ⟨3*(p/3)^2 + 3*(p/3) + 1, ?_⟩
  unfold phi
  conv_lhs => rw [h]
  ring

theorem avoid_three (d : Seed j n r s) (f : Fresh n s Z) (c : Closed n s Z) :
    ¬ 3 ∣ sig (sqCover s) * rows Z := by
  rw [normalized d f c]
  intro h
  have := d.hj
  rcases Nat.prime_three.dvd_mul.mp h with h|h
  · rcases Nat.prime_three.dvd_mul.mp h with h|h
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three d.hr).mp h
      have := d.hjr
      omega
    · have hh := d.rough 3 (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_three,h.trans (residual_dvd s),d.hs.ne'⟩)
      omega
  · obtain ⟨p,hp,h3⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (f p hp).1).mp
      (Nat.prime_three.dvd_of_dvd_pow h3)
    have := (f p hp).2.1
    omega

theorem inert (hp : p.Prime) (hl : 3 < p) (h : ¬3 ∣ phi p) : p % 3 = 2 := by
  have h0 : ¬3 ∣ p := fun hd => hl.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd)
  have h1 : p % 3 ≠ 1 := fun he => h (phi_three he)
  omega

theorem fresh_mod (d : Seed j n r s) (f : Fresh n s Z) (c : Closed n s Z)
    (hp : p ∈ Z) : p % 3 = 2 :=
  inert (f p hp).1 (f p hp).2.1 fun h =>
    avoid_three d f c (dvd_mul_of_dvd_right (h.trans (dvd_prod_of_mem phi hp)) _)

theorem no_cross (d : Seed j n r s) (f : Fresh n s Z) (c : Closed n s Z)
    (hp : p ∈ Z) (q : ℕ) : ¬ p ∣ phi q := by
  intro h
  have hd := hit_three (f p hp).1 (f p hp).2.1 (p := q) h
  exact avoid_three d f c (dvd_mul_of_dvd_right (dvd_trans (show 3 ∣ phi p from hd)
    (dvd_prod_of_mem phi hp)) _)

theorem neg_mul (ha : 0 < a) (hb : 0 < b) : negPart (a*b) = negPart a * negPart b := by
  unfold negPart
  rw [Nat.factorization_mul ha.ne' hb.ne']
  apply Finsupp.prod_add_index'
  · simp
  · intro p u v
    by_cases h : p % 3 = 2 <;> simp [h,pow_add]

theorem neg_dvd (ha : 0 < a) : negPart a ∣ a := by
  unfold negPart Finsupp.prod
  rw [Nat.support_factorization]
  refine dvd_trans ?_ (Nat.prod_primeFactors_pow_factorization ha.ne').symm.dvd
  apply prod_dvd_prod_of_dvd
  intro p _
  dsimp only
  split <;> simp

theorem neg_rows (Z : Finset ℕ) : negPart (rows Z) = 1 := by
  unfold negPart Finsupp.prod
  rw [Nat.support_factorization]
  apply prod_eq_one
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  apply ite_eq_right
  intro h
  obtain ⟨q,_,hq⟩ := (pp.prime.dvd_finsetProd_iff _).mp (Nat.dvd_of_mem_primeFactors hp)
  have h2 := pp.two_le
  have hlt : 3 < p := by
    by_contra! hle
    have he : p = 2 := by omega
    have hd : 2 ∣ q^2+q+1 := by subst p; exact hq
    have ho : 2 ∣ q^2+q := by
      rw [sq,← Nat.mul_succ]
      exact Nat.even_mul_succ_self q |>.two_dvd
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right ho).mp hd)
  have hd := hit_three (p := q) pp hlt hq
  have hmod : (p^2+p+1) % 3 = 1 := by
    rw [Nat.add_mod, Nat.add_mod (p^2) p, Nat.pow_mod, h]
  omega

theorem neg_squares (d : Seed j n r s) (f : Fresh n s Z) (c : Closed n s Z) :
    negPart (squares Z) = squares Z := by
  unfold negPart Finsupp.prod
  rw [Nat.support_factorization]
  refine (prod_congr rfl ?_).trans (Nat.prod_primeFactors_pow_factorization (squares_pos f).ne').symm
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  obtain ⟨q,hq,hd⟩ := (pp.prime.dvd_finsetProd_iff _).mp (Nat.dvd_of_mem_primeFactors hp)
  have hh := (Nat.prime_dvd_prime_iff_eq pp (f q hq).1).mp (pp.dvd_of_dvd_pow hd)
  exact ite_eq_left (fresh_mod d f c (hh.symm ▸ hq))

theorem projection (d : Seed j n r s) (f : Fresh n s Z) (c : Closed n s Z) :
    negPart (sig (sqCover s)) = negPart (r*residual s) * squares Z := by
  have he := congrArg negPart (normalized d f c)
  rwa [neg_mul (sig_pos (cover_pos s)) (rows_pos Z), neg_rows, mul_one,
    neg_mul (Nat.mul_pos d.hr.pos (residual_pos s)) (squares_pos f),neg_squares d f c] at he

theorem paid (d : Seed j n r s) (f : Fresh n s Z) (c : Closed n s Z) :
    squares Z ∣ sig (sqCover s) :=
  (dvd_trans (dvd_mul_left _ _) (projection d f c).symm.dvd).trans
    (neg_dvd (sig_pos (cover_pos s)))

theorem unique (d : Seed j n r s) (f : Fresh n s Z) (c : Closed n s Z)
    (g : Fresh n s W) (e : Closed n s W) : Z = W := by
  have he : squares Z = squares W :=
    mul_left_cancel₀ (Nat.pos_of_dvd_of_pos (neg_dvd (Nat.mul_pos d.hr.pos (residual_pos s)))
      (Nat.mul_pos d.hr.pos (residual_pos s))).ne'
       ((projection d f c).symm.trans (projection d g e))
  have sub {X Y : Finset ℕ} (hx : Fresh n s X) (hy : Fresh n s Y)
      (h : squares X = squares Y) : X ⊆ Y := by
    intro p hp
    have pp := (hx p hp).1
    have hd : p ∣ squares X :=
      dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) (dvd_prod_of_mem (fun q => q^2) hp)
    rw [h] at hd
    obtain ⟨q,hq,hpq⟩ := (pp.prime.dvd_finsetProd_iff _).mp hd
    exact ((Nat.prime_dvd_prime_iff_eq pp (hy q hq).1).mp (pp.dvd_of_dvd_pow hpq)).symm ▸ hq
  exact Subset.antisymm (sub f g he) (sub g f he.symm)
end
end RedAMulti

