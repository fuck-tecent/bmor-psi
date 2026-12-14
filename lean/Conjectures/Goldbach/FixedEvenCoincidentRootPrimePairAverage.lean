import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

open Finset Real

noncomputable section
namespace PrimeCollision

def D (s : Finset ℕ) : ℕ := ∏ l ∈ s, l
def W (s : Finset ℕ) : ℝ := ∏ l ∈ s, 5 / (l : ℝ)
def U (x : ℝ) := (Icc 5 ⌊x⌋₊).filter Nat.Prime
def J (x : ℝ) := (U x).powerset.filter fun s => (D s : ℝ)^2 ≤ x
def L : ℝ := 6^36

theorem wp (s : Finset ℕ) : 0 ≤ W s :=
  prod_nonneg fun l _ => by positivity

theorem dp {s : Finset ℕ} (h : ∀ l ∈ s, Nat.Prime l) : 0 < D s :=
  prod_pos fun l hl => (h l hl).pos

theorem dd {n : ℕ} {s : Finset ℕ} (h : s ⊆ n.primeFactors) : D s ∣ n :=
  dvd_trans (prod_dvd_prod_of_subset _ _ (fun l => l) h) (Nat.prod_primeFactors_dvd n)

theorem moddist {p q d : ℕ} (h : d ∣ Nat.dist p q) : q % d = p % d := by
  rcases le_total p q with h' | h'
  · rw [Nat.dist_eq_sub_of_le h'] at h
    exact ((Nat.modEq_iff_dvd' h').mpr h).symm
  · rw [Nat.dist_eq_sub_of_le_right h'] at h
    exact (Nat.modEq_iff_dvd' h').mpr h

theorem scale {n : ℕ} {R : Finset ℕ} (hn : 0 < n) (hR : R ⊆ n.primeFactors) :
    ((6:ℝ)^R.card)^2 ≤ L^2 * (n:ℝ) := by
  let A := R.filter (fun l => l ≤ 36)
  let B := R.filter (fun l => ¬l ≤ 36)
  have ha : A.card ≤ 36 := by
    have hsub : A ⊆ Icc 1 36 := by
      intro l hl
      obtain ⟨hl,hle⟩ := mem_filter.mp hl
      exact mem_Icc.mpr ⟨(Nat.mem_primeFactors.mp (hR hl)).1.pos, hle⟩
    simpa only [Nat.card_Icc] using card_le_card hsub
  have hb : (36:ℕ)^B.card ≤ n := by
    calc
      _ = ∏ _l ∈ B, (36:ℕ) := (prod_const _).symm
      _ ≤ D B := prod_le_prod fun l hl => le_of_not_ge (mem_filter.mp hl).2
      _ ≤ n := Nat.le_of_dvd hn (dd ((filter_subset _ _).trans hR))
  have hc : A.card + B.card = R.card := card_filter_add_card_filter_not (fun l => l ≤ 36)
  rw [← hc, pow_add, mul_pow]
  refine mul_le_mul ?_ ?_ (by positivity) (sq_nonneg L)
  · exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 6) ha) _
  · rw [← pow_mul, Nat.mul_comm, pow_mul, show (6:ℝ)^2 = 36 by norm_num]
    exact_mod_cast hb

theorem large {n : ℕ} {x : ℝ} {R : Finset ℕ}
    (hn : 0 < n) (hx : (n:ℝ) ≤ x) (hR : R ⊆ n.primeFactors) :
    (∑ s ∈ R.powerset with ¬(D s : ℝ)^2 ≤ x, W s) ≤ L := by
  have hsum : (∑ s ∈ R.powerset, ∏ _l ∈ s, (5:ℝ)) = 6^R.card := by
    rw [← prod_one_add (f := fun _ : ℕ => (5:ℝ)), prod_const]
    norm_num
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 6^R.card)
  rw [sum_mul]
  calc
    _ ≤ ∑ s ∈ R.powerset with ¬(D s : ℝ)^2 ≤ x, L * ∏ _l ∈ s, (5:ℝ) := by
      refine sum_le_sum fun s hs => ?_
      obtain ⟨hs, hd⟩ := mem_filter.mp hs
      have hdp : 0 < (D s : ℝ) := by
        exact_mod_cast dp (s:=s) fun l hl =>
          (Nat.mem_primeFactors.mp (hR (mem_powerset.mp hs hl))).1
      have hlt : (6:ℝ)^R.card ≤ L * D s := by
        have hL : 0 < L := by unfold L; positivity
        apply (sq_le_sq₀ (by positivity) (by positivity)).mp
        rw [mul_pow]
        exact (scale hn hR).trans
          (mul_le_mul_of_nonneg_left (hx.trans (le_of_not_ge hd)) (sq_nonneg L))
      unfold D at hdp
      rw [W, prod_div_distrib, ← Nat.cast_prod, div_mul_eq_mul_div, div_le_iff₀ hdp,
        mul_comm L, mul_assoc]
      exact mul_le_mul_of_nonneg_left hlt (prod_nonneg fun l _ => by norm_num)
    _ ≤ ∑ s ∈ R.powerset, L * ∏ _l ∈ s, (5:ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro i _ _
      exact mul_nonneg (by unfold L; positivity) (prod_nonneg fun _ _ => by norm_num)
    _ = _ := by rw [← mul_sum, hsum]

theorem pair {x : ℝ} {p q : ℕ} (hp : p ≤ ⌊x⌋₊) (hq : q ≤ ⌊x⌋₊)
    (hne : q ≠ p) (hx : 0 < x) :
    (∏ l ∈ (Nat.dist p q).primeFactors.filter (fun l => 5 ≤ l), (1 + 5/(l : ℝ))) ≤
      L + ∑ s ∈ J x, if q % D s = p % D s then W s else 0 := by
  let R := (Nat.dist p q).primeFactors.filter (fun l => 5 ≤ l)
  have hR : R ⊆ (Nat.dist p q).primeFactors := filter_subset _ _
  have hn : 0 < Nat.dist p q := by unfold Nat.dist; omega
  have hb : Nat.dist p q ≤ ⌊x⌋₊ := by unfold Nat.dist; omega
  have hsub : R ⊆ U x := by
    intro l hl
    obtain ⟨hl, h5⟩ := mem_filter.mp hl
    obtain ⟨hl, hd, _⟩ := Nat.mem_primeFactors.mp hl
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h5, (Nat.le_of_dvd hn hd).trans hb⟩, hl⟩
  rw [prod_one_add]
  change (∑ s ∈ R.powerset, W s) ≤ _
  rw [← sum_filter_add_sum_filter_not R.powerset (fun s => (D s : ℝ)^2 ≤ x), add_comm]
  refine add_le_add (large hn ((Nat.cast_le.mpr hb).trans (Nat.floor_le hx.le)) hR) ?_
  rw [← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => wp i)
  intro s hs
  obtain ⟨hs,hd⟩ := mem_filter.mp hs
  have h := mem_powerset.mp hs
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (h.trans hsub),hd⟩,
    moddist (dd (h.trans hR))⟩

def V (l : ℕ) : ℝ := 5 / (l:ℝ) / ((l-1:ℕ):ℝ)

theorem vp (l : ℕ) : 0 ≤ V l := by unfold V; positivity

theorem telescoping (x : ℝ) : (∑ l ∈ U x, V l) ≤ 5 := by
  let f : ℕ → ℝ := fun k => -(5 / ((k-1:ℕ):ℝ))
  have hsub : U x ⊆ Ico 2 (⌊x⌋₊+2) := by
    intro l hl
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hl).1
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  calc
    _ ≤ ∑ l ∈ Ico 2 (⌊x⌋₊+2), V l := sum_le_sum_of_subset_of_nonneg hsub fun l _ _ => vp l
    _ = ∑ l ∈ Ico 2 (⌊x⌋₊+2), (f (l+1) - f l) := by
      refine sum_congr rfl fun l hl => ?_
      have hh : (2:ℝ) ≤ l := by exact_mod_cast (mem_Ico.mp hl).1
      have h1 : 1 ≤ l := by have := (mem_Ico.mp hl).1; omega
      have h2 : 0 < (l:ℝ) := by linarith
      have h3 : 0 < (l:ℝ) - 1 := by linarith
      simp only [f,V,Nat.add_sub_cancel,Nat.cast_sub h1,Nat.cast_one]
      field_simp
      ring
    _ = f (⌊x⌋₊+2) - f 2 := sum_Ico_sub _ (by omega)
    _ ≤ 5 := by
      have h2 : f 2 = -5 := by norm_num [f]
      have h3 : f (⌊x⌋₊+2) ≤ 0 := neg_nonpos.mpr (by positivity)
      linarith

theorem euler (x : ℝ) :
    (∑ s ∈ J x, W s / ((D s).totient:ℝ)) ≤ exp 5 := by
  calc
    _ ≤ ∑ s ∈ (U x).powerset, W s / ((D s).totient:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun s _ _ =>
        div_nonneg (wp _) (by positivity)
    _ = ∑ s ∈ (U x).powerset, ∏ l ∈ s, V l := by
      refine sum_congr rfl fun s hs => ?_
      have h : ∀ l ∈ s, Nat.Prime l := fun l hl => (mem_filter.mp (mem_powerset.mp hs hl)).2
      have hpos : 0 < ∏ l ∈ s, l := dp h
      simp only [W, D, Nat.totient_eq_div_primeFactors_mul, Nat.primeFactors_prod h,
        Nat.div_self hpos, one_mul, Nat.cast_prod, V, prod_div_distrib]
    _ = ∏ l ∈ U x, (1 + V l) := (prod_one_add (U x)).symm
    _ ≤ ∏ l ∈ U x, exp (V l) := by
      apply prod_le_prod₀ (fun l _ => add_nonneg zero_le_one (vp l))
      intro l _
      rw [add_comm]
      exact add_one_le_exp _
    _ = exp (∑ l ∈ U x, V l) := (Real.exp_sum _ _).symm
    _ ≤ exp 5 := Real.exp_le_exp.mpr (telescoping x)

def BT : Prop := ∀ (x : ℝ) (d a : ℕ), 1 ≤ d → (d : ℝ) < x → a.Coprime d →
    (((Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ p % d = a % d)).card : ℝ) ≤
      2*x / ((d.totient : ℝ) * Real.log (x/(d : ℝ)))

def Y (x : ℝ) : ℝ := 4*x / log x

theorem yp {x : ℝ} (hx : 1 < x) : 0 < Y x :=
  div_pos (by linarith) (log_pos hx)

theorem cap (bt : BT) {x : ℝ} (hx : 1 < x) {d a : ℕ}
    (hd : 0 < d) (hd2 : (d:ℝ)^2 ≤ x) (hac : a.Coprime d) :
    (((Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ p % d = a % d)).card : ℝ) ≤
       Y x / (d.totient : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  have hdx : (d:ℝ) < x := by
    by_contra! h
    nlinarith
  have hφ : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hl := log_pos hx
  have hl' : log x ≤ 2*log (x/(d:ℝ)) := by
    rw [log_div hx0.ne' hd0.ne']
    have h := log_le_log (pow_pos hd0 2) hd2
    rw [log_pow, Nat.cast_ofNat] at h
    linarith
  have hpos : 0 < log (x/(d:ℝ)) := by linarith
  refine (bt x d a hd hdx hac).trans ?_
  unfold Y
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hl' hx0.le]

def Good (x : ℝ) (A : Finset ℕ) : Prop :=
  ∀ p ∈ A, p ∈ Icc 2 ⌊x⌋₊ ∧ p.Prime

theorem total (bt : BT) {x : ℝ} (hx : 1 < x) {A : Finset ℕ} (hA : Good x A) :
    (A.card:ℝ) ≤ Y x := by
  have hh := cap bt hx (d:=1) (a:=1) (by decide) (by simpa using hx.le)
    (Nat.coprime_one_right _)
  rw [Nat.totient_one, Nat.cast_one, div_one] at hh
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hh
  intro p hp
  exact mem_filter.mpr ⟨(hA p hp).1,(hA p hp).2, by simp [Nat.mod_one]⟩

theorem fixed (bt : BT) {x : ℝ} (hx : 1 < x) {A : Finset ℕ} (hA : Good x A)
    {p : ℕ} (hp : p ∈ A) {s : Finset ℕ} (hs : s ∈ J x) :
    (∑ q ∈ A.erase p, if q % D s = p % D s then W s else 0) ≤
      Y x * (W s / ((D s).totient:ℝ)) := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  obtain ⟨hs,hd2⟩ := mem_filter.mp hs
  have hd := dp (s:=s) fun l hl => (mem_filter.mp (mem_powerset.mp hs hl)).2
  let F := (A.erase p).filter fun q => q % D s = p % D s
  have hc : (F.card:ℝ) ≤ Y x / ((D s).totient:ℝ) := by
    by_cases hF : F.Nonempty
    · obtain ⟨q,hq⟩ := hF
      obtain ⟨hq,he⟩ := mem_filter.mp hq
      obtain ⟨hne,hq⟩ := mem_erase.mp hq
      have hpp := (hA p hp).2
      have hqp := (hA q hq).2
      have hcop : p.Coprime (D s) := by
        apply hpp.coprime_iff_not_dvd.mpr
        intro h
        have hmod : q ≡ p [MOD D s] := he
        have hdq : p ∣ q := (hmod.dvd_iff h).mpr (dvd_refl _)
        exact hne ((Nat.prime_dvd_prime_iff_eq hpp hqp).mp hdq).symm
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (cap bt hx hd hd2 hcop)
      intro r hr
      obtain ⟨hr,he⟩ := mem_filter.mp hr
      have ha := hA r (mem_of_mem_erase hr)
      exact mem_filter.mpr ⟨ha.1, ha.2, he⟩
    · rw [not_nonempty_iff_eq_empty.mp hF, card_empty, Nat.cast_zero]
      exact div_nonneg (yp hx).le (by positivity)
  exact (mul_le_mul_of_nonneg_right hc (wp s)).trans_eq (by ring)

theorem row (bt : BT) {x : ℝ} (hx : 1 < x) {A : Finset ℕ} (hA : Good x A)
    {p : ℕ} (hp : p ∈ A) :
    (∑ q ∈ A.erase p, ∏ l ∈ (Nat.dist p q).primeFactors.filter (fun l => 5 ≤ l),
      (1 + 5/(l : ℝ))) ≤ Y x * (L + exp 5) := by
  calc
    _ ≤ ∑ q ∈ A.erase p, (L + ∑ s ∈ J x, if q % D s = p % D s then W s else 0) := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hne,hq⟩ := mem_erase.mp hq
      exact pair (mem_Icc.mp (hA p hp).1).2 (mem_Icc.mp (hA q hq).1).2 hne (by linarith)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm, mul_add]
      refine add_le_add (mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (card_le_card (erase_subset p A))).trans (total bt hx hA))
        (by unfold L; positivity)) ?_
      refine (sum_le_sum fun s hs => fixed bt hx hA hp hs).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (euler x) (yp hx).le

end PrimeCollision

open PrimeCollision

theorem Conjectures.Goldbach.FixedEvenCoincidentRootPrimePairAverage : (by
  classical
  exact (∀ (x : ℝ) (d a : ℕ), 1 ≤ d → (d : ℝ) < x → a.Coprime d →
    (((Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ p % d = a % d)).card : ℝ) ≤
      2*x / ((d.totient : ℝ) * Real.log (x/(d : ℝ)))) →
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, 1 < P →
      let A := (Finset.Icc 2 ⌊2*P⌋₊).filter (fun p : ℕ => p.Prime ∧ P/2 < (p : ℝ))
      let H := fun n : ℕ => ∏ l ∈ n.primeFactors.filter (fun l => 5 ≤ l), (1 + 5/(l : ℝ))
      (∑ p ∈ A, ∑ q ∈ A.erase p, H (Nat.dist p q)) ≤ C * P^2 / Real.log (2*P)^2) := by
  intro bt
  have hL : 0 < L := by unfold L; positivity
  refine ⟨64 * (L + exp 5), by positivity, ?_⟩
  intro P hP A H
  have hx : 1 < 2 * P := by linarith
  have hA : Good (2*P) A := by
    intro p hp
    exact ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
  calc
    _ ≤ ∑ _p ∈ A, Y (2*P) * (L + exp 5) := sum_le_sum fun p hp => row bt hx hA hp
    _ = (A.card:ℝ) * (Y (2*P) * (L + exp 5)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ Y (2*P) * (Y (2*P) * (L + exp 5)) :=
      mul_le_mul_of_nonneg_right (total bt hx hA) (mul_nonneg (yp hx).le (by positivity))
    _ = _ := by unfold Y; ring
