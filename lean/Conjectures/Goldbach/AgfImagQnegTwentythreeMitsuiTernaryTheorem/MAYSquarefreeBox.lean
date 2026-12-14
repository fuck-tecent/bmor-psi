import Mathlib
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYFrozenLocal

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

namespace MaynardLocal

open Finset

def evalBox {d m N : ℕ} (r : ZMod d) (a : Fin m → Fin N) : ZMod d :=
  ∑ i : Fin m, (((a i).val + 1 : ℕ) : ZMod d) * r ^ i.val

def rootCount {d : ℕ} (m N : ℕ) (r : ZMod d) : ℕ :=
  ((univ : Finset (Fin m → Fin N)).filter (fun a => evalBox r a = 0)).card

def residueFiber {d : ℕ} (N : ℕ) (b : ZMod d) : ℕ :=
  ((univ : Finset (Fin N)).filter fun x => (x.val : ZMod d) = b).card

theorem residue_fiber_exact {d : ℕ} (hd : 0 < d) (N : ℕ) (b : ZMod d) :
    residueFiber N b = N / d + if b.val < N % d then 1 else 0 := by
  let : NeZero d := ⟨hd.ne'⟩
  classical
  have heq (x : ℕ) : (x : ZMod d) = b ↔ x ≡ b.val [MOD d] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  calc
    _ = ∑ x : Fin N, (if (x.val : ZMod d) = b then (1 : ℕ) else 0) := by
      simp [residueFiber]
    _ = ∑ x ∈ range N, (if (x : ZMod d) = b then (1 : ℕ) else 0) :=
      Fin.sum_univ_eq_sum_range (fun x : ℕ => if (x : ZMod d) = b then (1 : ℕ) else 0) N
    _ = N.count (fun x => x ≡ b.val [MOD d]) := by
      simp only [heq, sum_boole, Nat.count_eq_card_filter_range, Nat.cast_id]
    _ = _ := by rw [Nat.count_modEq_card N hd, Nat.mod_eq_of_lt b.val_lt]

theorem residue_fiber_error {d : ℕ} (hd : 0 < d) (N : ℕ) (b : ZMod d) :
    |(residueFiber N b : ℝ) - (N : ℝ) / (d : ℝ)| ≤ 1 := by
  have hpos : 0 < (d : ℝ) := by exact_mod_cast hd
  have hdiv : (d : ℝ) * ((N / d : ℕ) : ℝ) + ((N % d : ℕ) : ℝ) = N := by
    exact_mod_cast Nat.div_add_mod N d
  have hrem : ((N % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast Nat.mod_lt N hd
  have hfloor : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := by
    apply (le_div_iff₀ hpos).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) (N % d)]
  have hceil : (N : ℝ) / d ≤ ((N / d : ℕ) : ℝ) + 1 := by
    apply (div_le_iff₀ hpos).mpr
    nlinarith
  rw [residue_fiber_exact hd, abs_le]
  split_ifs <;> push_cast <;> constructor <;> linarith

def tailOffset {d m N : ℕ} (r : ZMod d) (t : Fin m → Fin N) : ZMod d :=
  1 + ∑ i : Fin m, (((t i).val + 1 : ℕ) : ZMod d) * r ^ (i.val + 1)

private theorem eval_cons {d m N : ℕ} (r : ZMod d) (x : Fin N) (t : Fin m → Fin N) :
    evalBox r (Fin.cons x t) = (x.val : ZMod d) + tailOffset r t := by
  simp only [evalBox, Fin.sum_univ_succ, Fin.cons_zero, Fin.val_zero, pow_zero, mul_one,
    Fin.cons_succ, Fin.val_succ, Nat.cast_add, Nat.cast_one, tailOffset, add_assoc]

theorem rootCount_split {d : ℕ} (r : ZMod d) (m N : ℕ) :
    rootCount (m+1) N r = ∑ t : Fin m → Fin N, residueFiber N (-tailOffset r t) := by
  classical
  calc
    _ = ∑ a : Fin (m+1) → Fin N, (if evalBox r a = 0 then (1 : ℕ) else 0) := by
      simp [rootCount]
    _ = ∑ z : Fin N × (Fin m → Fin N),
        (if evalBox r (Fin.cons z.1 z.2) = 0 then (1 : ℕ) else 0) := by
      exact (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Fin N))
        (fun a => if evalBox r a = 0 then (1 : ℕ) else 0)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, sum_comm]
      apply sum_congr rfl
      intro t _
      simp only [eval_cons, add_eq_zero_iff_eq_neg, residueFiber, sum_boole, Nat.cast_id]

theorem root_box_error_succ {d : ℕ} (hd : 0 < d) (m N : ℕ) (r : ZMod d) :
    |(rootCount (m+1) N r : ℝ) - (N : ℝ) ^ (m+1) / (d : ℝ)| ≤ (N : ℝ)^m := by
  classical
  have hc : (rootCount (m+1) N r : ℝ) =
      ∑ t : Fin m → Fin N, (residueFiber N (-tailOffset r t) : ℝ) := by
    exact_mod_cast rootCount_split r m N
  have hmain : (N : ℝ)^(m+1)/(d : ℝ) = ∑ _t : Fin m → Fin N, (N : ℝ)/(d : ℝ) := by
    simp [pow_succ, mul_div_assoc]
  rw [hc, hmain, ← sum_sub_distrib]
  calc
    _ ≤ ∑ t : Fin m → Fin N, |(residueFiber N (-tailOffset r t) : ℝ) - (N : ℝ)/d| :=
      abs_sum_le_sum_abs ..
    _ ≤ ∑ _t : Fin m → Fin N, (1 : ℝ) := sum_le_sum fun t _ => residue_fiber_error hd N _
    _ = _ := by simp

theorem root_box_error (m N d : ℕ) (hm : 0 < m) (hd : 0 < d) (r : ZMod d) :
    |(rootCount m N r : ℝ) - (N : ℝ) ^ m / (d : ℝ)| ≤ (N : ℝ)^(m-1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact root_box_error_succ hd k N r

theorem two_point_unique {K : Type*} [Field K] {r s : K} (hne : r ≠ s) (u v : K) :
    ∃! x : K × K, x.1 + r * x.2 = u ∧ x.1 + s * x.2 = v := by
  have hsr : s - r ≠ 0 := sub_ne_zero.mpr hne.symm
  let y := (v-u)/(s-r)
  have hy : (s-r)*y = v-u := by dsimp [y]; field_simp
  refine ⟨(u-r*y,y), ⟨by dsimp; ring, by dsimp; linear_combination hy⟩, ?_⟩
  rintro ⟨a,b⟩ ⟨hab,hab'⟩
  change a + r*b = u at hab
  change a + s*b = v at hab'
  have hz : (s-r)*(b-y)=0 := by linear_combination hab' - hab - hy
  have hb : b = y := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hsr)
  apply Prod.ext
  · change a = u-r*y
    rw [← hb]
    linear_combination hab
  · exact hb

noncomputable def fieldEval {K : Type*} [Field K] {m : ℕ} (r : K) (a : Fin m → K) : K :=
  ∑ i : Fin m, a i * r ^ i.val

private theorem fieldEval_cons2 {K : Type*} [Field K] {m : ℕ} (r x y : K) (t : Fin m → K) :
    fieldEval r (Fin.cons x (Fin.cons y t)) = x + r*y + ∑ i : Fin m, t i * r^(i.val+2) := by
  simp only [fieldEval, Fin.sum_univ_succ, Fin.cons_zero, Fin.val_zero, pow_zero, mul_one,
    Fin.cons_succ, Fin.val_succ, zero_add, pow_one]
  ring

theorem two_roots_with_tail {K : Type*} [Field K] {m : ℕ} {r s : K} (hne : r ≠ s)
    (t : Fin m → K) (u v : K) :
    ∃! z : K × K, fieldEval r (Fin.cons z.1 (Fin.cons z.2 t)) = u ∧
      fieldEval s (Fin.cons z.1 (Fin.cons z.2 t)) = v := by
  simpa only [fieldEval_cons2, ← eq_sub_iff_add_eq] using two_point_unique hne
    (u - ∑ i : Fin m, t i * r^(i.val+2)) (v - ∑ i : Fin m, t i * s^(i.val+2))

theorem two_roots_finite_count {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {r s : K} (hne : r ≠ s) (m : ℕ) (u v : K) :
    ((univ : Finset (Fin (m+2) → K)).filter
      (fun a => fieldEval r a = u ∧ fieldEval s a = v)).card = (Fintype.card K)^m := by
  classical
  let P (a : Fin (m+2) → K) := fieldEval r a = u ∧ fieldEval s a = v
  let extend (z : K × K) (t : Fin m → K) : Fin (m+2) → K := Fin.cons z.1 (Fin.cons z.2 t)
  let e : (K × K) × (Fin m → K) ≃ (Fin (m+2) → K) :=
    ((Equiv.prodAssoc K K (Fin m → K)).trans
      ((Equiv.refl K).prodCongr (Fin.consEquiv (fun _ : Fin (m+1) => K)))).trans
        (Fin.consEquiv (fun _ : Fin (m+2) => K))
  have hf (t : Fin m → K) : (∑ z : K × K, if P (extend z t) then (1 : ℕ) else 0) = 1 := by
    obtain ⟨z,hz,hz'⟩ := two_roots_with_tail hne t u v
    have hset : (univ.filter (fun w : K × K => P (extend w t))) = {z} := by
      ext w
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      exact ⟨hz' _, fun hw => hw ▸ hz⟩
    rw [sum_boole, hset]
    simp
  calc
    _ = ∑ a : Fin (m+2) → K, (if P a then (1 : ℕ) else 0) := by simp [P]
    _ = ∑ zt : (K × K) × (Fin m → K), (if P (extend zt.1 zt.2) then (1 : ℕ) else 0) :=
      (Equiv.sum_comp e (fun a => if P a then (1 : ℕ) else 0)).symm
    _ = ∑ _t : Fin m → K, (1 : ℕ) := by rw [Fintype.sum_prod_type, sum_comm]; simp_rw [hf]
    _ = _ := by simp

end MaynardLocal

namespace MaynardSquarefree

open Finset MaynardFrozenLocal

noncomputable def zeroResidues (n m θ d : ℕ) [NeZero d] : Finset (Fin m → ZMod d) := by
  classical
  exact univ.filter (fun v => form n (θ : ZMod d) v = 0)

def residues {d m N : ℕ} (a : Fin m → Fin N) : Fin m → ZMod d :=
  fun i => (((a i).val + 1 : ℕ) : ZMod d)

theorem dvd_iff_zero {n m θ N d : ℕ} (a : Fin m → Fin N) :
    (d : ℤ) ∣ gridForm n m θ N a ↔ form n (θ : ZMod d) (residues a) = 0 := by
  have hval : ((gridForm n m θ N a : ℤ) : ZMod d) = form n (θ : ZMod d) (residues a) := by
    change (Int.castRingHom (ZMod d)) (form n (θ : ℤ) _) = _
    rw [mapped_form]
    congr 1
    · simp
    · funext i; simp [residues]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hval]

private theorem finEquiv_val {d : ℕ} [NeZero d] (x : Fin d) :
    ZMod.finEquiv d x = (x.val : ZMod d) := by
  cases d with
  | zero => exact Fin.elim0 x
  | succ d =>
    apply ZMod.val_injective (d+1)
    change x.val = (x.val : ZMod (d+1)).val
    exact (ZMod.val_natCast_of_lt x.isLt).symm

theorem zeroResidues_card (n m θ d : ℕ) [NeZero d] :
    (zeroResidues n m θ d).card = (badGrid n m θ d).card := by
  classical
  symm
  let e : (Fin m → Fin d) ≃ (Fin m → ZMod d) :=
    Equiv.piCongrRight fun _ => (ZMod.finEquiv d).toEquiv.trans (Equiv.addRight 1)
  apply card_equiv e
  intro a
  have he : e a = residues a := by funext i; simp [e, residues, Equiv.addRight, finEquiv_val]
  simp only [badGrid, zeroResidues, mem_filter, mem_univ, true_and, he, dvd_iff_zero]

theorem coprime_card_mul (n m θ : ℕ) {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hrs : r.Coprime s) :
    (badGrid n m θ (r*s)).card = (badGrid n m θ r).card * (badGrid n m θ s).card := by
  classical
  let : NeZero r := ⟨hr.ne'⟩
  let : NeZero s := ⟨hs.ne'⟩
  let : NeZero (r*s) := ⟨(Nat.mul_pos hr hs).ne'⟩
  let e := ZMod.chineseRemainder hrs
  let E : (Fin m → ZMod (r*s)) ≃ ((Fin m → ZMod r) × (Fin m → ZMod s)) :=
    (Equiv.piCongrRight (fun _ : Fin m => e.toEquiv)).trans
      (Equiv.arrowProdEquivProdArrow _ _ _)
  let f := (RingHom.fst (ZMod r) (ZMod s)).comp e.toRingHom
  let g := (RingHom.snd (ZMod r) (ZMod s)).comp e.toRingHom
  rw [← zeroResidues_card n m θ (r*s), ← zeroResidues_card n m θ r, ← zeroResidues_card n m θ s, ← card_product]
  apply card_equiv E
  intro a
  have hv1 : (e (form n (θ : ZMod (r*s)) a)).1 = form n (θ : ZMod r) (E a).1 := by
    change f (form n (θ : ZMod (r*s)) a) = _
    rw [mapped_form, map_natCast]
    rfl
  have hv2 : (e (form n (θ : ZMod (r*s)) a)).2 = form n (θ : ZMod s) (E a).2 := by
    change g (form n (θ : ZMod (r*s)) a) = _
    rw [mapped_form, map_natCast]
    rfl
  simp only [zeroResidues, mem_product, mem_filter, mem_univ, true_and]
  rw [← hv1, ← hv2]
  constructor
  · intro h
    simp [h]
  · rintro ⟨h1,h2⟩
    apply e.injective
    rw [map_zero]
    exact Prod.ext h1 h2

theorem squarefree_bad_card (n m θ : ℕ) {d : ℕ} (hd : Squarefree d) :
    (badGrid n m θ d).card = ∏ p ∈ d.primeFactors, (badGrid n m θ p).card := by
  classical
  have hprod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
      (badGrid n m θ (∏ p ∈ S, p)).card = ∏ p ∈ S, (badGrid n m θ p).card := by
    induction S using Finset.induction with
    | empty =>
      change (badGrid n m θ 1).card = 1
      have hfull : badGrid n m θ 1 = (univ : Finset (Fin m → Fin 1)) := by
        ext a
        simp [badGrid]
      rw [hfull]
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, one_pow]
    | @insert p S hp ih =>
      have hpp := hS p (mem_insert_self ..)
      have htail : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
      have hcop : p.Coprime (∏ q ∈ S, q) := Nat.coprime_prod_right_iff.mpr (by
        intro q hq
        apply (Nat.coprime_primes hpp (htail q hq)).mpr
        exact fun he => hp (he ▸ hq))
      rw [prod_insert hp, prod_insert hp, coprime_card_mul n m θ hpp.pos
        (prod_pos fun q hq => (htail q hq).pos) hcop, ih htail]
  calc
    _ = (badGrid n m θ (∏ p ∈ d.primeFactors, p)).card :=
      congrArg (fun a : ℕ => (badGrid n m θ a).card) (Nat.prod_primeFactors_of_squarefree hd).symm
    _ = _ := hprod d.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1)

noncomputable def density (n m θ d : ℕ) : ℝ := ((badGrid n m θ d).card : ℝ)/(d : ℝ)^m

theorem density_squarefree (n m θ : ℕ) {d : ℕ} (hd : Squarefree d) :
    density n m θ d = ∏ p ∈ d.primeFactors, density n m θ p := by
  have he : (∏ p ∈ d.primeFactors, (p : ℝ)) = (d : ℝ) := by
    calc
      _ = ((∏ p ∈ d.primeFactors, p : ℕ) : ℝ) := (Nat.cast_prod ..).symm
      _ = _ := congrArg (fun a : ℕ => (a : ℝ)) (Nat.prod_primeFactors_of_squarefree hd)
  simp only [density, prod_div_distrib, prod_pow, he, squarefree_bad_card n m θ hd, Nat.cast_prod]

theorem density_prodPrimeFactors (n m θ : ℕ) {d : ℕ} (hd : Squarefree d) :
    density n m θ d = ArithmeticFunction.prodPrimeFactors (density n m θ) d := by
  rw [ArithmeticFunction.prodPrimeFactors_apply hd.ne_zero]
  exact density_squarefree n m θ hd

end MaynardSquarefree

namespace MaynardSquarefree

open Finset MaynardFrozenLocal MaynardLocal

noncomputable def divisibleBox (n m θ N d : ℕ) : Finset (Fin m → Fin N) :=
  univ.filter (fun a => (d : ℤ) ∣ gridForm n m θ N a)

theorem box_fiber (m N d : ℕ) (v : Fin m → ZMod d) :
    ((univ : Finset (Fin m → Fin N)).filter (fun a => residues a = v)).card =
      ∏ i : Fin m, residueFiber N (v i - 1) := by
  classical
  let B (i : Fin m) := (univ : Finset (Fin N)).filter (fun x => (x.val : ZMod d) = v i - 1)
  have h : ((univ : Finset (Fin m → Fin N)).filter (fun a => residues a = v)) = Fintype.piFinset B := by
    ext a
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, B]
    constructor
    · intro hv i
      apply eq_sub_iff_add_eq.mpr
      simpa only [residues, Nat.cast_add, Nat.cast_one] using congrFun hv i
    · intro hv
      funext i
      simpa only [residues, Nat.cast_add, Nat.cast_one] using eq_sub_iff_add_eq.mp (hv i)
  rw [h, Fintype.card_piFinset]
  rfl

theorem divisible_card_formula (n m θ N d : ℕ) [NeZero d] :
    (divisibleBox n m θ N d).card =
      ∑ v ∈ zeroResidues n m θ d, ∏ i : Fin m, residueFiber N (v i-1) := by
  classical
  have hset : divisibleBox n m θ N d =
      (univ : Finset (Fin m → Fin N)).filter (fun a => residues a ∈ zeroResidues n m θ d) := by
    ext a
    simp only [divisibleBox, zeroResidues, mem_filter, mem_univ, true_and, dvd_iff_zero]
  rw [hset, ← sum_card_fiberwise_eq_card_filter]
  exact sum_congr rfl fun v _ => box_fiber m N d v

theorem divisible_card_sandwich (n m θ N d : ℕ) (hd : 0 < d) :
    (badGrid n m θ d).card * (N / d)^m ≤ (divisibleBox n m θ N d).card ∧
    (divisibleBox n m θ N d).card ≤ (badGrid n m θ d).card * (N / d + 1)^m := by
  classical
  let : NeZero d := ⟨hd.ne'⟩
  have hcap (v : ZMod d) : N / d ≤ residueFiber N v ∧ residueFiber N v ≤ N / d + 1 := by
    rw [residue_fiber_exact hd]
    split_ifs <;> omega
  rw [divisible_card_formula, ← zeroResidues_card n m θ d]
  constructor
  · calc
      _ = ∑ _v ∈ zeroResidues n m θ d, ∏ _i : Fin m, (N / d) := by simp
      _ ≤ _ := sum_le_sum fun v _ => prod_le_prod fun i _ => (hcap (v i-1)).1
  · calc
      _ ≤ ∑ _v ∈ zeroResidues n m θ d, ∏ _i : Fin m, (N / d + 1) :=
        sum_le_sum fun v _ => prod_le_prod fun i _ => (hcap (v i-1)).2
      _ = _ := by simp

private theorem div_floor_bounds (N d : ℕ) (hd : 0 < d) :
    ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d ∧ (N : ℝ)/d ≤ ((N / d : ℕ) : ℝ) + 1 := by
  have hpos : 0 < (d : ℝ) := by exact_mod_cast hd
  have he : (d:ℝ) * ((N/d : ℕ):ℝ) + ((N % d : ℕ):ℝ) = N := by exact_mod_cast Nat.div_add_mod N d
  have hrem : ((N % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt N hd
  constructor
  · apply (le_div_iff₀ hpos).mpr
    nlinarith [Nat.cast_nonneg (α:=ℝ) (N % d)]
  · apply (div_le_iff₀ hpos).mpr
    nlinarith

private theorem pow_width (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    (x+1)^m - x^m ≤ (m : ℝ) * (x+1)^(m-1) := by
  have hw := abs_pow_sub_pow_le (x+1) x m
  calc
    _ ≤ |(x+1)^m - x^m| := le_abs_self _
    _ ≤ _ := by simpa only [abs_of_nonneg hx, abs_of_nonneg (show 0 ≤ x+1 by linarith),
      max_eq_left (show x ≤ x+1 by linarith), add_sub_cancel_left, abs_one, one_mul] using hw

theorem box_density_error (n m θ N d : ℕ) (hd : 0 < d) (hdN : d ≤ N) :
    |((divisibleBox n m θ N d).card : ℝ) - density n m θ d * (N : ℝ)^m| ≤
       (m : ℝ) * 2^(m-1) * (d : ℝ) * (N : ℝ)^(m-1) := by
  let W : ℝ := (badGrid n m θ d).card
  let L : ℝ := ((N/d : ℕ) : ℝ)
  let x : ℝ := (N:ℝ) / d
  have hdpos : 0 < (d:ℝ) := by exact_mod_cast hd
  have hxpos : 1 ≤ x := (one_le_div hdpos).mpr (by exact_mod_cast hdN)
  have hLpos : 0 ≤ L := Nat.cast_nonneg _
  have hWpos : 0 ≤ W := Nat.cast_nonneg _
  obtain ⟨hl,hu⟩ := divisible_card_sandwich n m θ N d hd
  have hlow : W*L^m ≤ ((divisibleBox n m θ N d).card:ℝ) := by dsimp only [W, L]; exact_mod_cast hl
  have hupp : ((divisibleBox n m θ N d).card:ℝ) ≤ W*(L+1)^m := by dsimp only [W, L]; exact_mod_cast hu
  obtain ⟨hLx,hxL⟩ := div_floor_bounds N d hd
  change L ≤ x at hLx
  change x ≤ L+1 at hxL
  have hloX := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLpos hLx m) hWpos
  have hhiX := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ x) hxL m) hWpos
  have hmain : density n m θ d * (N : ℝ)^m = W * x^m := by
    dsimp [density,W,x]
    rw [div_pow]
    ring
  have hW : W ≤ (d : ℝ)^m := by
    have hn := card_le_univ (badGrid n m θ d)
    simpa only [W, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using (Nat.cast_le (α:=ℝ)).mpr hn
  calc
    _ = |((divisibleBox n m θ N d).card:ℝ) - W*x^m| := by rw [hmain]
    _ ≤ W*((L+1)^m-L^m) := by rw [abs_le, mul_sub]; constructor <;> linarith
    _ ≤ W*((m:ℝ)*(L+1)^(m-1)) := mul_le_mul_of_nonneg_left (pow_width L hLpos m) hWpos
    _ ≤ (d:ℝ)^m * ((m:ℝ)*(2*x)^(m-1)) := by
      apply mul_le_mul hW _ (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply pow_le_pow_left₀ (by positivity) (by linarith)
    _ = _ := by
      dsimp [x]
      cases m with
      | zero => simp
      | succ m =>
        rw [Nat.add_sub_cancel, pow_succ (d:ℝ) m, mul_pow, div_pow]
        field_simp

theorem squarefree_box_sieve_error (n m θ N d : ℕ) (hd : Squarefree d) (hdN : d ≤ N) :
    |((divisibleBox n m θ N d).card : ℝ) -
      (ArithmeticFunction.prodPrimeFactors (density n m θ) d) * (N : ℝ)^m| ≤
       (m : ℝ) * 2^(m-1) * (d : ℝ) * (N : ℝ)^(m-1) := by
  rw [← density_prodPrimeFactors n m θ hd]
  exact box_density_error n m θ N d (Nat.pos_of_ne_zero hd.ne_zero) hdN

end MaynardSquarefree
