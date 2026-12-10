import Mathlib

open Finset
namespace HooleyRefutation

noncomputable def chi (p : ℕ) : ℝ :=
  if p % 4 = 1 then 1 else if p % 4 = 3 then -1 else 0

noncomputable def lost (p : ℕ) : ℝ :=
  ((p : ℝ) - 1)^2 / ((p : ℝ)^2 - p + chi p)

noncomputable def localProd (n : ℕ) : ℝ :=
  ∏ p ∈ (Icc 2 n).filter (fun p => p.Prime ∧ p ∣ n), lost p

noncomputable def globalProd (n : ℕ) : ℝ :=
  ∏ p ∈ (Icc 3 n).filter Nat.Prime,
    (1 + chi p / ((p : ℝ) * ((p : ℝ)-1)))

noncomputable def liSum (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 2 n, 1 / Real.log (k : ℝ)

noncomputable def rep (n : ℕ) : ℝ :=
  4 * (∑ u ∈ Icc 1 ⌊Real.sqrt (n : ℝ)⌋₊,
    (((Icc 1 ⌊Real.sqrt (n : ℝ)⌋₊).filter
      (fun v : ℕ => u^2+v^2+2 ≤ n ∧ (n-(u^2+v^2)).Prime)).card : ℝ))

noncomputable def mainTerm (n : ℕ) : ℝ :=
  Real.pi * liSum n * globalProd n * localProd n

end HooleyRefutation

open Finset
namespace HooleyRefutation

private theorem sign_square (u : ℕ) : (-1 : ℝ) ^ (u^2) = (-1 : ℝ)^u := by
  rw [pow_two, pow_mul]
  rcases neg_one_pow_eq_or (R := ℝ) u with h | h <;> simp [h]

private theorem sign_interval {a b : ℕ} (h : a ≤ b) :
    |∑ u ∈ Ico a b, (-1 : ℝ)^u| ≤ 1 := by
  have he := geom_sum_Ico_mul (-1 : ℝ) h
  rcases neg_one_pow_eq_or (R := ℝ) a with ha|ha <;>
    rcases neg_one_pow_eq_or (R := ℝ) b with hb|hb <;>
      rw [ha,hb] at he <;> apply abs_le.mpr <;> constructor <;> linarith only [he]

private theorem stripe (l U k V : ℕ) :
    |∑ u ∈ (Icc 1 V).filter (fun u => l ≤ k + u^2 ∧ k + u^2 < U),
      (-1 : ℝ)^(k + u^2)| ≤ 1 := by
  classical
  let s := (Icc 1 V).filter (fun u => l ≤ k + u^2 ∧ k + u^2 < U)
  change |∑ u ∈ s, (-1 : ℝ)^(k + u^2)| ≤ 1
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h]
  let a := s.min' h
  let b := s.max' h
  have ha : a ∈ s := min'_mem _ _
  have hb : b ∈ s := max'_mem _ _
  have hab : a ≤ b := (le_max' s a ha)
  have hs : s = Ico a (b+1) := by
    ext x
    constructor
    · intro hx
      exact mem_Ico.mpr ⟨min'_le _ _ hx, Nat.lt_succ_of_le (le_max' _ _ hx)⟩
    · intro hx
      obtain ⟨hax, hxb⟩ := mem_Ico.mp hx
      have hxb' : x ≤ b := Nat.le_of_lt_succ hxb
      have ha' := mem_filter.mp ha
      have hb' := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp ha'.1).1.trans hax,
        hxb'.trans (mem_Icc.mp hb'.1).2⟩,
        ha'.2.1.trans (Nat.add_le_add_left (Nat.pow_le_pow_left hax 2) k),
        (Nat.add_le_add_left (Nat.pow_le_pow_left hxb' 2) k).trans_lt hb'.2.2⟩
  rw [hs]
  simp_rw [pow_add, sign_square]
  rw [← mul_sum, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact sign_interval (by omega)

/-- The coefficient of an odd argument has the opposite sign to the coefficient of an even one.
After holding the prime and one square fixed, the remaining square runs over one interval. -/
theorem parity_cancellation (l U V : ℕ) :
    |∑ p ∈ (Icc 2 U).filter Nat.Prime, ∑ v ∈ Icc 1 V,
      ∑ u ∈ (Icc 1 V).filter (fun u => l ≤ p+v^2+u^2 ∧ p+v^2+u^2 < U),
        (-1 : ℝ)^(p+v^2+u^2)| ≤ (U : ℝ) * V := by
  calc
    _ ≤ ∑ p ∈ (Icc 2 U).filter Nat.Prime,
        |∑ v ∈ Icc 1 V, ∑ u ∈ (Icc 1 V).filter
          (fun u => l ≤ p+v^2+u^2 ∧ p+v^2+u^2 < U), (-1 : ℝ)^(p+v^2+u^2)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ (Icc 2 U).filter Nat.Prime, (V : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      calc
        _ ≤ ∑ v ∈ Icc 1 V, |∑ u ∈ (Icc 1 V).filter
          (fun u => l ≤ p+v^2+u^2 ∧ p+v^2+u^2 < U), (-1 : ℝ)^(p+v^2+u^2)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _v ∈ Icc 1 V, (1 : ℝ) := sum_le_sum fun v _ => stripe l U (p+v^2) V
        _ = _ := by simp
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      gcongr
      have hh := Finset.card_filter_le (s := Icc 2 U) Nat.Prime
      simp at hh
      exact_mod_cast (show ((Icc 2 U).filter Nat.Prime).card ≤ U by omega)


private lemma count_prime_index (n U u v : ℕ) (hn : n ≤ U) :
    (if u^2 + v^2 + 2 ≤ n ∧ (n-(u^2+v^2)).Prime then (1:ℝ) else 0) =
      ∑ p ∈ (Icc 2 U).filter Nat.Prime, if p+v^2+u^2 = n then (1:ℝ) else 0 := by
  classical
  by_cases h : u^2+v^2+2 ≤ n ∧ (n-(u^2+v^2)).Prime
  · rw [ite_eq_left h, sum_eq_single (n-(u^2+v^2))]
    · rw [ite_eq_left (by omega)]
    · intro p _ hp; exact ite_eq_right (by omega)
    · intro hnone
      exact False.elim (hnone (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h.2⟩))
  · rw [ite_eq_right h]
    symm
    apply sum_eq_zero
    intro p hp
    obtain ⟨hint,hpprime⟩ := mem_filter.mp hp
    obtain ⟨hp2,_⟩ := mem_Icc.mp hint
    apply ite_eq_right
    intro he
    exact h ⟨by omega, by simpa only [show n-(u^2+v^2)=p by omega] using hpprime⟩

private lemma rep_box (n U : ℕ) (hn : n ≤ U) :
    rep n = 4 * ∑ p ∈ (Icc 2 U).filter Nat.Prime,
      ∑ v ∈ Icc 1 ⌊Real.sqrt U⌋₊, ∑ u ∈ Icc 1 ⌊Real.sqrt U⌋₊,
        if p+v^2+u^2 = n then (1:ℝ) else 0 := by
  classical
  let B := Icc 1 ⌊Real.sqrt (U:ℝ)⌋₊
  let D := Icc 1 ⌊Real.sqrt (n:ℝ)⌋₊
  let W (u v : ℕ) : ℝ := if u^2+v^2+2 ≤ n ∧ (n-(u^2+v^2)).Prime then 1 else 0
  have hDB : D ⊆ B := by
    intro u hu
    have hcast : (n:ℝ) ≤ U := by exact_mod_cast hn
    exact mem_Icc.mpr ⟨(mem_Icc.mp hu).1,(mem_Icc.mp hu).2.trans (Nat.floor_mono (Real.sqrt_le_sqrt hcast))⟩
  have hb {a : ℕ} (ha : a^2 ≤ n) : a ≤ ⌊Real.sqrt (n:ℝ)⌋₊ :=
    (Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr (Real.le_sqrt_of_sq_le (by exact_mod_cast ha))
  have hz {u v : ℕ} (hu : u ∈ B) (hv : v ∈ B) (hh : u ∉ D ∨ v ∉ D) : W u v = 0 := by
    apply ite_eq_right
    intro h
    have huD : u ∈ D := mem_Icc.mpr ⟨(mem_Icc.mp hu).1,hb (by omega)⟩
    have hvD : v ∈ D := mem_Icc.mpr ⟨(mem_Icc.mp hv).1,hb (by omega)⟩
    tauto
  unfold rep
  congr 1
  calc
    _ = ∑ u ∈ D, ∑ v ∈ D, W u v := by simp [D,W,Finset.sum_boole]
    _ = ∑ u ∈ D, ∑ v ∈ B, W u v := by
      apply sum_congr rfl; intro u hu
      exact sum_subset hDB (fun v hv hvD => hz (hDB hu) hv (Or.inr hvD))
    _ = ∑ u ∈ B, ∑ v ∈ B, W u v := sum_subset hDB (fun u hu huD =>
      sum_eq_zero fun v hv => hz hu hv (Or.inl huD))
    _ = ∑ u ∈ B, ∑ v ∈ B, ∑ p ∈ (Icc 2 U).filter Nat.Prime,
        if p+v^2+u^2=n then (1:ℝ) else 0 := by
      apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
      exact count_prime_index n U u v hn
    _ = _ := by
      rw [sum_comm (s:=B) (t:=B)]
      simp_rw [sum_comm (s:=B) (t:=(Icc 2 U).filter Nat.Prime)]
      rfl

private lemma alternating_pairs (f : ℕ → ℝ) (l k : ℕ) (hl : Even l) :
    ∑ j ∈ range k, (f (l+2*j+1) - f (l+2*j)) =
      -∑ n ∈ Ico l (l+2*k), (-1:ℝ)^n * f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : (-1:ℝ)^(l+2*k) = 1 := (hl.add (even_two_mul k)).neg_one_pow
    rw [sum_range_succ,ih,show l+2*(k+1)=l+2*k+1+1 by omega,
      sum_Ico_succ_top (by omega : l ≤ l+2*k+1),sum_Ico_succ_top (by omega : l ≤ l+2*k),
      pow_succ,hs]
    ring

private lemma rep_stripes (l U : ℕ) :
    (∑ n ∈ Ico l U, (-1:ℝ)^n * rep n) =
      4 * ∑ p ∈ (Icc 2 U).filter Nat.Prime, ∑ v ∈ Icc 1 ⌊Real.sqrt (U:ℝ)⌋₊,
        ∑ u ∈ (Icc 1 ⌊Real.sqrt (U:ℝ)⌋₊).filter (fun u => l ≤ p+v^2+u^2 ∧ p+v^2+u^2<U),
          (-1:ℝ)^(p+v^2+u^2) := by
  classical
  let B := Icc 1 ⌊Real.sqrt (U:ℝ)⌋₊
  let P := (Icc 2 U).filter Nat.Prime
  calc
    _ = 4 * ∑ n ∈ Ico l U, ∑ p ∈ P, ∑ v ∈ B, ∑ u ∈ B,
        if p+v^2+u^2=n then (-1:ℝ)^n else 0 := by
      rw [mul_sum]; apply sum_congr rfl; intro n hn
      rw [rep_box n U (mem_Ico.mp hn).2.le, ← mul_assoc, mul_comm ((-1:ℝ)^n) 4,mul_assoc]
      simp only [B,P,mul_sum,mul_ite,mul_one,mul_zero]
    _ = _ := by
      congr 1
      rw [sum_comm (s:=Ico l U) (t:=P)]
      apply sum_congr rfl; intro p _
      rw [sum_comm (s:=Ico l U) (t:=B)]
      apply sum_congr rfl; intro v _
      rw [sum_comm (s:=Ico l U) (t:=B),sum_filter]
      apply sum_congr rfl; intro u _
      simp only [sum_ite_eq,mem_Ico]

theorem actual_block (X : ℕ) (hX : 1 ≤ X) :
    |∑ j ∈ range X, (rep (200*X+2*j+1) - rep (200*X+2*j))| ≤
      4*(202*X:ℝ)*Real.sqrt (202*X:ℝ) := by
  have hcut : 200*X + 2*X = 202*X := by omega
  rw [alternating_pairs rep (200*X) X ⟨100*X,by omega⟩, hcut, abs_neg, rep_stripes,abs_mul,
    abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
  have hb := parity_cancellation (200*X) (202*X) ⌊Real.sqrt ((202*X:ℕ):ℝ)⌋₊
  have hf := Nat.floor_le (Real.sqrt_nonneg ((202*X:ℕ):ℝ))
  push_cast at hb hf ⊢
  calc
    _ ≤ 4 * ((202*(X:ℝ)) * (⌊Real.sqrt (202*(X:ℝ))⌋₊:ℝ)) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ ≤ _ := by rw [← mul_assoc]; gcongr

end HooleyRefutation

open Finset
namespace HooleyRefutation

private theorem chi_bounds (p : ℕ) : -1 ≤ chi p ∧ chi p ≤ 1 := by
  unfold chi
  split_ifs <;> norm_num

private theorem local_factor (p : ℕ) (h : 2 ≤ p) :
    0 ≤ lost p ∧ lost p ≤ 1 ∧ 1 - 1 / ((p:ℝ)-1) ≤ lost p := by
  have hr : 2 ≤ (p:ℝ) := by exact_mod_cast h
  obtain ⟨hlo, hhi⟩ := chi_bounds p
  have hden : 0 < (p:ℝ)^2-p+chi p := by nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ (p:ℝ) by positivity)]
  unfold lost
  refine ⟨div_nonneg (sq_nonneg _) hden.le, (div_le_one hden).2 (by nlinarith), ?_⟩
  rw [le_div_iff₀ hden]
  have hp1 : 0 < (p:ℝ)-1 := by linarith
  apply le_of_mul_le_mul_right _ hp1
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hhi), sq_nonneg ((p:ℝ)-2)]

private theorem lost_two : lost 2 = 1/2 := by norm_num [lost,chi]

theorem even_factor (n : ℕ) (h : 2 ≤ n) (he : Even n) : localProd n ≤ 1/2 := by
  let s := (Icc 2 n).filter (fun p => p.Prime ∧ p ∣ n)
  have hm : 2 ∈ s := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,h⟩,Nat.prime_two,he.two_dvd⟩
  change ∏ p ∈ s, lost p ≤ 1/2
  rw [← Finset.mul_prod_erase s _ hm, lost_two]
  have hprod : ∏ p ∈ s.erase 2, lost p ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro p hp
      exact (local_factor p (mem_Icc.mp (mem_filter.mp (mem_of_mem_erase hp)).1).1).1
    · intro p hp
      exact (local_factor p (mem_Icc.mp (mem_filter.mp (mem_of_mem_erase hp)).1).1).2.1
  linarith

private theorem loss_bound (s : Finset ℕ) (h : ∀ p ∈ s, 2 ≤ p) :
    1 - (∑ p ∈ s, 1 / ((p:ℝ)-1)) ≤ ∏ p ∈ s, lost p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp,sum_insert hp]
    have hq : ∀ q ∈ s, 2≤q := fun q hq => h q (mem_insert_of_mem hq)
    have h1 := ih hq
    obtain ⟨ha,hb,hc⟩ := local_factor p (h p (mem_insert_self ..))
    have hd : ∏ q ∈ s, lost q ≤ 1 := Finset.prod_le_one₀
      (fun q hq' => (local_factor q (hq q hq')).1)
      (fun q hq' => (local_factor q (hq q hq')).2.1)
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hd)]

theorem local_nonneg (n : ℕ) : 0 ≤ localProd n := by
  unfold localProd
  exact Finset.prod_nonneg fun p hp =>
    (local_factor p (mem_Icc.mp (mem_filter.mp hp).1).1).1

private noncomputable def lossWeight (p : ℕ) : ℝ := 1 / ((p:ℝ) - 1)

private theorem hits (X p : ℕ) (hprime : p.Prime) (hp : 3 ≤ p) :
    ((range X).filter (fun j => p ∣ 200*X+2*j+1)).card ≤ X/p + 1 := by
  classical
  let t := (range X).filter (fun j => p ∣ 200*X+2*j+1)
  have hinj : (t : Set ℕ).InjOn (fun j => j / p) := by
    intro i hi j hj hij
    have hm : 200*X+2*i+1 ≡ 200*X+2*j+1 [MOD p] :=
      (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hi).2).trans
        (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hj).2).symm
    have hcop : Nat.Coprime p 2 := Nat.coprime_two_right.mpr
      (Nat.odd_iff.mpr (hprime.eq_two_or_odd.resolve_left (by omega)))
    have hr : i % p = j % p := Nat.ModEq.cancel_left_of_coprime hcop
      (Nat.ModEq.add_left_cancel' (200*X) (Nat.ModEq.add_right_cancel' 1 hm))
    change i/p = j/p at hij
    calc i = i % p + p*(i/p) := (Nat.mod_add_div i p).symm
         _ = j % p + p*(j/p) := by rw [hr,hij]
         _ = j := Nat.mod_add_div j p
  have hm : Set.MapsTo (fun j => j / p) (t : Set ℕ) (range (X/p+1)) := by
    intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_range.mp (mem_filter.mp hj).1).le))
  simpa [t] using card_le_card_of_injOn _ hm hinj

private theorem sum_loss_all (k : ℕ) :
    (∑ p ∈ Icc 3 (k+3), (1:ℝ) / ((p:ℝ)*((p:ℝ)-1))) =
      1/2 - 1/((k:ℝ)+3) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show k.succ+3=k+3+1 by omega, sum_Icc_succ_top (by omega), ih]
    push_cast
    have hk : 0 ≤ (k:ℝ) := by positivity
    have hstep : (↑k:ℝ)+3+1 = (↑k:ℝ)+4 := by ring
    have hstep2 : (↑k:ℝ)+1+3 = (↑k:ℝ)+4 := by ring
    have hstep3 : (↑k:ℝ)+4-1 = (↑k:ℝ)+3 := by ring
    simp only [hstep,hstep2,hstep3]
    field_simp [show (↑k:ℝ)+3 ≠ 0 by linarith, show (↑k:ℝ)+4 ≠ 0 by linarith] <;> ring

private theorem sum_prime_loss (M : ℕ) (hM : 4 ≤ M) :
    (∑ p ∈ (Icc 3 M).filter Nat.Prime, (1:ℝ)/((p:ℝ)*((p:ℝ)-1))) ≤ 5/12 := by
  classical
  let P := (Icc 3 M).filter Nat.Prime
  let a := fun p : ℕ => (1:ℝ)/((p:ℝ)*((p:ℝ)-1))
  have hnot : 4 ∉ P := by norm_num [P]
  have hsub : insert 4 P ⊆ Icc 3 M := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact mem_Icc.mpr ⟨by omega,hM⟩
    · exact (mem_filter.mp hp).1
  have hle : ∑ p ∈ insert 4 P, a p ≤ ∑ p ∈ Icc 3 M, a p := by
    apply sum_le_sum_of_subset_of_nonneg hsub
    intro p hp _
    have h : (3:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
    exact div_nonneg (by norm_num) (mul_nonneg (by positivity) (by linarith))
  rw [sum_insert hnot] at hle
  obtain ⟨k, hk⟩ : ∃ k, M=k+3 := ⟨M-3, by omega⟩
  have htel : (∑ p ∈ Icc 3 M, a p) = 1/2 - 1/((k:ℝ)+3) := by
    rw [hk]; exact sum_loss_all k
  change (∑ p ∈ P, a p) ≤ 5/12
  rw [htel] at hle
  have h4 : a 4 = 1/12 := by norm_num [a]
  have hn : 0 ≤ 1/((k:ℝ)+3) := by positivity
  linarith

private theorem sum_edge_loss (M : ℕ) :
    (∑ p ∈ (Icc 3 M).filter Nat.Prime, lossWeight p) ≤
      100001 + ((M:ℝ)+1)/100000 := by
  classical
  let P := (Icc 3 M).filter Nat.Prime
  let small := P.filter fun p => p < 100001
  let large := P.filter fun p => ¬ p < 100001
  have hs : small.card ≤ 100001 := by
    simpa using (card_le_card (show small ⊆ range 100001 from
      fun p hp => mem_range.mpr (mem_filter.mp hp).2))
  have hl : large.card ≤ M+1 := by
    simpa using (card_le_card (show large ⊆ range (M+1) from
      fun p hp => mem_range.mpr (Nat.lt_succ_of_le
        (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2)))
  have hsmall : ∑ p ∈ small, lossWeight p ≤ (small.card : ℝ) := by
    calc _ ≤ ∑ _p ∈ small, (1:ℝ) := by
           apply sum_le_sum
           intro p hp
           have h : (3:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
           exact (div_le_one (by linarith : 0 < (p:ℝ)-1)).mpr (by linarith)
         _ = _ := by simp
  have hlarge : ∑ p ∈ large, lossWeight p ≤ (large.card : ℝ)/100000 := by
    calc _ ≤ ∑ _p ∈ large, (1:ℝ)/100000 := by
           apply sum_le_sum
           intro p hp
           have h' : 100001 ≤ p := Nat.le_of_not_gt (mem_filter.mp hp).2
           have h : (100001:ℝ) ≤ p := by exact_mod_cast h'
           exact one_div_le_one_div_of_le (by norm_num) (by linarith)
         _ = _ := by simp; ring
  have hs' : (small.card:ℝ) ≤ 100001 := by exact_mod_cast hs
  have hl' : (large.card:ℝ) ≤ (M:ℝ)+1 := by exact_mod_cast hl
  have hsplit := sum_filter_add_sum_filter_not P (fun p => p < 100001) lossWeight
  change (∑ p ∈ small, lossWeight p) + (∑ p ∈ large, lossWeight p) = _ at hsplit
  change (∑ p ∈ P, lossWeight p) ≤ _
  rw [←hsplit]
  linarith

theorem local_block : ∀ᶠ X : ℕ in Filter.atTop,
    (14/25:ℝ)*(X:ℝ) ≤ ∑ j ∈ range X, localProd (200*X+2*j+1) := by
  classical
  filter_upwards [Filter.eventually_ge_atTop (100000000:ℕ)] with X hX
  let P := (Icc 3 (202*X)).filter Nat.Prime
  let m := fun j : ℕ => 200*X+2*j+1
  have hpdata {p : ℕ} (hp : p ∈ P) : 3 ≤ p ∧ p ≤ 202*X ∧ p.Prime :=
    ⟨(mem_Icc.mp (mem_filter.mp hp).1).1, (mem_Icc.mp (mem_filter.mp hp).1).2,
      (mem_filter.mp hp).2⟩
  have hpoint (j : ℕ) (hj : j ∈ range X) :
      1 - (∑ p ∈ P, if p ∣ m j then lossWeight p else 0) ≤ localProd (m j) := by
    have hj' := mem_range.mp hj
    have heq : (Icc 2 (m j)).filter (fun p => p.Prime ∧ p ∣ m j) =
        P.filter (fun p => p ∣ m j) := by
      ext p
      simp only [P,mem_filter,mem_Icc]
      constructor
      · rintro ⟨⟨h2,hm⟩, hp, hd⟩
        have : p ≠ 2 := by
          rintro rfl
          rcases hd with ⟨k,hk⟩
          dsimp [m] at hk
          omega
        exact ⟨⟨⟨by omega, by dsimp [m] at hm; omega⟩,hp⟩,hd⟩
      · rintro ⟨⟨⟨h3,_⟩,hp⟩,hd⟩
        exact ⟨⟨by omega, Nat.le_of_dvd (by dsimp [m]; omega) hd⟩,hp,hd⟩
    unfold localProd
    rw [heq, ← Finset.sum_filter]
    exact loss_bound _ fun p hp => by
      have := (hpdata (mem_filter.mp hp).1).1
      omega
  have hrow := Finset.sum_le_sum hpoint
  have hcount (p : ℕ) (hp : p ∈ P) :
      (∑ j ∈ range X, if p ∣ m j then lossWeight p else 0) ≤
      (X:ℝ) * (1/((p:ℝ)*((p:ℝ)-1))) + lossWeight p := by
    have h3 := (hpdata hp).1
    have h3r : (3:ℝ) ≤ p := by exact_mod_cast h3
    have hp0 : 0 < (p:ℝ) := by linarith
    have hw : 0 ≤ lossWeight p := div_nonneg (by norm_num) (by linarith)
    have hc := hits X p (hpdata hp).2.2 h3
    have hc' : (((range X).filter (fun j => p ∣ m j)).card : ℝ) ≤ (↑(X/p):ℝ) + 1 := by
      exact_mod_cast hc
    have hdiv : (↑(X/p):ℝ) ≤ (X:ℝ)/p := by
      apply (le_div_iff₀ hp0).mpr
      exact_mod_cast Nat.div_mul_le_self X p
    calc _ = (((range X).filter (fun j => p ∣ m j)).card : ℝ)*lossWeight p := by
           rw [← Finset.sum_filter]; simp
         _ ≤ ((X:ℝ)/p+1)*lossWeight p :=
           mul_le_mul_of_nonneg_right (by linarith) hw
         _ = _ := by
           unfold lossWeight
           simp only [add_mul, one_mul, one_div, div_eq_mul_inv, mul_inv_rev]
           ring
  have hcol := Finset.sum_le_sum hcount
  rw [Finset.sum_add_distrib, ←Finset.mul_sum] at hcol
  have hsum : (∑ p ∈ P, (1:ℝ)/((p:ℝ)*((p:ℝ)-1))) ≤ 5/12 :=
    sum_prime_loss (202*X) (by omega)
  have hedge := sum_edge_loss (202*X)
  change (∑ p ∈ P, lossWeight p) ≤ _ at hedge
  push_cast at hedge
  rw [Finset.sum_sub_distrib, Finset.sum_comm] at hrow
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at hrow
  have hx : (100000000:ℝ) ≤ X := by exact_mod_cast hX
  have hmain := mul_le_mul_of_nonneg_left hsum (show 0 ≤ (X:ℝ) by positivity)
  change _ ≤ ∑ j ∈ range X, localProd (m j)
  linarith

end HooleyRefutation

open Finset Filter
namespace HooleyRefutation

private theorem chi_range (n : ℕ) : -1 ≤ chi n ∧ chi n ≤ 1 := by
  unfold chi
  split_ifs <;> norm_num

private noncomputable def epsP (n : ℕ) : ℝ := if n.Prime then chi n else 0

private theorem eps_range (n : ℕ) : -1 ≤ epsP n ∧ epsP n ≤ 1 := by
  unfold epsP
  split_ifs
  · exact chi_range _
  · norm_num

theorem global_pos (n : ℕ) : 0 < globalProd n := by
  apply Finset.prod_pos
  intro p hp
  have hp' : 3 ≤ p := (mem_Icc.mp (mem_filter.mp hp).1).1
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp'
  have hd : 1 < (p : ℝ) * (p-1) := by nlinarith [mul_nonneg (sub_nonneg.mpr h3) (show (0:ℝ) ≤ p by positivity)]
  have hχ := (chi_range p).1
  have hfrac : -1 < chi p / ((p:ℝ)*(p-1)) := by
    apply (lt_div_iff₀ (by linarith)).2
    linarith
  linarith

private theorem global_step (n : ℕ) (hn : 3 ≤ n) : globalProd (n+1) =
    globalProd n * (1 + epsP (n+1) / (((n:ℝ)+1)*n)) := by
  have hi : Icc 3 (n+1) = insert (n+1) (Icc 3 n) :=
    (Finset.insert_Icc_right_eq_Icc_succ (by change 3 ≤ n+1; omega)).symm
  have hnot : n+1 ∉ (Icc 3 n).filter Nat.Prime := by simp
  simp only [globalProd,hi]
  by_cases hp : (n+1).Prime
  · simp [Finset.filter_insert, hp, hnot, epsP, mul_comm]
  · simp [Finset.filter_insert, hp, epsP]

private theorem local_ratio {t e : ℝ} (ht : 2 ≤ t) (hlo : -1 ≤ e) (hhi : e ≤ 1) :
    (t^2-1) ≤ (1+e/((t+1)*t))*t^2 ∧
    (1+e/((t+1)*t))*(t^2-1) ≤ t^2 := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t+1 := by linarith
  constructor
  · field_simp
    nlinarith [mul_nonneg (show 0 ≤ e+1 by linarith) ht0.le]
  · field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ t^2-1 by nlinarith [sq_nonneg (t-2)])]

private theorem global_ratio (n : ℕ) (hn : 100 ≤ n) :
    globalProd 100 * (99/100) ≤ globalProd n * (((n:ℝ)-1) / n) ∧
    globalProd n * ((n:ℝ)/((n:ℝ)-1)) ≤ globalProd 100 * (100/99) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn2 : 2 ≤ (n:ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    have hn0 : 0 < (n:ℝ) := by linarith
    have hnp : 0 < (n:ℝ)+1 := by linarith
    have hnm : 0 < (n:ℝ)-1 := by linarith
    have hf := local_ratio hn2 (eps_range (n+1)).1 (eps_range (n+1)).2
    rw [global_step n (by omega), Nat.cast_add_one]
    constructor
    · apply ih.1.trans
      rw [add_sub_cancel_right, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (global_pos _).le
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hnp).2
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hn0).2
      nlinarith only [hf.1]
    · apply le_trans _ ih.2
      rw [add_sub_cancel_right, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (global_pos _).le
      apply (le_div_iff₀ hnm).2
      rw [mul_assoc, div_mul_eq_mul_div, ← mul_div_assoc]
      apply (div_le_iff₀ hn0).2
      nlinarith only [hf.2]

private theorem global_band (n : ℕ) (hn : 100 ≤ n) :
    globalProd 100 * (99/100) ≤ globalProd n ∧ globalProd n ≤ globalProd 100 * (100/99) := by
  obtain ⟨hl,hu⟩ := global_ratio n hn
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hp : 0 < (n:ℝ) := by linarith
  have hm : 0 < (n:ℝ)-1 := by linarith
  exact ⟨hl.trans (mul_le_of_le_one_right (global_pos n).le ((div_le_one hp).2 (by linarith))),
    (le_mul_of_one_le_right (global_pos n).le ((one_le_div hm).2 (by linarith))).trans hu⟩

private theorem li_lower (m : ℕ) (hm : 2 ≤ m) : ((m:ℝ)-1)/Real.log m ≤ liSum m := by
  have h0 : ∀ k ∈ Icc 2 m, 0 < Real.log (k:ℝ) := by
    intro k hk
    exact Real.log_pos (by exact_mod_cast (show 1 < k from (mem_Icc.mp hk).1))
  have h1 : (∑ _k ∈ Icc 2 m, (1:ℝ)/Real.log m) ≤ liSum m := by
    apply sum_le_sum
    intro k hk
    exact one_div_le_one_div_of_le (h0 k hk) (Real.log_le_log
      (by exact_mod_cast (show 0 < k by have := (mem_Icc.mp hk).1; omega))
      (by exact_mod_cast (mem_Icc.mp hk).2))
  simpa [Nat.card_Icc, Nat.cast_sub (by omega : 2 ≤ m+1), Nat.cast_sub (by omega : 1 ≤ m), sub_eq_add_neg,
    div_eq_mul_inv, add_assoc] using h1

private theorem li_increment (m n : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) :
    liSum m ≤ liSum n ∧ liSum n ≤ liSum m + ((n:ℝ)-m) / Real.log m := by
  have hsplit : Icc 2 n = Icc 2 m ∪ Ioc m n := by
    ext x
    simp only [mem_Icc, mem_union, mem_Ioc]
    omega
  have hdisj : Disjoint (Icc 2 m) (Ioc m n) := by
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    exact (not_lt_of_ge (mem_Icc.mp hk).2) (mem_Ioc.mp hk').1
  have hli : liSum n = liSum m + ∑ k ∈ Ioc m n, 1 / Real.log (k:ℝ) := by
    simp only [liSum, hsplit, Finset.sum_union hdisj]
  rw [hli]
  constructor
  · exact le_add_of_nonneg_right (sum_nonneg fun k hk => one_div_nonneg.mpr
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by have := (mem_Ioc.mp hk).1; omega))))
  · apply add_le_add_right
    have hi : (∑ k ∈ Ioc m n, 1/Real.log (k:ℝ)) ≤ ∑ _k ∈ Ioc m n, 1/Real.log (m:ℝ) := by
      apply sum_le_sum
      intro k hk
      exact one_div_le_one_div_of_le (Real.log_pos (by exact_mod_cast (show 1 < m by omega)))
        (Real.log_le_log (by positivity) (by exact_mod_cast (mem_Ioc.mp hk).1.le))
    simpa [Nat.card_Ioc, Nat.cast_sub hmn, div_eq_mul_inv] using hi

noncomputable def baseWeight (X : ℕ) : ℝ := Real.pi * liSum (200*X) * globalProd 100

theorem weight_band {X n : ℕ} (hX : 1 ≤ X) (hn : 200*X ≤ n) (hn' : n ≤ 202*X) :
    (99/100) * baseWeight X ≤ Real.pi * liSum n * globalProd n ∧
    Real.pi * liSum n * globalProd n ≤ (21/20) * baseWeight X := by
  let m := 200*X
  have hm : 2 ≤ m := by dsimp [m]; omega
  let L := Real.log (m:ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have lower := li_lower m hm
  change ((m:ℝ)-1)/L ≤ liSum m at lower
  have hbase0 : 0 ≤ liSum m := le_trans (div_nonneg (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ m by omega))) hL.le) lower
  have hinc := li_increment m n hm hn
  have hinc' : ((n:ℝ)-m) / L ≤ (1/50 : ℝ) * liSum m := by
    apply le_trans _ (mul_le_mul_of_nonneg_left lower (by norm_num : (0:ℝ) ≤ 1/50))
    rw [← mul_div_assoc]
    apply (div_le_div_iff_of_pos_right hL).2
    have v : 50*n+1 ≤ 51*m := by dsimp [m]; omega
    have v' : 50*(n:ℝ)+1 ≤ 51*m := by exact_mod_cast v
    linarith
  obtain ⟨hg,hh⟩ := global_band n (by omega)
  have hweight := hinc.2.trans (add_le_add_right hinc' _)
  have hlo : liSum m * (globalProd 100 * (99 / 100)) ≤ liSum n * globalProd n :=
    mul_le_mul hinc.1 hg (mul_nonneg (global_pos 100).le (by norm_num)) (hbase0.trans hinc.1)
  have hhi : liSum n * globalProd n ≤ (liSum m + 1/50*liSum m) * (globalProd 100 * (100/99)) :=
    mul_le_mul hweight hh (global_pos n).le (by positivity)
  change (99/100)*(Real.pi*liSum m*globalProd 100) ≤ _ ∧ _ ≤ (21/20)*(Real.pi*liSum m*globalProd 100)
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left hlo Real.pi_pos.le]
  · have hh0 : 0 ≤ Real.pi * liSum m * globalProd 100 := mul_nonneg (mul_nonneg Real.pi_pos.le hbase0) (global_pos _).le
    nlinarith only [mul_le_mul_of_nonneg_left hhi Real.pi_pos.le, hh0]

theorem baseWeight_lower {X : ℕ} (hX : 1 ≤ X) :
    (Real.pi * globalProd 100) * (100 * (X:ℝ) / Real.log ((200*X : ℕ):ℝ)) ≤ baseWeight X := by
  have hm : 2 ≤ 200*X := by omega
  have hL : 0 < Real.log ((200*X : ℕ):ℝ) := Real.log_pos (by exact_mod_cast (show 1 < 200*X by omega))
  have hlow : 100 * (X:ℝ) / Real.log ((200*X : ℕ):ℝ) ≤ liSum (200*X) := by
    apply le_trans _ (li_lower _ hm)
    apply (div_le_div_iff_of_pos_right hL).2
    push_cast
    linarith [show (1:ℝ) ≤ X by exact_mod_cast hX]
  simpa only [baseWeight, mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_of_nonneg_left hlow (mul_nonneg Real.pi_pos.le (global_pos 100).le)

end HooleyRefutation

open Filter Real
namespace HooleyRefutation

/-- Both error bounds are uniform over the entire block. The first uses the
square-root saving from alternating signs, the second one power of the logarithm. -/
theorem block_domination (C : ℝ) (hC : 0 < C) : ∀ᶠ X : ℕ in atTop,
    (4*(202*X:ℝ)*Real.sqrt (202*X:ℝ) ≤ (1/200:ℝ)*X*baseWeight X) ∧
    (∀ n : ℕ, 200*X ≤ n → n ≤ 202*X →
      C*(n:ℝ)/(Real.log (n:ℝ))^(2:ℕ) ≤ (1/200:ℝ)*baseWeight X) := by
  let K := Real.pi * globalProd 100
  have hK : 0 < K := mul_pos Real.pi_pos (global_pos 100)
  obtain ⟨U,hU⟩ := eventually_atTop.mp ((isLittleO_log_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).bound
    (show 0 < K/1000000 by positivity))
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (404*C/K)
  filter_upwards [eventually_ge_atTop (1:ℕ), (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop U,
    hlog] with X hX hUX hlogX
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0:ℝ) < X := by linarith
  let L := Real.log (200*(X:ℝ))
  have hL : 0 < L := Real.log_pos (by linarith)
  have hbase := baseWeight_lower hX
  push_cast at hbase
  change K*(100*(X:ℝ)/L) ≤ baseWeight X at hbase
  have hroot : L ≤ K/1000000 * Real.sqrt (202*(X:ℝ)) := by
    have hu : U ≤ 200*(X:ℝ) := by change U ≤ (X:ℝ) at hUX; linarith
    have h := hU (200*X) hu
    change ‖L‖ ≤ K/1000000 * ‖(200*(X:ℝ))^(1/2:ℝ)‖ at h
    rw [Real.norm_eq_abs, abs_of_pos hL, ← Real.sqrt_eq_rpow, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by positivity))
  have hlarge : 404*C ≤ K*L := by
    change 404*C/K ≤ Real.log (X:ℝ) at hlogX
    have hh : 404*C/K ≤ L := hlogX.trans (Real.log_le_log hx0 (by linarith))
    simpa [mul_comm] using (div_le_iff₀ hK).mp hh
  constructor
  · calc
      _ ≤ ((1/200:ℝ)*(X:ℝ)*(K*(100*(X:ℝ)))) / L := by
        apply (le_div_iff₀ hL).mpr
        calc
          _ ≤ 4*(202*(X:ℝ))*Real.sqrt (202*(X:ℝ))*(K/1000000*Real.sqrt (202*(X:ℝ))) :=
            mul_le_mul_of_nonneg_left hroot (by positivity)
          _ = 4*(202*(X:ℝ))*(K/1000000)*(202*(X:ℝ)) := by
            rw [show 4*(202*(X:ℝ))*Real.sqrt (202*(X:ℝ))*(K/1000000*Real.sqrt (202*(X:ℝ))) =
              4*(202*(X:ℝ))*(K/1000000)*(Real.sqrt (202*(X:ℝ)))^2 by ring,
              Real.sq_sqrt (by positivity)]
          _ ≤ _ := by nlinarith only [mul_nonneg hK.le (sq_nonneg (X:ℝ))]
      _ = (1/200:ℝ)*(X:ℝ)*(K*(100*(X:ℝ)/L)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbase (by positivity)
  · intro n hlo hhi
    have hloR : 200*(X:ℝ) ≤ n := by exact_mod_cast hlo
    have hhiR : (n:ℝ) ≤ 202*X := by exact_mod_cast hhi
    have hlogn : L ≤ Real.log (n:ℝ) := Real.log_le_log (by positivity) hloR
    calc
      _ ≤ C*(202*(X:ℝ))/L^2 := by gcongr
      _ ≤ (1/200:ℝ)*(K*(100*(X:ℝ)/L)) := by
        apply (div_le_iff₀ (sq_pos_of_pos hL)).mpr
        calc
          _ ≤ (1/2:ℝ) * (K*L) * X := by nlinarith only [mul_le_mul_of_nonneg_right hlarge hx0.le]
          _ = _ := by field_simp [hL.ne']; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hbase (by norm_num)

end HooleyRefutation

open Finset Filter
namespace HooleyRefutation

private theorem base_pos (X : ℕ) (hX : 1 ≤ X) : 0 < baseWeight X := by
  apply lt_of_lt_of_le _ (baseWeight_lower hX)
  have hpos : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hl : 0 < Real.log ((200*X : ℕ):ℝ) := Real.log_pos (by exact_mod_cast (show 1 < 200*X by omega))
  exact mul_pos (mul_pos Real.pi_pos (global_pos _)) (div_pos (mul_pos (by norm_num) hpos) hl)

theorem model_imbalance (X : ℕ) (hx : 1 ≤ X)
    (hlocal : (14/25 : ℝ) * X ≤ ∑ j ∈ range X, localProd (200*X+2*j+1)) :
    (1/50 : ℝ) * X * baseWeight X ≤
      ∑ j ∈ range X, (mainTerm (200*X+2*j+1) - mainTerm (200*X+2*j)) := by
  let W := baseWeight X
  have hw : 0 ≤ W := (base_pos X hx).le
  have hJ : (∑ j ∈ range X, (99/100*W*localProd (200*X+2*j+1) - 21/40*W)) ≤
      ∑ j ∈ range X, (mainTerm (200*X+2*j+1) - mainTerm (200*X+2*j)) := by
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    have hO := (weight_band (n := 200*X+2*j+1) hx (by omega) (by omega)).1
    have hE := (weight_band (n := 200*X+2*j) hx (by omega) (by omega)).2
    have hl : 99/100*W*localProd (200*X+2*j+1) ≤ mainTerm (200*X+2*j+1) :=
      mul_le_mul_of_nonneg_right hO (local_nonneg _)
    have he : Even (200*X+2*j) := ⟨100*X+j,by omega⟩
    have hu := mul_le_mul hE (even_factor (200*X+2*j) (by omega) he)
      (local_nonneg _) (mul_nonneg (by norm_num) hw)
    apply sub_le_sub hl
    calc mainTerm (200*X+2*j) ≤ (21/20*W)*(1/2) := hu
      _ = _ := by ring
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hJ
  apply le_trans _ hJ
  have hs := mul_le_mul_of_nonneg_left hlocal (mul_nonneg (by norm_num : (0:ℝ)≤99/100) hw)
  have hxW : 0 ≤ (X:ℝ) * W := mul_nonneg (Nat.cast_nonneg X) hw
  change 1/50 * (X:ℝ) * W ≤ _
  nlinarith only [hs,hxW]

theorem incompatible (C : ℝ)
    (hclaim : ∀ n : ℕ, 4 ≤ n → |rep n - mainTerm n| ≤ C*(n:ℝ)/(Real.log (n:ℝ))^(2:ℕ))
    (hsmall : ∀ᶠ X : ℕ in atTop,
      (4*(202*X:ℝ)*Real.sqrt (202*X:ℝ) ≤ (1/200:ℝ)*X*baseWeight X) ∧
      (∀ n : ℕ, 200*X ≤ n → n ≤ 202*X →
        C*(n:ℝ)/(Real.log (n:ℝ))^(2:ℕ) ≤ (1/200:ℝ)*baseWeight X)) : False := by
  obtain ⟨X, hL, hR, hX⟩ := (local_block.and (hsmall.and (eventually_ge_atTop (1:ℕ)))).exists
  let W := baseWeight X
  have hmain := model_imbalance X hX hL
  have hF : (∑ j ∈ range X, (mainTerm (200*X+2*j+1) - mainTerm (200*X+2*j))) ≤
      ∑ j ∈ range X, ((rep (200*X+2*j+1) - rep (200*X+2*j)) + 1/100 * W) := by
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    have h1 := abs_le.mp ((hclaim (200*X+2*j+1) (by omega)).trans (hR.2 _ (by omega) (by omega)))
    have h2 := abs_le.mp ((hclaim (200*X+2*j) (by omega)).trans (hR.2 _ (by omega) (by omega)))
    dsimp only [W]
    linarith only [h1.1,h2.2]
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hF
  have ha := (le_abs_self _).trans ((actual_block X hX).trans hR.1)
  have hp := mul_pos (show (0:ℝ) < X by exact_mod_cast (show 0 < X by omega)) (base_pos X hX)
  dsimp only [W] at hF
  nlinarith only [hmain,hF,ha,hp]

end HooleyRefutation

theorem Conjectures.Cuts.Refute0288eb36dfaa47d1dfd981c2 : ¬ (
letI := Classical.propDecidable;
∀ A : ℝ, 0 < A →
  ∃ C_hl : ℝ, 0 < C_hl ∧
    ∀ n : ℕ, 4 ≤ n →
      (let chi4 : ℕ → ℝ := fun p =>
         if p % 4 = 1 then 1 else if p % 4 = 3 then -1 else 0;
       let R_rep : ℝ :=
         4 * (∑ u ∈ Finset.Icc 1 ⌊Real.sqrt (n : ℝ)⌋₊,
           (((Finset.Icc 1 ⌊Real.sqrt (n : ℝ)⌋₊).filter
               (fun v : ℕ =>
                 u ^ 2 + v ^ 2 + 2 ≤ n ∧ (n - (u ^ 2 + v ^ 2)).Prime)).card : ℝ));
       let M_main : ℝ :=
         Real.pi *
           (∑ k ∈ Finset.Icc 2 n, (1 / Real.log (k : ℝ))) *
           (∏ p ∈ (Finset.Icc 3 n).filter (fun p : ℕ => p.Prime),
             (1 + (chi4 p) / ((p : ℝ) * ((p : ℝ) - 1)))) *
           (∏ p ∈ (Finset.Icc 2 n).filter (fun p : ℕ => p.Prime ∧ (p ∣ n)),
             ((((p : ℝ) - 1) ^ 2) /
               (((p : ℝ) ^ 2) - (p : ℝ) + (chi4 p))));
       |R_rep - M_main| ≤ C_hl * (n : ℝ) / ((Real.log (n : ℝ)) ^ A))
) := by
  classical
  intro h
  obtain ⟨C, hC, hest⟩ := h 2 (by norm_num)
  apply HooleyRefutation.incompatible C _ (HooleyRefutation.block_domination C hC)
  intro n hn
  have hh := hest n hn
  simp only [Real.rpow_two] at hh
  simp only [HooleyRefutation.rep, HooleyRefutation.mainTerm, HooleyRefutation.liSum,
    HooleyRefutation.globalProd, HooleyRefutation.localProd, HooleyRefutation.lost, HooleyRefutation.chi]
  convert! hh using 1
  congr! 12
