import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomCompare

namespace OrdinaryPairInput
open Finset Filter Topology

private noncomputable def core (X : ℝ) := Icc 2 (⌊X⌋₊ - 1 - 1)
private def ix (j n : ℕ) := n - 1 + j

private lemma idx {X : ℝ} {j : ℕ} (hj : j ≤ 3) {n : ℕ} (hn : n ∈ core X) :
    ix j n ∈ Icc 1 ⌊X⌋₊ := by
  simp only [core, mem_Icc, ix] at *
  omega

private lemma inj (X : ℝ) (j : ℕ) : Set.InjOn (ix j) ↑(core X) := by
  intro a ha b hb he
  simp only [core, mem_coe, mem_Icc, ix] at *
  omega

private lemma moved (X : ℝ) (j : ℕ) (hj : j ≤ 3) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ n ∈ core X, f (ix j n)) ≤ ∑ n ∈ Icc 1 ⌊X⌋₊, f n := by
  rw [← sum_image (inj X j)]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun _ hn => idx hj hn)
    (fun n _ _ => hf n)

private lemma trim (X : ℝ) (j : ℕ) (hj : j ≤ 3) (f : ℕ → ℝ)
    (hf : ∀ n ∈ Icc 1 ⌊X⌋₊, |f n| ≤ 256) :
    |(∑ n ∈ core X, f (ix j n)) - ∑ n ∈ Icc 1 ⌊X⌋₊, f n| ≤ 768 := by
  have hs : (core X).image (ix j) ⊆ Icc 1 ⌊X⌋₊ :=
    image_subset_iff.mpr fun _ hn => idx hj hn
  rw [← sum_image (inj X j), abs_sub_comm, ← sum_sdiff_eq_sub hs]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun n hn =>
    hf n (mem_sdiff.mp hn).1).trans ?_)
  rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hs, card_image_of_injOn (inj X j)]
  have h : (Icc 1 ⌊X⌋₊).card - (core X).card ≤ 3 := by
    simp only [core, Nat.card_Icc]
    omega
  linarith [show (((Icc 1 ⌊X⌋₊).card - (core X).card : ℕ) : ℝ) ≤ 3 by exact_mod_cast h]

private lemma wide (X : ℝ) (hx : 3 ≤ X) (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ ⌊X⌋₊+3) :
    |target X n| ≤ 4 := by
  have hnX : (n:ℝ) ≤ X^2 := calc
    _ ≤ (⌊X⌋₊:ℝ)+3 := by exact_mod_cast hn'
    _ ≤ X^2 := by nlinarith [Nat.floor_le (show 0 ≤ X by linarith)]
  have h := (S_bounds (X^2) (by nlinarith) n hn hnX).2.2
  have he : Z X n + 1/2 = 4*(Z (X^2) n + 1/2) := by
    unfold Z
    rw [sub_add_cancel, sub_add_cancel, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [u, u, Real.log_pow]
    push_cast
    ring
  have h' : S X n ≤ Z X n + 1/2 := by
    unfold Z S
    rw [sub_add_cancel]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨pr,dv,nz⟩ := Nat.mem_primeFactors.mp hp
    unfold wt
    split
    · exact le_mul_of_one_le_left (sq_nonneg _) (by
        exact_mod_cast (show 1 ≤ n.factorization p from pr.factorization_pos_of_dvd nz dv))
    · positivity
  have hs : 0 ≤ S X n := sum_nonneg fun p _ => by unfold wt; split <;> positivity
  unfold target
  rw [abs_le]
  constructor <;> linarith

private lemma prod_err {a b c d : ℝ} (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |a*b-c*d| ≤ |a-c|+|b-d| := by
  rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb)
    (mul_le_of_le_one_left (abs_nonneg _) hc)

private theorem liftPair (j d : ℕ) (hjd : j+d ≤ 3)
    (φ : ℝ → ℝ) (hφ : φ = id ∨ φ = fun x => x^2) (L : ℝ)
    (ht : Tendsto (fun X => avg X (fun n => φ (target X n)*φ (target X (n+d))))
      atTop (𝓝 L)) :
    Tendsto (fun X => (∑ n ∈ core X, φ (Z X (ix j n))*φ (Z X (ix (j+d) n))) / X)
      atTop (𝓝 L) := by
  have hlim := (S_approx.const_mul 4).add ((tendsto_const_nhds (x:=(768:ℝ))).div_atTop
    tendsto_id)
  rw [mul_zero, zero_add] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [sub_zero] using ht.sub hlim)
    (by simpa only [add_zero] using ht.add hlim)
  all_goals
    filter_upwards [eventually_ge_atTop (3:ℝ)] with X hx
    let A := fun n => φ (Z X (ix j n))*φ (Z X (ix (j+d) n))
    let B := fun n => φ (target X n)*φ (target X (n+d))
    let E := fun n => |Z X n + 1/2 - S X n|
    have hb (n : ℕ) (hn : n ∈ Icc 1 ⌊X⌋₊) : |B n| ≤ 256 := by
      have h (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ ⌊X⌋₊+3) : |φ (target X k)| ≤ 16 := by
        have hw := wide X hx k hk hk'
        rcases hφ with hh|hh <;> rw [hh]
        · simp only [id_eq]; linarith
        · rw [abs_pow]; nlinarith [abs_nonneg (target X k)]
      obtain ⟨l,r⟩ := mem_Icc.mp hn
      unfold B
      rw [abs_mul]
      exact (mul_le_mul (h n l (by omega)) (h (n+d) (by omega) (by omega))
        (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have ea (n : ℕ) (hn : n ∈ core X) :
        |A n - B (ix j n)| ≤ 2 * E (ix j n) + 2 * E (ix (j+d) n) := by
      have HH (k : ℕ) (hk : k ≤ 3) :
          |φ (Z X (ix k n))| ≤ 1 ∧ |φ (target X (ix k n))| ≤ 1 ∧
          |φ (Z X (ix k n))-φ (target X (ix k n))| ≤ 2 * E (ix k n) := by
        obtain ⟨l,r⟩ := mem_Icc.mp (idx hk hn)
        obtain ⟨s,z,t⟩ := S_bounds X (by linarith) _ l
          ((Nat.cast_le.mpr r).trans (Nat.floor_le (by linarith)))
        have a : |Z X (ix k n)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have b : |target X (ix k n)| ≤ 1 := by
          unfold target
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have c : |Z X (ix k n)-target X (ix k n)| = E (ix k n) := by
          unfold E target; congr 1; ring
        rcases hφ with hh|hh <;> rw [hh]
        · simp only [id_eq]
          exact ⟨a,b,by linarith [abs_nonneg (Z X (ix k n)-target X (ix k n))]⟩
        · simp only [abs_pow]
          refine ⟨pow_le_one₀ (abs_nonneg _) a, pow_le_one₀ (abs_nonneg _) b, ?_⟩
          rw [sq, sq, two_mul, ← c]
          exact prod_err a b
      unfold A B
      rw [show ix j n + d = ix (j+d) n by unfold ix; omega]
      exact (prod_err (HH _ hjd).1 (HH j (by omega)).2.1).trans
        (add_le_add (HH j (by omega)).2.2 (HH _ hjd).2.2)
    have err := (abs_sum_le_sum_abs _ _).trans (sum_le_sum ea)
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at err
    have ej := moved X j (by omega) E (fun _ => abs_nonneg _)
    have ek := moved X _ hjd E (fun _ => abs_nonneg _)
    have eb := trim X j (by omega) B hb
    rw [abs_le] at eb err
    unfold avg
    first
    | change (∑ n ∈ Icc 1 ⌊X⌋₊, B n) / X - (4*((∑ n ∈ Icc 1 ⌊X⌋₊, E n)/X)+768/X)
        ≤ (∑ n ∈ core X, A n)/X
    | change (∑ n ∈ core X, A n)/X ≤ (∑ n ∈ Icc 1 ⌊X⌋₊, B n) / X +
        (4*((∑ n ∈ Icc 1 ⌊X⌋₊, E n)/X)+768/X)
    have xp : 0 < X := by linarith
    field_simp
    linarith only [eb,err,ej,ek]

theorem finish (h1 : Tendsto (fun X => avg X (target X)) atTop (nhds 0))
    (h2 : Tendsto (fun X => avg X (fun n => target X n ^ 2)) atTop (nhds (1/24)))
    (hi1 : indep 1 (fun X n => target X n ^ 2)) (hi3 : indep 3 target) :
    let N := fun X : ℝ => ⌊X⌋₊ - 1
    Filter.Tendsto (fun X : ℝ => (∑ n ∈ Finset.Icc 2 (N X - 1),
      ((Z X n * Z X (n+1))^2 + (Z X (n-1) + Z X (n+2))^2/49)) / X)
      Filter.atTop (nhds (1/576 + 1/(49*12))) := by
  unfold indep at hi1 hi3
  have ha := liftPair 1 1 (by decide) (fun x => x^2) (Or.inr rfl) (1/576) (by
    simpa only [sub_add_cancel, show (0:ℝ)+(1/24)^2 = 1/576 by norm_num] using
      hi1.add (h2.pow 2))
  have hb := liftPair 0 3 (by decide) id (Or.inl rfl) 0 (by
    simpa only [sub_add_cancel, id_eq, show (0:ℝ)+0^2 = 0 by norm_num] using
      hi3.add (h1.pow 2))
  have hc (j : ℕ) (hj : j ≤ 3) := liftPair j 0 hj id (Or.inl rfl) (1/24) (by
    simpa only [Nat.add_zero, id_eq, sq] using h2)
  have hh := ha.add ((((hc 0 (by decide)).add (hb.const_mul 2)).add
    (hc 3 (by decide))).div_const 49)
  rw [show (1:ℝ)/576 + (1/24 + 2*0 + 1/24)/49 = 1/576 + 1/(49*12) by norm_num] at hh
  refine hh.congr fun X => ?_
  change _ = (∑ n ∈ core X, ((Z X n * Z X (n+1))^2 +
    (Z X (n-1) + Z X (n+2))^2/49)) / X
  have he : ∀ n ∈ core X, ((Z X n * Z X (n+1))^2 +
      (Z X (n-1) + Z X (n+2))^2/49) =
      Z X (ix 1 n)^2 * Z X (ix (1+1) n)^2 +
        (Z X (ix 0 n)*Z X (ix 0 n) + 2*(Z X (ix 0 n)*Z X (ix 3 n)) +
          Z X (ix 3 n)*Z X (ix 3 n))/49 := by
    intro n hn
    have h : 2 ≤ n := (mem_Icc.mp hn).1
    rw [show ix 1 n = n by unfold ix; omega,
      show ix (1+1) n = n+1 by unfold ix; omega,
      show ix 0 n = n-1 by unfold ix; omega,
      show ix 3 n = n+2 by unfold ix; omega]
    ring
  rw [sum_congr rfl he]
  simp only [id_eq, Nat.add_zero, Nat.zero_add, sum_add_distrib, ← sum_div, ← mul_sum]
  ring

end OrdinaryPairInput
