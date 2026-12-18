import Conjectures.BenGreen.ParityPredecessor.Base53

noncomputable section
open Finset Filter
open scoped Classical
namespace BG53.TII

lemma split {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (f : ℕ → ℝ) :
    ∑ m ∈ Ioc i k, f m = (∑ m ∈ Ioc i j, f m) + ∑ m ∈ Ioc j k, f m := by
  have h : Ioc i k = Ioc i j ∪ Ioc j k := by
    ext m
    simp only [mem_Ioc, mem_union]
    omega
  have d : Disjoint (Ioc i j) (Ioc j k) := by
    rw [Finset.disjoint_left]
    simp only [mem_Ioc]
    omega
  rw [h, sum_union d]

lemma sumBound (s : Finset ℕ) (f : ℕ → ℝ) (B : ℝ) (h : ∀ n ∈ s, |f n| ≤ B) :
    |∑ n ∈ s, f n| ≤ (s.card : ℝ) * B := by
  exact (abs_sum_le_sum_abs f s).trans (by
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul s (fun n => |f n|) B h)

lemma pref (f : ℕ → ℝ) (T B Q : ℝ) (ht : 0 ≤ T) (hb : 0 ≤ B)
    (hsmall : (2*T+1)*B ≤ Q) (hf : ∀ m, |f m| ≤ B)
    (k y : ℕ) (hy : y ≤ 2^k)
    (hh : ∀ M : ℕ, T ≤ M → 2*M ≤ y → |∑ m ∈ Ioc M (2*M), f m| ≤ Q) :
    |∑ m ∈ Ioc 0 y, f m| ≤ (2*(k:ℝ)+1)*Q := by
  have hq : B ≤ Q := le_trans (le_mul_of_one_le_left hb (by linarith : 1 ≤ 2*T+1)) hsmall
  have hQ : 0 ≤ Q := hb.trans hq
  have small : ∀ z : ℕ, (z:ℝ) ≤ 2*T+1 → |∑ m ∈ Ioc 0 z, f m| ≤ Q := by
    intro z hz
    refine (sumBound _ _ B (fun m _ => hf m)).trans ?_
    rw [Nat.card_Ioc, Nat.sub_zero]
    exact (mul_le_mul_of_nonneg_right hz hb).trans hsmall
  induction k generalizing y with
  | zero =>
    have gy : (y : ℝ) ≤ 1 := by exact_mod_cast (show y ≤ 1 from hy)
    simpa using small y (by linarith)
  | succ k ih =>
    let M := y/2
    have hm : 2*M ≤ y := Nat.mul_div_le _ _
    have hy' : y ≤ 2*M+1 := by dsimp [M]; omega
    have hmy : (y:ℝ) ≤ 2*(M:ℝ)+1 := by exact_mod_cast hy'
    by_cases htM : T ≤ M
    · have hM : M ≤ 2^k := by rw [pow_succ] at hy; omega
      have hp := ih M hM (fun z a b => hh z a (by omega))
      have hd := hh M htM hm
      have he : |∑ m ∈ Ioc (2*M) y, f m| ≤ Q := by
        refine (sumBound _ _ B (fun m _ => hf m)).trans ?_
        rw [Nat.card_Ioc]
        have h1 : ((y-2*M:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show y-2*M ≤ 1 by omega)
        exact (mul_le_of_le_one_left hb h1).trans hq
      rw [split (Nat.zero_le _) hm, split (Nat.zero_le _) (show M ≤ 2*M by omega)]
      refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl |>.trans ?_)
      push_cast
      linarith only [hp,hd,he]
    · have hz := small y (by linarith)
      exact hz.trans (le_mul_of_one_le_left hQ (by simp; positivity))

lemma interval (f : ℕ → ℝ) (T B Q : ℝ) (ht : 0 ≤ T) (hb : 0 ≤ B)
    (hsmall : (2*T+1)*B ≤ Q) (hf : ∀ m, |f m| ≤ B)
    (k W y : ℕ) (hw : W ≤ y) (hy : y ≤ 2^k)
    (hh : ∀ M : ℕ, T ≤ M → 2*M ≤ y → |∑ m ∈ Ioc M (2*M), f m| ≤ Q) :
    |∑ m ∈ Ioc W y, f m| ≤ 2*(2*(k:ℝ)+1)*Q := by
  have hp := pref f T B Q ht hb hsmall hf k y hy hh
  have hw' := pref f T B Q ht hb hsmall hf k W (hw.trans hy)
    (fun m hm h => hh m hm (h.trans hw))
  have eq := split (Nat.zero_le _) hw f
  rw [show ∑ m ∈ Ioc W y, f m = (∑ m ∈ Ioc 0 y, f m) - ∑ m ∈ Ioc 0 W, f m by linarith only [eq]]
  exact (abs_sub _ _).trans (by linarith only [hp,hw'])

end BG53.TII
