import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Starts
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Direct
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Wheel

/-!
The central interval contains enough complete periods of the wheel to
give a uniform lower bound for every start class. Summing over the
admissible classes counts a given start at most once for each target.
An average over targets then supplies the disjoint extraction bound.
-/

namespace FixedCluster
open Finset

theorem starts_lower {X W b : ℕ} (hW : 0 < W) (hb : b < W) (hX : 100 * W ≤ X) :
    X ≤ 30 * W * (starts X W b).card := by
  let q := (2 * X / 5 - X / 3) / W
  let f (i : ℕ) := W * (X / 3 / W + (i + 1)) + b
  have hc : q - 1 ≤ (starts X W b).card := by
    rw [← card_range (q-1)]
    apply card_le_card_of_injOn f
    · intro i hi
      have h := mem_range.mp hi
      have hmul := Nat.mul_le_mul_left W (show i + 1 + 1 ≤ q by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      have hm : W * q ≤ 2 * X / 5 - X / 3 := Nat.mul_div_le _ _
      have hdiv := Nat.div_add_mod (X / 3) W
      have hmod := Nat.mod_lt (X / 3) hW
      have hlow := Nat.mul_le_mul_left W (show 1 ≤ i+1 by omega)
      rw [Nat.mul_one] at hlow
      apply mem_starts.mpr
      refine ⟨?_, ?_, ?_⟩
      · unfold f
        rw [Nat.mul_add]
        omega
      · unfold f
        rw [Nat.mul_add]
        omega
      · unfold f
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    · intro i _ j _ he
      have e := Nat.eq_of_mul_eq_mul_left hW (Nat.add_right_cancel he)
      omega
  have hdiv : 2 * X / 5 - X / 3 < W * (q+1) := Nat.lt_mul_div_succ _ hW
  rw [Nat.mul_add,Nat.mul_one] at hdiv
  refine le_trans ?_ (Nat.mul_le_mul_left (30 * W) hc)
  rw [Nat.mul_assoc, Nat.mul_sub, Nat.mul_one]
  omega

theorem starts_upper (X W b : ℕ) : (starts X W b).card ≤ X := by
  unfold starts
  refine (card_filter_le _ _).trans ?_
  rw [Nat.card_Ioc]
  omega

private theorem combine {E T : Finset ℕ} {X W H B K L : ℕ}
    (hW : 0 < W) (hT : W ≤ T.card * L^(2*K)) (hlog : 30*(H+1) ≤ L)
    (s : ℕ → Finset ℕ) (hsize : ∀ b ∈ T, X ≤ 30*W*(starts X W b).card)
    (hc : ∀ b ∈ T, E.card * (starts X W b).card ≤
      (∑ N ∈ E, ((s N).filter fun n => n % W = b).card) * L^B) :
    E.card * (X * (H+1)) ≤
      (∑ N ∈ E, ((s N).filter fun n => n % W ∈ T).card) * L^(B+2*K+1) := by
  let c (N b : ℕ) := ((s N).filter fun n => n % W = b).card
  let total := ∑ N ∈ E, ((s N).filter fun n => n % W ∈ T).card
  have he : ∑ b ∈ T, ∑ N ∈ E, c N b = total := by
    rw [sum_comm]
    exact sum_congr rfl fun N _ =>
      sum_card_fiberwise_eq_card_filter (s N) T (fun n => n % W)
  have hsum : T.card * (E.card * X) ≤ 30 * W * (total * L^B) := by
    calc
      _ = ∑ _b ∈ T, E.card * X := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ b ∈ T, 30*W * ((∑ N ∈ E, c N b) * L^B) := by
        apply sum_le_sum
        intro b hb
        calc
          _ ≤ E.card * (30 * W * (starts X W b).card) := Nat.mul_le_mul_left _ (hsize b hb)
          _ = 30 * W * (E.card * (starts X W b).card) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (hc b hb)
      _ = _ := by rw [← mul_sum, ← sum_mul, he]
  have hbase : E.card * X ≤ 30 * (total * L^(B+2*K)) := by
    apply Nat.le_of_mul_le_mul_left _ hW
    calc
      _ ≤ (T.card * L^(2*K)) * (E.card * X) := Nat.mul_le_mul_right _ hT
      _ = (T.card * (E.card * X)) * L^(2*K) := by ring
      _ ≤ (30 * W * (total * L^B)) * L^(2*K) := Nat.mul_le_mul_right _ hsum
      _ = _ := by rw [pow_add]; ring
  calc
    _ = (E.card * X) * (H+1) := by ring
    _ ≤ (30 * (total * L^(B+2*K))) * (H+1) := Nat.mul_le_mul_right _ hbase
    _ = (total * L^(B+2*K)) * (30*(H+1)) := by ring
    _ ≤ (total * L^(B+2*K)) * L := Nat.mul_le_mul_left _ hlog
    _ = _ := by rw [pow_succ, ← Nat.mul_assoc]

theorem finish {K m U H D W X a B : ℕ} {E : Finset ℕ}
    (hK : 2 ≤ K) (hm : 2 ≤ m) (hU : U = (2*K).factorial) (hH : H = U*K)
    (hHX : H ≤ X/100) (hD : D ≤ Nat.log 2 X) (hW : W = primorial D)
    (hWX : 100*W ≤ X) (hE : E.Nonempty) (hsub : E ⊆ Icc X (2*X))
    (ha : Even a) (hlog : 30*(H+1) ≤ 1+Nat.log 2 X)
    (hcount : ∀ b ∈ wheelShifts K D a,
      E.card * (starts X W b).card ≤
        (∑ N ∈ E, ((starts X W b).filter fun n => m ≤ (pairHits K U N n).card).card)
          * (1+Nat.log 2 X)^B) :
    ∃ N ∈ E, good m H (B+2*K+1) X N := by
  let s (N : ℕ) := (Ioc (X/3) (2*X/5)).filter fun n => m ≤ (pairHits K U N n).card
  let T := wheelShifts K D a
  let t (N : ℕ) := (s N).filter fun n => n % W ∈ T
  have hw : 0 < W := by rw [hW]; exact primorial_pos D
  have hsh : W ≤ T.card * (1 + Nat.log 2 X)^(2*K) := by
    rw [hW]
    exact wheelShifts_card_log ha hD
  have htotal : E.card * (X * (H+1)) ≤
      (∑ N ∈ E, (t N).card) * (1 + Nat.log 2 X)^(B+2*K+1) := by
    apply combine hw hsh hlog s
    · intro b hb
      exact starts_lower hw (by rw [hW]; exact wheelShifts_lt hb) hWX
    · intro b hb
      simpa only [s, starts, filter_filter, and_comm] using hcount b hb
  have hgood : ∃ N ∈ E, X*(H+1) ≤ (t N).card * (1 + Nat.log 2 X)^(B+2*K+1) := by
    by_contra! h
    have hlt := sum_lt_sum_of_nonempty hE h
    rw [← sum_mul,sum_const,smul_eq_mul] at hlt
    exact (not_lt_of_ge htotal) hlt
  obtain ⟨N, hNE, hen⟩ := hgood
  have hN := mem_Icc.mp (hsub hNE)
  have hpos : 0 < H := by
    rw [hH,hU]
    exact Nat.mul_pos (Nat.factorial_pos _) (by omega)
  refine ⟨N, hNE, extract_direct hm (Nat.pos_of_mul_pos_right (hH ▸ hpos))
    hH.ge hHX hN.1 hN.2 ?_ hen⟩
  intro n hn
  have hs := mem_filter.mp (mem_filter.mp hn).1
  exact ⟨(mem_Ioc.mp hs.1).1,(mem_Ioc.mp hs.1).2,hs.2⟩

end FixedCluster
