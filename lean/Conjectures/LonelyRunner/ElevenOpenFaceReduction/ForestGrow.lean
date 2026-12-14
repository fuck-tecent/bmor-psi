import Mathlib

open Finset
namespace EFace.Forest
abbrev I := Fin 11

variable {h : ℕ} {a : I → ℕ} {col : I → Fin 2} {r : Fin 2 → ℕ} {m : ℕ}

def Edge (h : ℕ) (a : I → ℕ) (i j : I) : Prop :=
  ∃ p q : ℤ, 0 < p.natAbs ∧ p.natAbs ≤ 378 ∧ 0 < q.natAbs ∧ q.natAbs ≤ 378 ∧
    (h : ℤ) ∣ p * (a i : ℤ) + q * (a j : ℤ)

lemma Edge.symm {i j : I} (e : Edge h a i j) : Edge h a j i := by
  obtain ⟨p,q,hp,up,hq,uq,he⟩ := e
  exact ⟨q,p,hq,uq,hp,up,by rw [add_comm]; exact he⟩

def Closed (h : ℕ) (a : I → ℕ) (T : Finset I) : Prop :=
  ∀ i j, Edge h a i j → i ∈ T → j ∈ T

def Rep (h : ℕ) (a : I → ℕ) (col : I → Fin 2) (r : Fin 2 → ℕ)
    (m : ℕ) (T : Finset I) : Prop :=
  ∃ (B : ℤ) (s : I → ℤ),
    0 < B.natAbs ∧ B.natAbs ≤ 378 ^ (T.card - m) ∧
    ∀ i ∈ T, 0 < (s i).natAbs ∧ (s i).natAbs ≤ 378 ^ (T.card - m) ∧
      (h : ℤ) ∣ B * a i - s i * r (col i)

lemma grow {T : Finset I} (ht : Rep h a col r m T) (hm : m ≤ T.card)
    {i j : I} (hi : i ∈ T) (hj : j ∉ T) (e : Edge h a i j)
    (hc : col i = col j) : Rep h a col r m (insert j T) := by
  obtain ⟨B,s,hB,uB,hs⟩ := ht
  obtain ⟨p,q,hp,up,hq,uq,he⟩ := e
  refine ⟨q*B, fun k => if k = j then -(p*s i) else q*s k, ?_⟩
  rw [card_insert_of_notMem hj, show T.card + 1 - m = T.card - m + 1 by omega,
      pow_succ', Int.natAbs_mul]
  refine ⟨Nat.mul_pos hq hB, Nat.mul_le_mul uq uB, ?_⟩
  intro k hk
  rcases mem_insert.mp hk with rfl|hk
  · simp only [ite_true,Int.natAbs_neg,Int.natAbs_mul]
    obtain ⟨ha,hb,hd⟩ := hs i hi
    refine ⟨Nat.mul_pos hp ha,Nat.mul_le_mul up hb,?_⟩
    rw [← hc]
    convert dvd_sub (dvd_mul_of_dvd_right he B) (dvd_mul_of_dvd_right hd p) using 1
    ring
  · simp only [ite_eq_right (show k ≠ j from fun hkj => hj (hkj ▸ hk)), Int.natAbs_mul]
    obtain ⟨ha,hb,hd⟩ := hs k hk
    refine ⟨Nat.mul_pos hq ha,Nat.mul_le_mul uq hb,?_⟩
    convert dvd_mul_of_dvd_right hd q using 1
    ring

lemma maximal {T : Finset I} (ht : Rep h a col r m T) (hm : m ≤ T.card)
    (hc : ∀ i j, Edge h a i j → col i = col j) :
    ∃ S : Finset I, T ⊆ S ∧ Rep h a col r m S ∧ Closed h a S := by
  classical
  let W := univ.filter (fun S : Finset I => T ⊆ S ∧ Rep h a col r m S)
  have hw : T ∈ W := mem_filter.mpr ⟨mem_univ _,Subset.rfl,ht⟩
  obtain ⟨S,hs,hmax⟩ := W.exists_max_image card ⟨T,hw⟩
  obtain ⟨-,hsub,hrep⟩ := mem_filter.mp hs
  refine ⟨S,hsub,hrep,?_⟩
  intro i j he hi
  by_contra hj
  have hg := grow hrep (hm.trans (card_le_card hsub)) hi hj he (hc i j he)
  have hx := hmax (insert j S) (mem_filter.mpr
    ⟨mem_univ _,hsub.trans (subset_insert _ _),hg⟩)
  rw [card_insert_of_notMem hj] at hx
  omega

lemma positive {T : Finset I} (ht : Rep h a col r m T) :
    ∃ (B : ℕ) (s : I → ℤ),
      0 < B ∧ B ≤ 378 ^ (T.card - m) ∧
      ∀ i ∈ T, 0 < (s i).natAbs ∧ (s i).natAbs ≤ 378 ^ (T.card - m) ∧
        (h : ℤ) ∣ (B : ℤ) * a i - s i * r (col i) := by
  obtain ⟨B,s,hB,uB,hs⟩ := ht
  rcases le_total 0 B with hp|hp
  · exact ⟨B.natAbs,s,hB,uB,by simpa only [Int.natCast_natAbs, abs_of_nonneg hp] using hs⟩
  · refine ⟨B.natAbs,fun i => -s i,hB,uB,?_⟩
    intro i hi
    obtain ⟨ha,hb,hd⟩ := hs i hi
    rw [Int.natAbs_neg, Int.natCast_natAbs, abs_of_nonpos hp]
    refine ⟨ha,hb,?_⟩
    convert (dvd_neg.mpr hd) using 1
    ring

end EFace.Forest
