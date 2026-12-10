import Conjectures.Goldbach.KcTargetThm12Existence.StoreChangedTop
import Conjectures.Goldbach.KcTargetThm12Existence.StrongStateFrame

open Finset ChowlaRUON ChowlaRMC Classical
open KCSevenOverlap
open scoped BigOperators

namespace KcThm26.CM.MomentParams

noncomputable section

variable (P : MomentParams)

theorem storeBlock_nonzero_of_live {m : ℕ} {n : P.Memory} {r : P.StoreRow} {v : P.states}
    (h : P.liveInBlock m n r v) : P.storeBlock m n r v ≠ 0 := by
  unfold liveInBlock at h
  rw [storeBlock, ite_eq_left h]
  exact one_ne_zero

theorem store_pair_split_of_relative {m : ℕ} {n : P.Memory} {r r' : P.StoreRow}
    {v : P.states} (hH : 4 ≤ P.H) (hlive : P.liveInBlock m n r v)
    (hlive' : P.liveInBlock m n r' v) (he : 1 < (P.storePairLabels r r' v).e) :
    StorePairLabels.Split P (P.storePairLabels r r' v) := by
  have hdpos : 0 < r.2.val := hlive.1.symm ▸
    Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (P.state_props r.1.1.property).2.1)
  have hdne : r.2.val ≠ r'.2.val := by
    intro heq
    have h1 : (P.storePairLabels r r' v).e = 1 := by
      change r.2.val / r.2.val.gcd r'.2.val = 1
      rw [← heq, Nat.gcd_self, Nat.div_self hdpos]
    exact he.ne' h1
  exact P.storePairLabels_split hH hdne (P.storeBlock_nonzero_of_live hlive)
    (P.storeBlock_nonzero_of_live hlive')

theorem store_pair_fixed_g {r r' : P.StoreRow} {v : P.states} {E : ℕ}
    (h : StorePairLabels.Split P (P.storePairLabels r r' v))
    (he : (P.storePairLabels r r' v).e = E) : (P.storePairLabels r r' v).g = r.2.val / E := by
  change (P.storePairLabels r r' v).g = (P.storePairLabels r r' v).d / E
  rw [h.d_eq, he, Nat.mul_div_cancel _ (he ▸ zero_lt_one.trans h.e_one_lt)]

theorem store_pair_frame_dvd {m : ℕ} {n : P.Memory} {r r' : P.StoreRow}
    {v : P.states} {E : ℕ} (hlive : P.liveInBlock m n r v) (hlive' : P.liveInBlock m n r' v)
    (h : StorePairLabels.Split P (P.storePairLabels r r' v))
    (he : (P.storePairLabels r r' v).e = E) :
    ((r.2.val / E : ℕ) : ℤ) ∣ det r.1.1.val.1 r'.1.1.val.1 := by
  rw [← P.store_pair_fixed_g h he]
  apply det_dvd_of_common_frame (v := v.val.1) (P.state_props v.property).1
  · have hd : ((P.storePairLabels r r' v).g : ℤ) ∣ (r.2.val : ℤ) := by
      exact_mod_cast Nat.gcd_dvd_left r.2.val r'.2.val
    exact hd.trans (hlive.1.symm ▸ hlive.2.1.2.2.2.2)
  · have hd : ((P.storePairLabels r r' v).g : ℤ) ∣ (r'.2.val : ℤ) := by
      exact_mod_cast Nat.gcd_dvd_right r.2.val r'.2.val
    exact hd.trans (hlive'.1.symm ▸ hlive'.2.1.2.2.2.2)

theorem store_pair_memory_line {m : ℕ} {n : P.Memory} {r r' : P.StoreRow}
    {v : P.states} {B p : ℕ} [Fact p.Prime] (hH : 4 ≤ P.H)
    (hlive' : P.liveInBlock m n r' v) (hb : (P.storePairLabels r r' v).b' = B)
    (hp : p ∣ B) : P.atPrime n p = some (line p r'.1.1.val.1) := by
  have hdiv : p ∣ departing r'.1.1.val v.val := by
    change p ∣ (P.storePairLabels r r' v).b'
    rwa [hb]
  exact (P.storeBlock_departure_prime hH (P.storeBlock_nonzero_of_live hlive') p Fact.out hdiv).2

theorem store_live_strong_frame {m : ℕ} {n : P.Memory} {r : P.StoreRow}
    {v : P.states} (hlive : P.liveInBlock m n r v) (hstrong : P.strongGood r.1.1)
    (q : ℤ) (hq : 1 ≤ q) (hqY : (q : ℝ) ≤ (P.Y : ℝ) ^ (49 / 100 : ℝ)) :
    (P.Y : ℝ) ^ (-51 / 100 : ℝ) <
      distInt ((q : ℝ) * (-(r.2.val : ℝ) * rrel P.r r.1.1.val.1)) := by
  obtain ⟨hb, _⟩ := P.admissible_divisor r.1.1.property hlive.2.1
  let d := divisor r.1.1.val v.val
  let b := r.1.1.val.2 / d
  have hd : r.1.1.val.2 / b = r.2.val :=
    (Nat.div_div_self (Nat.gcd_dvd_left _ _) (P.state_props r.1.1.property).2.1).trans hlive.1.symm
  exact P.strongGood_frame hstrong hb hd q hq hqY

/-- Actual model C.7, using the strong test at the first row and the
common terminal memory of the second rows. -/
theorem exists_store_changed_top_bound_strong :
    ∃ Y₀ C : ℝ, 1 ≤ Y₀ ∧ 0 < C ∧
    ∀ (P : MomentParams) (m : ℕ) (n : P.Memory) (r : P.StoreRow)
      (S : Finset (P.states × P.StoreRow)) (B E t : ℕ),
      Y₀ ≤ (P.Y : ℝ) → 4 ≤ P.H → 0 < P.s → 1 < E →
      P.Jp.erase t ⊆ range t → 0 ≤ P.lam 1 →
      (∀ i < t, 7 * P.lam (i + 1) ≤ P.lam (i + 2)) →
      t ∈ P.storeChangedIndices E → P.strongGood r.1.1 →
      (∀ a ∈ S, P.liveInBlock m n r a.1 ∧ P.liveInBlock m n a.2 a.1 ∧
        (P.storePairLabels r a.2 a.1).b' = B ∧ (P.storePairLabels r a.2 a.1).e = E) →
      (S.card : ℝ) ≤ C * (P.Y : ℝ) ^ (199 / 200 : ℝ) := by
  classical
  obtain ⟨Y₀, C, hY₀, hC, hbase⟩ := exists_store_changed_top_bound
  refine ⟨Y₀, C, hY₀, hC, ?_⟩
  intro P m n r S B E t hY hH hs hE hLower hLam hStep ht hsG hS
  obtain hEmpty | ⟨a₀, ha₀⟩ := S.eq_empty_or_nonempty
  · rw [hEmpty, card_empty, Nat.cast_zero]
    have hYpos : (0 : ℝ) < (P.Y : ℝ) := by linarith
    positivity
  refine hbase P m n r S B E t hY hH hs hE hLower hLam hStep ht hS ?_ ?_
  · exact P.store_live_strong_frame (hS a₀ ha₀).1 hsG
  have hY' : 1 ≤ P.Y := by exact_mod_cast hY₀.trans hY
  let L₀ := P.storePairLabels r a₀.2 a₀.1
  have hEeq : L₀.e = E := (hS a₀ ha₀).2.2.2
  have hBeq : L₀.b' = B := (hS a₀ ha₀).2.2.1
  have hsplit := P.store_pair_split_of_relative hH (hS a₀ ha₀).1 (hS a₀ ha₀).2.1 (hEeq.symm ▸ hE)
  have htop := StorePairLabels.changed_top P hsplit hH t hLower hY' hLam hStep (hEeq.symm ▸ ht)
  let p := factors P.lam P.H P.Jp B t
  have hpEq : L₀.rightDepartureFactor P t = p := by
    simp only [StorePairLabels.rightDepartureFactor, hBeq, p]
  have hprime : p.Prime := hpEq ▸ htop.p'_mark.1
  let : Fact p.Prime := ⟨hprime⟩
  have hpd : p ∣ B := hpEq ▸ hBeq ▸ htop.p'_divides_b'
  have hpg : ¬ p ∣ r.2.val / E := by
    have hgcol : L₀.g ∣ L₀.col := by
      refine ⟨L₀.e * L₀.e' * L₀.s, ?_⟩
      rw [hsplit.col_eq]
      ac_rfl
    have hgeq := P.store_pair_fixed_g hsplit hEeq
    intro hpg
    exact htop.p'_not_divides_col ((hpEq.symm ▸ hgeq.symm ▸ hpg).trans hgcol)
  let z (a : P.states × P.StoreRow) := a.2.1.1.val.1
  let Z := S.image z
  have hgdet (a : P.states × P.StoreRow) (ha : a ∈ S) :
      ((r.2.val / E : ℕ) : ℤ) ∣ det r.1.1.val.1 (z a) := by
    have h := hS a ha
    exact P.store_pair_frame_dvd h.1 h.2.1
      (P.store_pair_split_of_relative hH h.1 h.2.1 (h.2.2.2.symm ▸ hE)) h.2.2.2
  have hline (a : P.states × P.StoreRow) (ha : a ∈ S) :
      P.atPrime n p = some (line p (z a)) :=
    P.store_pair_memory_line hH (hS a ha).2.1 (hS a ha).2.2.1 hpd
  have hZ (z' : Point) (hz : z' ∈ Z) :
      Int.gcd z'.1 z'.2 = 1 ∧ ((r.2.val / E : ℕ) : ℤ) ∣ det r.1.1.val.1 z' := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    exact ⟨(P.state_props a.2.1.1.property).1, hgdet a ha⟩
  have hL (z₁ : Point) (hz₁ : z₁ ∈ Z) (z₂ : Point) (hz₂ : z₂ ∈ Z) : line p z₁ = line p z₂ := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz₁
    obtain ⟨a', ha', rfl⟩ := mem_image.mp hz₂
    exact Option.some.inj ((hline a ha).symm.trans (hline a' ha'))
  obtain ⟨γ₁, γ₂, hγ, hγZ⟩ :=
    common_modular_line hpg r.1.1.val.1 (P.state_props r.1.1.property).1 Z hZ hL
  exact ⟨γ₁, γ₂, hγ, fun a ha => hγZ (z a) (mem_image_of_mem z ha)⟩


end

end KcThm26.CM.MomentParams
