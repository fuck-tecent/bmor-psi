import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.CountDefs
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.MarkLabel

/-! A separated pair of prime intervals requires one rectangular estimate
per pair of labels. For equal intervals we reuse the unordered-pair estimate.
Adapted from PortWangSieveSbbSameBandPairLowerPremise.CountSaving and
CountPairs by the Goldbach-Proofs contributors (Apache-2.0). -/

open Finset WangSieve
open Wang2.Pack (Weight assess save)
open BB.Blocks PM.Mark
open scoped Classical
noncomputable section
namespace PM.Count

private lemma abs_lump {α : Type*} (A : Finset α) (f : α → ℝ) (E : ℝ)
    (h : ∀ i ∈ A, |f i| ≤ E) : |∑ i ∈ A, f i| ≤ (A.card:ℝ) * E := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul A (fun i => |f i|) E h

private lemma rect_sum (A B : Finset ℕ) (x : ℕ → ℝ) (f : ℕ → ℕ → ℝ)
    (he : ∀ p ∈ A, ∀ q ∈ B, p < q) :
    (∑ p ∈ A, ∑ q ∈ B with p < q, f p q) =
    ∑ s ∈ A.image x, ∑ t ∈ B.image x, ∑ p ∈ A with x p = s, ∑ q ∈ B with x q = t, f p q := by
  have hA : ∀ i ∈ A, x i ∈ A.image x := fun i hi => mem_image_of_mem x hi
  have hB : ∀ i ∈ B, x i ∈ B.image x := fun i hi => mem_image_of_mem x hi
  rw [← sum_fiberwise_of_maps_to hA]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm (s := B.image x)]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_fiberwise_of_maps_to hB,filter_eq_self.mpr (he p (mem_filter.mp hp).1)]

private lemma combine {c : Cell} {k N : ℕ} (hc : c.Valid) (hn : Site k N)
    (f : ℕ → ℕ → ℝ) (E : ℝ) (hE : 0 ≤ E)
    (hsym : ∀ p q, f p q = f q p)
    (h : ∀ s ∈ (c.left N).image (up k), ∀ t ∈ (c.right N).image (up k), s ≤ t →
      ∀ A B : Finset ℕ, A ⊆ (c.left N).filter (fun p => up k p = s) →
      B ⊆ (c.right N).filter (fun q => up k q = t) → Disjoint A B →
      |∑ p ∈ A, ∑ q ∈ B, f p q| ≤ E) :
    |∑ p ∈ c.left N, ∑ q ∈ c.right N with p < q, f p q| ≤
      (((c.left N).image (up k)).card:ℝ) * (((c.right N).image (up k)).card * (2*E)) := by
  rcases hc.sep with ⟨ha,hb⟩|hle
  · have he : c.left N = c.right N := by rw [Cell.left,Cell.right,ha,hb]
    rw [← he] at h ⊢
    exact BB.Count.pair_bound _ _ f E hE (up_mono k) (fun p q _ => hsym p q) h
  have he (p : ℕ) (hp : p ∈ c.left N) (q : ℕ) (hq : q ∈ c.right N) : p < q := by
    have hN : (1:ℝ) ≤ N := by exact_mod_cast hn.pos
    exact Nat.cast_lt.mp (((WangS4.mem_marks.mp hp).2.2.2.2.2.trans_le
      (Real.rpow_le_rpow_of_exponent_le hN hle)).trans_le (WangS4.mem_marks.mp hq).2.2.2.2.1)
  rw [rect_sum _ _ (up k) f he]
  refine abs_lump _ _ _ fun s hs => abs_lump _ _ _ fun t ht => ?_
  have hst : s ≤ t := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    exact up_mono k (he p hp q hq).le
  refine le_trans (h s hs t ht hst _ _ Subset.rfl Subset.rfl ?_) (by linarith only [hE])
  exact disjoint_left.mpr fun p hp hq =>
    (he p (mem_filter.mp hp).1 p (mem_filter.mp hq).1).ne rfl

private lemma probe_sum (H L : ℕ) (w : ℕ → Weight) (S : Finset ℕ) (g : Weight) :
    probe H L (∑ p ∈ S, w p) g = ∑ p ∈ S, probe H L (w p) g := by
  simp only [probe,action,assess,arith_sum_apply,sum_mul]
  rw [sum_comm]

private lemma probe_rect (c : Cell) (k N : ℕ) (η : ℝ) (seed g : Weight)
    (A B : Finset ℕ) :
    (∑ p ∈ A, ∑ q ∈ B, probe (2^k) N (paired c η k N seed p q) g) =
      probe (2^k) N (whole c k (c.level N) A B (band η (9/100) N) seed) g := by
  simp only [whole,BB.Mark.tags,sum_mul,mul_sum,probe_sum]
  rw [sum_comm]
  rfl

private lemma save_bins (a k m n : ℕ) (hm : m ≤ k+1) (hn : n ≤ k+1)
    (hk : (k:ℝ)*4+1 ≤ Real.log ((2^k:ℕ):ℝ)^2)
    (hl : 2 ≤ Real.log ((2^k:ℕ):ℝ)) :
    (m:ℝ)*((n:ℝ)*(2*save (2^k) (a+5))) ≤ save (2^k) a := by
  let t := Real.log ((2^k:ℕ):ℝ)
  have ht (i : ℕ) (hi : i ≤ k+1) : (i:ℝ) ≤ t^2 := by
    have : (i:ℝ) ≤ k+1 := by exact_mod_cast hi
    unfold t
    linarith
  have hp := save_nonneg (2^k) (a+5)
  calc
    _ ≤ t^2 * (t^2 * (t * save (2^k) (a+5))) := by
      have hl' : 2 ≤ t := hl
      gcongr
      · exact ht m hm
      · exact ht n hn
    _ = t^5 * save (2^k) (a+5) := by ring
    _ = _ := save_scale (by linarith) a 5

open Wang2.Pack (Capped)
open Goldbach.Dyadic2k.HighModulus (R6Up)

/-- Local input from disjoint marked rectangles. -/
def Rectangles (c : Cell) (η : ℝ) (k N : ℕ) (seed g : Weight) (a : ℕ) : Prop :=
  ∀ s ∈ (c.left N).image (up k), ∀ t ∈ (c.right N).image (up k), s ≤ t →
    ∀ A B : Finset ℕ, A ⊆ (c.left N).filter (fun p => up k p = s) →
    B ⊆ (c.right N).filter (fun q => up k q = t) → Disjoint A B →
    let w := whole c k (c.level N) A B (band η (9/100) N) seed
    |probe (2^k) N w g| ≤ save (2^k) a ∧ Wang2.Pack.Unit N w ∧ Capped (2^k) 0.595 w

variable {c : Cell} {η : ℝ} {k N a : ℕ} {seed g : Weight}

theorem Rectangles.saving (h : Rectangles c η k N seed g (a+5))
    (hc : c.Valid) (hn : Site k N)
    (hk : (k:ℝ)*4+1 ≤ Real.log ((2^k:ℕ):ℝ)^2)
    (hl : 2 ≤ Real.log ((2^k:ℕ):ℝ)) :
    |probe (2^k) N (full c η k N seed) g| ≤ save (2^k) a := by
  let f := fun p q => probe (2^k) N (paired c η k N seed p q) g
  have hsym (p q : ℕ) : f p q = f q p := by
    simp only [f,paired,mul_comm (mark p) (mark q)]
  simp only [full,probe_sum]
  refine le_trans (combine hc hn f _ (save_nonneg _ _) hsym ?_)
    (save_bins a k _ _ (up_card k N hn.high c.s c.S) (up_card k N hn.high c.t c.T) hk hl)
  intro s hs t ht hst A B hA hB hd
  unfold f
  rw [probe_rect]
  exact (h s hs t ht hst A B hA hB hd).1

theorem Rectangles.scope (h : Rectangles c η k N seed g a) :
    Wang2.Pack.Unit N (full c η k N seed) ∧ Capped (2^k) 0.595 (full c η k N seed) := by
  have hv (d : ℕ) (hd : full c η k N seed d ≠ 0) :
      N.Coprime d ∧ R6Up (2^k) d 0.595 := by
    simp only [full,arith_sum_apply] at hd
    obtain ⟨p,hp,hne⟩ := exists_ne_zero_of_sum_ne_zero hd
    obtain ⟨q,hq,hne⟩ := exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨hq,hpq⟩ := mem_filter.mp hq
    have hh := (h _ (mem_image_of_mem _ hp) _ (mem_image_of_mem _ hq)
      (up_mono k hpq.le) {p} {q} (singleton_subset_iff.mpr (mem_filter.mpr ⟨hp,rfl⟩))
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hq,rfl⟩)) (by simp [hpq.ne])).2
    have hne' : whole c k (c.level N) {p} {q} (band η (9/100) N) seed d ≠ 0 := by
      simpa [whole,BB.Mark.tags,paired] using hne
    exact ⟨hh.1 d hne',hh.2 d hne'⟩
  exact ⟨fun d hd => (hv d hd).1,fun d hd => (hv d hd).2⟩

end PM.Count
end
