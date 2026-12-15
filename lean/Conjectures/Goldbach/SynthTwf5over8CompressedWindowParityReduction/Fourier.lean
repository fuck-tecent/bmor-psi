import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.Rows
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPrefixPieces
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuLeafMain

/-!
The initial Fourier matrix, adapted under Apache-2.0 from @gfhdhytghd,
Goldbach-Proofs/PortWangSieveSbbSameBandPairLowerPremise/MarkFourier.lean,
and WangS1.Split.fourier_tuple in PortWangSieveS1BaseCountLowerPremise/Expansion.lean
at b2a343c18a578b18e8350e71caf5dbe8dd171e4b.
Both parities and the empty initial list are allowed.
-/

noncomputable section
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (Grid cost tagWeight)
open WangS1 (bin)
open WuChen.Mesh
open scoped Classical
namespace Compressed
variable {k r D n L : ℕ} {P : Finset ℕ} {t : Bool} {j : Fin r → ℕ}
  {l : List ℝ} {xs : List ℕ} {c : ℕ → ℂ}

def bins (k : ℕ) (j : Fin r → ℕ) : List ℝ :=
  (List.finRange r).map (fun i => tagWeight k (j i))

private lemma asMatrix {m : ℕ} (v : Fin m → ℝ) (S : Fin m → Finset ℕ)
    (w : Grid k r → ℂ) (g : Grid k r → Fin m → ArithmeticFunction ℂ)
    (he : (List.finRange m).map v = l)
    (hS : ∀ i p, p ∈ S i → p ∈ P ∧ PrimeRow k (v i) p)
    (hw : (8 * ∑ a, ‖w a‖) ≤ cost k r)
    (hg : ∀ a i n, ‖g a i n‖ ≤ 1 ∧ (g a i n ≠ 0 → n ∈ S i))
    (hsq : ∀ x ∈ Fintype.piFinset S, (∑ a, w a * ∏ i, g a i (x i)) ≠ 0 → Function.Injective x)
    (hc : ∀ n, c n = ∑ x ∈ Fintype.piFinset S,
      (∑ a, w a * ∏ i, g a i (x i)) * (if n = ∏ i, x i then 1 else 0)) :
    Matrix k r P l c := by
  have h : m = l.length := by rw [← he,List.length_map,List.length_finRange]
  subst m
  exact ⟨v,S,w,g,he,hS,hw,hg,hsq,hc⟩

set_option maxHeartbeats 650000 in
theorem initial (f : WangS4.Pack.Frame k D P) (hu : ∀ p ∈ P, PrimeRow k (bin k p) p)
    (j : Fin r → ℕ) (t : Bool) : Matrix k r P (bins k j) (rosserBoxCount P j D t) := by
  let H := 2^k
  let U := rosserGridScale H r
  let T := rowCutoff H D U (r := r)
  let v := rowCoordinate H U t (r := r)
  let S (i : Fin r) := primeBin P (j i)
  obtain ⟨ht,hv⟩ := rosser_grid_size (r := r) (f.level₂.trans f.level_cap)
    f.level₂ f.level_cap t
  obtain ⟨w,hw,he⟩ := multiple_box_cuts (ι := Fin r) T ht
  let c (a : Grid k r) (i : Fin r) (p : ℕ) := ∏ t, boxPhase (a t) (v t i p)
  let g (a : Grid k r) (i : Fin r) := picked (S i) (c a i)
  have raw (x : Fin r → ℕ) (hx : x ∈ Fintype.piFinset S) :
      (∑ a, w a * ∏ i, g a i (x i)) = if tupleRosserCut D t x then 1 else 0 := by
    have hm := Fintype.mem_piFinset.mp hx
    have hp (i : Fin r) : x i ∈ P := (mem_filter.mp (hm i)).1
    have hb (i : Fin r) : 0 < x i ∧ x i ≤ H :=
      ⟨(f.prime _ (hp i)).pos,f.cap' _ (hp i)⟩
    have hval (a : Grid k r) (i : Fin r) : g a i (x i) = c a i (x i) := by
      rw [show g a i = _ from rfl,picked_apply,ite_eq_left ⟨hm i,(hb i).1.ne'⟩]
    simp only [hval]
    have hmasks := he (fun t i => v t i (x i)) (hv x hb)
    have hu' : (r + 4) * D ≤ U := Nat.mul_le_mul_left _ (f.level_cap.trans (Nat.le_succ _))
    have hiff := rosser_rows_iff (by unfold H; positivity) f.level₂ hu' t x hb
    refine hmasks.symm.trans ?_
    split
    · rename_i h
      exact prod_eq_one (fun t _ => ite_eq_left (hiff.mp h t))
    · rename_i h
      obtain ⟨t,ht⟩ := not_forall.mp (fun h' => h (hiff.mpr h'))
      exact prod_eq_zero (mem_univ t) (ite_eq_right ht)
  refine asMatrix (fun i => tagWeight k (j i)) S w g rfl ?_
    (mul_le_mul_of_nonneg_left hw (by norm_num)) ?_ ?_ ?_
  · intro i p hp
    obtain ⟨hm,hb⟩ := mem_filter.mp hp
    exact ⟨hm, by simpa [tagWeight,bin,hb] using hu p hm⟩
  · intro a i n
    rw [show g a i = _ from rfl,picked_apply]
    split
    · rename_i h
      exact ⟨by simp [c,norm_prod,boxPhase,ZMod.stdAddChar_apply],fun _ => h.1⟩
    exact ⟨by simp,fun h => False.elim (h rfl)⟩
  · intro x hx hn
    rw [raw _ hx] at hn
    exact (of_not_not (fun h => hn (ite_eq_right h)) : tupleRosserCut D t x).1.injective
  · intro m
    refine sum_congr rfl fun x hx => ?_
    rw [raw x hx]
    simp only [ite_and,ite_mul,one_mul,zero_mul,eq_comm (a:=m)]

def decorate (n L : ℕ) : List ℕ → (ℕ → ℂ) → ℕ → ℂ
  | [], f => f
  | i::xs, f => extra (cellPrimes n L i) (decorate n L xs f)

lemma Matrix.mark (h : Matrix k r P l c) (hl : 1 ≤ L) (hn : xs.Nodup)
    (hsep : ∀ i ∈ xs, Disjoint (cellPrimes n L i) P)
    (hv : ∀ i ∈ xs, ∀ p ∈ cellPrimes n L i, PrimeRow k (top n i) p) :
    ∃ Q : Finset ℕ, (∀ p ∈ Q, p ∈ P ∨ ∃ i ∈ xs, p ∈ cellPrimes n L i) ∧
      Matrix k r Q (xs.map (top n) ++ l) (decorate n L xs c) := by
  induction xs with
  | nil =>
    refine ⟨P,fun _ hp => Or.inl hp,?_⟩
    simpa [decorate] using h
  | cons i xs ih =>
    obtain ⟨hnot,hn⟩ := List.nodup_cons.mp hn
    obtain ⟨Q,hQ,m⟩ := ih hn (fun j hj => hsep _ (List.mem_cons_of_mem i hj))
      (fun j hj => hv _ (List.mem_cons_of_mem i hj))
    refine ⟨cellPrimes n L i ∪ Q,?_,m.cons (hv i List.mem_cons_self) ?_⟩
    · intro p hp
      rcases mem_union.mp hp with hp|hp
      · exact .inr ⟨i,List.mem_cons_self,hp⟩
      rcases hQ p hp with hp|⟨j,hj,hp⟩
      · exact .inl hp
      exact .inr ⟨j,List.mem_cons_of_mem _ hj,hp⟩
    · refine disjoint_left.mpr fun p hp hq => ?_
      rcases hQ p hq with hq|⟨j,hj,hq⟩
      · exact disjoint_left.mp (hsep i List.mem_cons_self) hp hq
      have hij : i ≠ j := fun e => hnot (e.symm ▸ hj)
      exact disjoint_left.mp (cellPrimes_disjoint n hl hij) hp hq

end Compressed
