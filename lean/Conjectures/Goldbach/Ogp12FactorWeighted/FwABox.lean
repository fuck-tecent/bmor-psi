import Conjectures.Goldbach.Ogp12FactorWeighted.FwPEnd
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Finset
open PDisp (Point M D Grid red atPt)
noncomputable section

def fwBox (A : ℝ) := Icc (-⌊A⌋) ⌊A⌋ ×ˢ Icc (-⌊A⌋) ⌊A⌋

lemma fwBox_mem {A : ℝ} {z : Point} :
    z ∈ fwBox A ↔ |(z.1 : ℝ)| ≤ A ∧ |(z.2 : ℝ)| ≤ A := by
  have he (x : ℤ) : -⌊A⌋ ≤ x ∧ x ≤ ⌊A⌋ ↔ |(x:ℝ)| ≤ A := by
    rw [show -⌊A⌋ ≤ x ↔ -x ≤ ⌊A⌋ by omega, Int.le_floor, Int.le_floor,
      Int.cast_neg, abs_le, neg_le]
  rw [fwBox, mem_product, mem_Icc, mem_Icc, he, he]

lemma fwBox_mono {A B : ℝ} (hab : A ≤ B) : fwBox A ⊆ fwBox B :=
  fun _ hz => fwBox_mem.mpr ⟨(fwBox_mem.mp hz).1.trans hab, (fwBox_mem.mp hz).2.trans hab⟩

lemma fwBox_sub {A B : ℝ} {z w : Point} (hz : z ∈ fwBox A) (hw : w ∈ fwBox B) :
    z - w ∈ fwBox (A+B) := by
  obtain ⟨hx,hy⟩ := fwBox_mem.mp hz
  obtain ⟨hx',hy'⟩ := fwBox_mem.mp hw
  rw [fwBox_mem]
  simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  exact ⟨(abs_sub _ _).trans (add_le_add hx hx'), (abs_sub _ _).trans (add_le_add hy hy')⟩

lemma fwBox_add {A B : ℝ} {z w : Point} (hz : z ∈ fwBox A) (hw : w ∈ fwBox B) :
    z + w ∈ fwBox (A+B) := by
  obtain ⟨hx,hy⟩ := fwBox_mem.mp hz
  obtain ⟨hx',hy'⟩ := fwBox_mem.mp hw
  rw [fwBox_mem]
  simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
  exact ⟨(abs_add_le _ _).trans (add_le_add hx hx'), (abs_add_le _ _).trans (add_le_add hy hy')⟩

lemma fwBox_scale {A : ℝ} {z : Point} (hz : z ∈ fwBox A) (h : ℤ) :
    h • z ∈ fwBox (|(h:ℝ)| * A) := by
  obtain ⟨hx,hy⟩ := fwBox_mem.mp hz
  rw [fwBox_mem]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Int.cast_mul, abs_mul]
  exact ⟨mul_le_mul_of_nonneg_left hx (abs_nonneg _), mul_le_mul_of_nonneg_left hy (abs_nonneg _)⟩

lemma fwBox_card {A : ℝ} (ha : 1 ≤ A) :
    A ^ 2 ≤ ((fwBox A).card : ℝ) ∧ ((fwBox A).card : ℝ) ≤ (3*A)^2 := by
  have h0 := Int.floor_nonneg.mpr (by linarith : 0 ≤ A)
  have hf := Int.floor_le A
  have hg := Int.lt_floor_add_one A
  have he : ((Icc (-⌊A⌋) ⌊A⌋).card : ℤ) = 2 * ⌊A⌋ + 1 := by rw [Int.card_Icc]; omega
  have he' := congrArg (Int.cast (R := ℝ)) he
  push_cast at he'
  rw [fwBox, card_product, Nat.cast_mul, ← sq]
  constructor
  · exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  · exact pow_le_pow_left₀ (by positivity) (by linarith) 2

lemma fwQuot_bound {A : ℝ} {d : ℕ} (hd : 0 < d) (ha : (d:ℝ) ≤ A)
    {x : ℤ} (hx : |(x : ℝ)| ≤ A) : |((x / (d:ℤ) : ℤ) : ℝ)| ≤ 2*A / d := by
  have h₀ : 0 ≤ (x % (d:ℤ) : ℤ) := Int.emod_nonneg _ (by omega)
  have h₁ : (x % (d:ℤ) : ℤ) < (d:ℤ) := Int.emod_lt_of_pos _ (by omega)
  have he := Int.emod_add_mul_ediv x (d:ℤ)
  have h₀' := Int.cast_nonneg (R := ℝ) h₀
  have h₁' := Int.cast_lt (R := ℝ) |>.mpr h₁
  have he' := congrArg (Int.cast (R := ℝ)) he
  push_cast at h₁' he'
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have hmul (x:ℝ) : |x| * d = |x*d| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  rw [le_div_iff₀ (by positivity : (0:ℝ) < d), hmul, abs_le]
  constructor <;> linarith

lemma fwQuot_inj {x y : ℤ} {d : ℕ} (hr : (x : ZMod d) = (y : ZMod d))
    (he : x / (d:ℤ) = y / (d:ℤ)) : x = y := by
  have hm : x % (d:ℤ) = y % (d:ℤ) := (ZMod.intCast_eq_intCast_iff _ _ _).mp hr
  have hx := Int.emod_add_mul_ediv x (d:ℤ)
  rw [hm, he, Int.emod_add_mul_ediv] at hx
  exact hx.symm

lemma fwBox_grid {A : ℝ} {m : ℕ} (hm : 0 < m) (ha : (m:ℝ) ≤ A) :
    Grid (fwBox A) (6*A) m := by
  intro d hd x
  have hd' := Nat.pos_of_dvd_of_pos hd hm
  have ha' := (Nat.cast_le.mpr (Nat.le_of_dvd hm hd)).trans ha
  have he : 1 ≤ 2*A / d := (le_div_iff₀ (by positivity : (0:ℝ) < d)).mpr (by linarith)
  refine le_trans ?_ ((fwBox_card he).2.trans_eq (by ring))
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun z : Point => (z.1 / (d:ℤ), z.2 / (d:ℤ)))
  · intro z hz
    obtain ⟨hx,hy⟩ := fwBox_mem.mp (mem_filter.mp hz).1
    exact fwBox_mem.mpr ⟨fwQuot_bound hd' ha' hx, fwQuot_bound hd' ha' hy⟩
  intro z hz w hw he
  have hr := (mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm
  exact Prod.ext (fwQuot_inj (congrArg Prod.fst hr) (congrArg Prod.fst he))
    (fwQuot_inj (congrArg Prod.snd hr) (congrArg Prod.snd he))

def fwTriangle (B : ℝ) (v : Point) :=
  ((fwBox (2*B)).filter fun i => i + v ∈ fwBox (2*B)).card

lemma fwTriangle_low {B : ℝ} (hb : 1 ≤ B) {v : Point} (hv : v ∈ fwBox B) :
    B ^ 2 ≤ (fwTriangle B v : ℝ) := by
  refine (fwBox_card hb).1.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro i hi
  exact mem_filter.mpr ⟨fwBox_mono (by linarith : B ≤ 2*B) hi,
    fwBox_mono (by linarith : B+B ≤ 2*B) (fwBox_add hi hv)⟩

lemma fwTriangle_high {B : ℝ} (hb : 1 ≤ B) (v : Point) :
    (fwTriangle B v : ℝ) ≤ (6*B) ^ 2 := by
  refine (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans ?_
  exact (fwBox_card (by linarith : 1 ≤ 2*B)).2.trans_eq (by ring)

lemma fwTriangle_change {A B : ℝ} {h : ℤ} (hh : |(h:ℝ)| * (2*B) ≤ 4*A)
    (F : Point → Point → ℂ) (hf : ∀ z ∉ fwBox A, ∀ v, F z v = 0) :
    (∑ z ∈ fwBox A, ∑ v ∈ fwBox (4*B), (fwTriangle B v : ℂ) * F z v) =
    ∑ x ∈ fwBox (5*A), ∑ i ∈ fwBox (2*B), ∑ j ∈ fwBox (2*B),
      F (atPt x h i) (j-i) := by
  let I := fwBox (2*B)
  have he (z v : Point) : (fwTriangle B v : ℂ) * F z v =
      ∑ i ∈ I, if i+v ∈ I then F z v else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  have hv (z i : Point) (hi : i ∈ I) :
      (∑ v ∈ fwBox (4*B), if i+v ∈ I then F z v else 0) =
      ∑ j ∈ I, F z (j-i) := by
    rw [← sum_filter]
    refine sum_bij' (fun v _ => i+v) (fun j _ => j-i)
      (fun _ hv => (mem_filter.mp hv).2) ?_ ?_ ?_ ?_
    · intro j hj
      exact mem_filter.mpr ⟨fwBox_mono (by linarith : 2*B+2*B ≤ 4*B)
        (fwBox_sub hj hi), by simpa using hj⟩
    · intro v _; simp
    · intro j _; simp
    · intro v _; simp
  have hx (i : Point) (hi : i ∈ I) :
      (∑ z ∈ fwBox A, ∑ j ∈ I, F z (j-i)) =
      ∑ x ∈ fwBox (5*A), ∑ j ∈ I, F (atPt x h i) (j-i) := by
    let S := (fwBox (5*A)).filter (fun x => atPt x h i ∈ fwBox A)
    calc
      _ = ∑ x ∈ S, ∑ j ∈ I, F (atPt x h i) (j-i) := by
        refine sum_bij' (fun z _ => z-h•i) (fun x _ => atPt x h i)
          ?_ (fun _ hx => (mem_filter.mp hx).2) ?_ ?_ ?_
        · intro z hz
          exact mem_filter.mpr ⟨fwBox_mono (by linarith : A + |(h:ℝ)| * (2*B) ≤ 5*A)
            (fwBox_sub hz (fwBox_scale hi h)), by simpa [atPt] using hz⟩
        · intro z _; simp [atPt]
        · intro x _; simp [atPt]
        · intro z _; simp [atPt]
      _ = _ := by
        refine sum_subset (filter_subset _ _) fun x hx hn => sum_eq_zero fun j _ => ?_
        exact hf _ (fun h => hn (mem_filter.mpr ⟨hx,h⟩)) _
  simp_rw [he, sum_comm (s := fwBox (4*B)) (t := I)]
  rw [sum_comm (s := fwBox A) (t := I), sum_comm (s := fwBox (5*A))]
  refine sum_congr rfl fun i hi => ?_
  exact (sum_congr rfl fun z _ => hv z i hi).trans (hx i hi)

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
