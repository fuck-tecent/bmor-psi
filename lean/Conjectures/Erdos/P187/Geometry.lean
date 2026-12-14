import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

section
open Set Filter

namespace MultiScale187

def Mono (c : ℕ → Bool) (a d m : ℕ) : Prop :=
  ∃ b : Bool, ∀ i : ℕ, i < m → c (a + i*d) = b

def Test (D n : ℕ) : Set (ℕ → Bool) :=
  {c | ∀ d a m : ℕ, D ≤ d → d ≤ n → a ≤ n → m ≤ n →
    (1 - (1/2:ℝ)) * Real.log (d : ℝ) / Real.log 2 < (m : ℝ) →
    ¬ Mono c a d m}

private theorem compact_tests (D : ℕ)
    (h : ∀ n, (Test D n).Nonempty) : (⋂ n, Test D n).Nonempty := by
  classical
  letI : TopologicalSpace Bool := ⊥
  letI : DiscreteTopology Bool := ⟨rfl⟩
  have closed (n : ℕ) : IsClosed (Test D n) := by
    rw [← isOpen_compl_iff]
    apply isOpen_iff_forall_mem_open.mpr
    intro c hc
    change ¬ (∀ d a m : ℕ, D ≤ d → d ≤ n → a ≤ n → m ≤ n →
      (1 - (1/2:ℝ)) * Real.log (d : ℝ) / Real.log 2 < (m : ℝ) →
      ¬ Mono c a d m) at hc
    push Not at hc
    obtain ⟨d,a,m,hD,hd,ha,hm,hlen,b,hb⟩ := hc
    let U (i : Fin m) : Set (ℕ → Bool) := {f | f (a + i.val*d) = b}
    refine ⟨⋂ i, U i, ?_, ?_, ?_⟩
    · intro f hf hbad
      exact hbad d a m hD hd ha hm hlen ⟨b, fun i hi => mem_iInter.mp hf ⟨i,hi⟩⟩
    · refine isOpen_iInter_of_finite fun i => ?_
      have hc0 : Continuous (fun f : ℕ → Bool => f (a+i.val*d)) := continuous_apply _
      exact (isOpen_discrete ({b} : Set Bool)).preimage hc0
    · exact mem_iInter.mpr fun i => hb i.val i.isLt
  apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (Test D)
    _ h (closed 0).isCompact closed
  intro n c hc d a m hD hd ha hm
  exact hc d a m hD (Nat.le_succ_of_le hd) (Nat.le_succ_of_le ha) (Nat.le_succ_of_le hm)

theorem of_finite_windows (D : ℕ) (scale : ℕ → ℕ) (hs : StrictMono scale)
    (h : ∀ n, (Test D (scale n)).Nonempty) :
(
letI := Classical.propDecidable;
∃ c : ℕ → Bool, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
  ∀ᶠ d : ℕ in Filter.atTop, ∀ a m : ℕ,
    (1 - δ) * Real.log (d : ℝ) / Real.log 2 < (m : ℝ) →
      ¬ ∃ b : Bool, ∀ i : ℕ, i < m → c (a + i * d) = b
) := by
  have he : ∀ n, (Test D n).Nonempty := by
    intro n
    obtain ⟨c,hc⟩ := h n
    have hn := hs.id_le n
    exact ⟨c, fun d a m hd hd' ha hm => hc d a m hd (hd'.trans hn) (ha.trans hn) (hm.trans hn)⟩
  obtain ⟨c,hc⟩ := compact_tests D he
  refine ⟨c, 1/2, by norm_num, by norm_num, eventually_atTop.2 ⟨D,?_⟩⟩
  intro d hd a m hlen
  exact mem_iInter.mp hc (max (max a d) m) d a m hd (by omega) (by omega) (by omega) hlen
end MultiScale187
end

section
namespace MultiScale187

noncomputable def center (x : ℝ) : ℝ := x - ⌊x + 1/2⌋

noncomputable def rho (x : ℝ) : ℝ := 1/2 - |x|

theorem center_bounds (x : ℝ) : - (1/2) ≤ center x ∧ center x < 1/2 := by
  unfold center
  constructor
  · linarith only [Int.floor_le (x+1/2)]
  · linarith only [Int.lt_floor_add_one (x+1/2)]

theorem center_rho (x : ℝ) : 0 ≤ rho (center x) := by
  obtain ⟨h, h'⟩ := center_bounds x
  exact sub_nonneg.mpr (abs_le.mpr ⟨h,h'.le⟩)

/-- Rounding an input down never crosses any cut when each period is an even
integer multiple of the block size. Here x is measured in blocks, not points. -/
theorem center_round (x : ℝ) (m : ℕ) (hm : 0 < m) :
    center ((⌊x⌋ : ℝ) / (2 * m)) =
      center (x / (2 * m)) - Int.fract x / (2 * m) := by
  have hp : (0:ℝ) < 2 * m := by positivity
  let z : ℤ := ⌊x / (2*m) + 1/2⌋
  have hr : (z : ℝ) - 1/2 ≤ x / (2*m) := by
    unfold z
    linarith only [Int.floor_le (x / (2*m) + 1/2)]
  have hb : ((2 * z * (m:ℤ) - m : ℤ) : ℝ) ≤ x := by
    push_cast
    linarith only [(le_div_iff₀ hp).mp hr]
  have hc : ((2 * z * (m:ℤ) - m : ℤ) : ℝ) ≤ (⌊x⌋ : ℝ) :=
    Int.cast_le.mpr (Int.le_floor.mpr hb)
  push_cast at hc
  have he : ⌊(⌊x⌋ : ℝ) / (2*m) + 1/2⌋ = z := by
    apply le_antisymm
    · exact Int.floor_mono (add_le_add_left (div_le_div_of_nonneg_right (Int.floor_le x) hp.le) _)
    · apply Int.le_floor.mpr
      rw [← sub_le_iff_le_add, le_div_iff₀ hp]
      linarith only [hc]
  unfold center Int.fract
  rw [he]
  unfold z
  ring

/-- Every boundary has a fixed convention: the bit is true only strictly below it.
Bits for all dyadic scales allow counting words directly by affine comparisons. -/
noncomputable def radial (N C : ℕ) (eps r : ℝ) :
    Fin (N+1) → Fin (2*C+1) → Bool :=
  fun k l => decide (r < (l.val:ℝ) * ((2:ℝ)^k.val * eps / (2 * C)))

noncomputable def ycell (N C : ℕ) (eps y : ℝ) :
    Bool × (Fin (N+1) → Fin (2*C+1) → Bool) :=
  (decide (y < 0), radial N C eps (rho y))

theorem radial_diameter {N C : ℕ} {eps r s : ℝ} (he : 0 < eps) (hc : 0 < C)
    (hr : 0 ≤ r) (_hs : 0 ≤ s) (hr' : r < 2^N * eps)
    (h : radial N C eps r = radial N C eps s) :
    |r-s| ≤ max eps (r / C) := by
  have hC : (0:ℝ) < C := by exact_mod_cast hc
  have hx : ∃ k : ℕ, r < 2^k * eps := ⟨N,hr'⟩
  let k := Nat.find hx
  have hk : r < 2^k * eps := Nat.find_spec hx
  have hkN : k ≤ N := Nat.find_min' hx hr'
  let w := 2^k * eps / (2 * C)
  have hw : 0 < w := by unfold w; positivity
  have hb : ∀ l : ℕ, l ≤ 2*C → (r < (l:ℝ)*w ↔ s < (l:ℝ)*w) := by
    intro l hl
    exact decide_eq_decide.mp (congrFun (congrFun h ⟨k,by omega⟩) ⟨l,by omega⟩)
  let b := ⌊r / w⌋₊
  have hlow : (b:ℝ)*w ≤ r := (le_div_iff₀ hw).mp (Nat.floor_le (by positivity))
  have hupp : r < ((b:ℝ)+1)*w := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one (r/w))
  have hb' : b < 2*C := by
    apply (Nat.floor_lt (div_nonneg hr hw.le)).mpr
    rw [div_lt_iff₀ hw]
    push_cast
    unfold w
    rwa [mul_div_cancel₀ _ (by positivity : (2:ℝ)*C ≠ 0)]
  have hsl : (b:ℝ)*w ≤ s := le_of_not_gt (fun h' => (not_lt_of_ge hlow) ((hb b hb'.le).mpr h'))
  have hsu : s < ((b:ℝ)+1)*w := by
    have hv := hb (b+1) hb'
    push_cast at hv
    exact hv.mp hupp
  have hnear : |r-s| ≤ w := by
    rw [abs_sub_le_iff]
    constructor <;> linarith only [hlow,hupp,hsl,hsu]
  refine hnear.trans ?_
  by_cases hzero : k = 0
  · apply le_max_of_le_left
    unfold w
    rw [hzero, pow_zero, one_mul, div_le_iff₀ (by positivity : (0:ℝ) < 2*C)]
    have hC' : (1:ℝ) ≤ C := by exact_mod_cast hc
    nlinarith
  · apply le_max_of_le_right
    have hmin : 2^(k-1) * eps ≤ r :=
      le_of_not_gt (Nat.find_min hx (m:=k-1) (show k-1 < k by omega))
    unfold w
    rw [show k = k-1+1 by omega, pow_succ]
    field_simp
    linarith only [hmin]

theorem ycell_diameter {N C : ℕ} {eps x y : ℝ} (he : 0 < eps) (hc : 0 < C)
    (hx : 0 ≤ rho x) (hy : 0 ≤ rho y) (hs : 1/2 < 2^N * eps)
    (h : ycell N C eps x = ycell N C eps y) :
    |x-y| ≤ max eps (rho x / C) := by
  have hr : rho x < 2^N * eps := (sub_le_self _ (abs_nonneg x)).trans_lt hs
  have hd := radial_diameter he hc hx hy hr (congrArg Prod.snd h)
  have side : x < 0 ↔ y < 0 := decide_eq_decide.mp (congrArg Prod.fst h)
  have hh : |rho x - rho y| = |x-y| := by
    unfold rho
    by_cases hn : x < 0
    · rw [abs_of_neg hn,abs_of_neg (side.mp hn)]
      congr 1
      ring
    · rw [abs_of_nonneg (le_of_not_gt hn),abs_of_nonneg (le_of_not_gt (mt side.mpr hn))]
      rw [show (1:ℝ)/2-x-(1/2-y) = y-x by ring, abs_sub_comm]
  rwa [hh] at hd

end MultiScale187
end

section
namespace MultiScale187

noncomputable def cut (x : ℝ) : ℤ := ⌊x+1/2⌋

theorem rounded_edges {x y E F T eps : ℝ} (hT : |x-y| ≤ T) (hcut : cut x < cut y)
    (he : 0 ≤ E) (he' : E ≤ eps) (hf : 0 ≤ F) (hf' : F ≤ eps)
    (hy : 0 ≤ rho (center y - F)) (hs : T+eps < 1/2) :
    0 < center x-E ∧ center y-F < 0 ∧
    rho (center x-E) ≤ T+eps ∧ rho (center y-F) ≤ T+eps := by
  have hgap : (cut x : ℝ)+1 ≤ (cut y : ℝ) := by exact_mod_cast (show cut x + 1 ≤ cut y by omega)
  have hxy : 1-(T+eps) ≤ (center x-E)-(center y-F) := by
    unfold center
    unfold cut at hgap
    linarith only [hgap, (abs_le.mp hT).1, he', hf]
  have hu : center x-E ≤ 1/2 := by linarith only [(center_bounds x).2,he]
  have hl : -(1/2) ≤ center y-F := (abs_le.mp (sub_nonneg.mp hy)).1
  have hpos : 0 < center x-E := by linarith only [hl, hxy, hs]
  have hneg : center y-F < 0 := by linarith only [hu, hxy, hs]
  refine ⟨hpos,hneg,?_⟩
  unfold rho
  rw [abs_of_pos hpos, abs_of_neg hneg]
  constructor <;> linarith only [hu,hl,hxy]

/-- If the centered coordinate jumps and the minimum unrounded separation
exceeds the full rounding error plus the local cell diameter, then the
rounded mesh word is injective. The order of the unrounded path is irrelevant. -/
theorem jump_injective {ι : Type*} {N C : ℕ} {eps T V : ℝ}
    (x E : ι → ℝ) (he : 0 < eps) (hc : 0 < C)
    (hcover : 1/2 < 2^N * eps)
    (he' : ∀ i, 0 ≤ E i ∧ E i ≤ eps)
    (hdom : ∀ i, 0 ≤ rho (center (x i) - E i))
    (hd : ∀ i j, |x i-x j| ≤ T)
    (hsep : ∀ i j, i ≠ j → V ≤ |x i-x j|)
    (hs : T+eps < 1/2)
    (hfast : 2*eps < V) (hfine : (T+eps) / C < V-eps)
    (hjump : ∃ i j, cut (x i) ≠ cut (x j)) :
    Function.Injective (fun i => ycell N C eps (center (x i)-E i)) := by
  have hedges (i j : ι) (hlt : cut (x i) < cut (x j)) :=
    rounded_edges (hd i j) hlt (he' i).1 (he' i).2 (he' j).1 (he' j).2 (hdom j) hs
  have hnear (i : ι) : rho (center (x i)-E i) ≤ T+eps := by
    obtain ⟨u,v,huv⟩ := hjump
    have hex : ∃ j, cut (x i) ≠ cut (x j) := by
      by_cases hh : cut (x i) = cut (x u)
      · exact ⟨v,hh ▸ huv⟩
      · exact ⟨u,hh⟩
    obtain ⟨j,hij⟩ := hex
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hedges i j h).2.2.1
    · exact (hedges j i h).2.2.2
  intro i j hlab
  have side : (center (x i)-E i < 0 ↔ center (x j)-E j < 0) :=
    decide_eq_decide.mp (congrArg Prod.fst hlab)
  have heq : cut (x i) = cut (x j) := by
    rcases lt_trichotomy (cut (x i)) (cut (x j)) with h | h | h
    · exact False.elim ((not_lt_of_ge (hedges i j h).1.le) (side.mpr (hedges i j h).2.1))
    · exact h
    · exact False.elim ((not_lt_of_ge (hedges j i h).1.le) (side.mp (hedges j i h).2.1))
  have hdiam := ycell_diameter he hc (hdom i) (hdom j) hcover hlab
  have hbound : |(center (x i)-E i)-(center (x j)-E j)| < V-eps := by
    apply hdiam.trans_lt
    exact max_lt (by linarith only [hfast])
      ((div_le_div_of_nonneg_right (hnear i) (by positivity : (0:ℝ) ≤ C)).trans_lt hfine)
  by_contra hne
  have hbad : |x i-x j| < V := by
    unfold center at hbound
    unfold cut at heq
    rw [heq] at hbound
    rw [abs_lt] at hbound ⊢
    constructor <;> linarith only [hbound.1,hbound.2,(he' i).1,(he' i).2,(he' j).1,(he' j).2]
  exact (not_lt_of_ge (hsep i j hne)) hbad

end MultiScale187
end

section
namespace MultiScale187

def NearEdge (a A R : ℝ) : Prop :=
  ∃ z : ℤ, |a - ((z:ℝ)+1/2)*A| ≤ R

theorem cut_interval (x : ℝ) :
    (cut x:ℝ) - 1/2 ≤ x ∧ x < (cut x:ℝ) + 1/2 := by
  unfold cut
  constructor <;> linarith only [Int.floor_le (x+1/2), Int.lt_floor_add_one (x+1/2)]

theorem cut_between {x y : ℝ} (h : cut x < cut y) :
    ∃ z : ℤ, x ≤ (z:ℝ)+1/2 ∧ (z:ℝ)+1/2 ≤ y := by
  have hgap : (cut x:ℝ)+1 ≤ (cut y:ℝ) := by exact_mod_cast (show cut x + 1 ≤ cut y by omega)
  exact ⟨cut x, (cut_interval x).2.le, by linarith only [hgap,(cut_interval y).1]⟩

theorem edge_of_jump {a A R y : ℝ} (ha : 0 < A) (hr : |a/A-y| * A ≤ R)
    (hc : cut (a/A) ≠ cut y) : NearEdge a A R := by
  have aux : ∃ z : ℤ, |a/A-((z:ℝ)+1/2)| ≤ |a/A-y| := by
    rcases lt_or_gt_of_ne hc with h | h
    · obtain ⟨z,h1,h2⟩ := cut_between h
      refine ⟨z,?_⟩
      rw [abs_sub_le_iff]
      constructor <;> linarith only [h1,h2,(abs_le.mp (le_refl |a/A-y|)).1,abs_nonneg (a/A-y)]
    · obtain ⟨z,h1,h2⟩ := cut_between h
      refine ⟨z,?_⟩
      rw [abs_sub_le_iff]
      constructor <;> linarith only [h1,h2,le_abs_self (a/A-y),abs_nonneg (a/A-y)]
  obtain ⟨z,hz⟩ := aux
  refine ⟨z,?_⟩
  have he : (a/A-((z:ℝ)+1/2))*A = a-((z:ℝ)+1/2)*A := by
    rw [sub_mul, div_mul_cancel₀ _ ha.ne']
  rw [← he, abs_mul, abs_of_pos ha]
  exact (mul_le_mul_of_nonneg_right hz ha.le).trans hr

/-- Two nested even-multiple grids cannot have edge strips around the same point. -/
theorem edges_separate {a A B R : ℝ} (ha : 0 < A) (hR : 4*R < A)
    (heven : ∃ m : ℕ, B = (2*m:ℝ)*A)
    (hA : NearEdge a A R) (hB : NearEdge a B R) : False := by
  obtain ⟨z,hz⟩ := hA
  obtain ⟨w,hw⟩ := hB
  obtain ⟨m,rfl⟩ := heven
  let u : ℤ := (2*w+1)*m
  have hv : |a - (u:ℝ)*A| ≤ R := by
    have he : (u:ℝ)*A = ((w:ℝ)+1/2)*(2*m*A) := by
      unfold u
      push_cast
      ring
    rwa [he]
  rcases le_or_gt u z with h | h
  · have h' : (u:ℝ) ≤ (z:ℝ) := by exact_mod_cast h
    linarith only [mul_le_mul_of_nonneg_right h' ha.le, (abs_le.mp hz).1, (abs_le.mp hv).2,hR]
  · have h' : (z:ℝ)+1 ≤ (u:ℝ) := by exact_mod_cast (show z+1 ≤ u by omega)
    linarith only [mul_le_mul_of_nonneg_right h' ha.le, (abs_le.mp hz).2, (abs_le.mp hv).1,hR]

theorem slow_jumps_subsingleton {ι : Type*} [LinearOrder ι] {α : Type*}
    (A : ι → ℝ) (x : ι → α → ℝ) (a R : ℝ)
    (hA : ∀ i, 0 < A i) (hR : ∀ i, 4*R < A i)
    (hnest : ∀ i j, i < j → ∃ m : ℕ, A j = (2*m:ℝ)*A i)
    (hslow : ∀ i p q, cut (x i p) ≠ cut (x i q) → ∀ r, |a/A i-x i r| * A i ≤ R) :
    {i | ∃ p q, cut (x i p) ≠ cut (x i q)}.Subsingleton := by
  have he (i) (h : ∃ p q, cut (x i p) ≠ cut (x i q)) : NearEdge a (A i) R := by
    obtain ⟨p,q,hpq⟩ := h
    by_cases h' : cut (a/A i) = cut (x i p)
    · exact edge_of_jump (hA i) (hslow i p q hpq q) (h' ▸ hpq)
    · exact edge_of_jump (hA i) (hslow i p q hpq p) h'
  intro i hi j hj
  rcases lt_trichotomy i j with h | h | h
  · exact (edges_separate (hA i) (hR i) (hnest i j h) (he i hi) (he j hj)).elim
  · exact h
  · exact (edges_separate (hA j) (hR j) (hnest j i h) (he j hj) (he i hi)).elim

end MultiScale187
end

section
namespace MultiScale187

/-- Coordinates here are already scaled by the number S of mesh cells.
The mesh is periodic even through negative lifts. -/
noncomputable def mesh (S : ℤ) (x : ℝ) : ℤ := ⌊x⌋ % S

noncomputable def anchorBase (S h r j : ℤ) : ℝ := (j:ℝ) * r * S / h

noncomputable def anchorLocal (S h r j : ℤ) (x u e : ℝ) : ℝ :=
  Int.fract (anchorBase S h r j) + Int.fract x + (j:ℝ)*u/h + e

noncomputable def localSigns (x : ℝ) : Fin 9 → Bool :=
  fun i => decide (x < (i.val:ℝ) - 3)

theorem anchor_decompose (S h k j : ℤ) (x d u e : ℝ) (hh : 0 < h)
    (hd : (h:ℝ) * d = (k:ℝ)*S + u) :
    mesh S (x + (j:ℝ)*d + e) =
      (mesh S x + (⌊anchorBase S h (HMod.hMod k h) j⌋ + ⌊anchorLocal S h (HMod.hMod k h) j x u e⌋)) % S := by
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  have hdec : ((HMod.hMod k h:ℤ):ℝ) + (h:ℝ) * ((k/h:ℤ):ℝ) = (k:ℝ) := by
    exact_mod_cast (Int.emod_add_mul_ediv k h)
  have hek : (j:ℝ)*d = anchorBase S h (HMod.hMod k h) j + (j:ℝ)*u/h + ((j*(k/h)*S:ℤ):ℝ) := by
    unfold anchorBase
    push_cast
    field_simp
    linear_combination (j:ℝ)*hd - (j:ℝ)*S*hdec
  have he : x + (j:ℝ)*d + e =
      ((⌊x⌋:ℝ) + ((⌊anchorBase S h (HMod.hMod k h) j⌋:ℝ) + anchorLocal S h (HMod.hMod k h) j x u e)) +
       ((j*(k/h)*S:ℤ):ℝ) := by
    rw [hek]
    unfold anchorLocal Int.fract
    ring
  unfold mesh
  rw [he, Int.floor_add_intCast, Int.floor_intCast_add, Int.floor_intCast_add,
    Int.add_mul_emod_self_right, Int.emod_add_emod]

theorem anchor_local_bounds {h j : ℤ} (S r : ℤ) (x u e : ℝ) (hh : 0 < h) (hj : |j| ≤ h)
    (hu : |u| ≤ 2) (he : |e| ≤ 1) :
    -3 ≤ anchorLocal S h r j x u e ∧ anchorLocal S h r j x u e < 5 := by
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  have hj' : |(j:ℝ)| ≤ (h:ℝ) := by exact_mod_cast hj
  have ht : |(j:ℝ)*u/h| ≤ 2 := by
    rw [abs_div,abs_mul,abs_of_pos hh',div_le_iff₀ hh',mul_comm (2:ℝ)]
    exact mul_le_mul hj' hu (abs_nonneg u) hh'.le
  unfold anchorLocal
  rw [abs_le] at he ht
  constructor <;> linarith only [Int.fract_nonneg (anchorBase S h r j),
    Int.fract_lt_one (anchorBase S h r j),Int.fract_nonneg x,Int.fract_lt_one x,
    ht.1,ht.2,he.1,he.2]

theorem floor_local {x y : ℝ} (hx : -3 ≤ x ∧ x < 5) (hy : -3 ≤ y ∧ y < 5)
    (heq : localSigns x = localSigns y) : ⌊x⌋ = ⌊y⌋ := by
  have hs (z : ℤ) (ha : -3 ≤ z) (hb : z ≤ 5) : x < (z:ℝ) ↔ y < (z:ℝ) := by
    let i : Fin 9 := ⟨(z+3).toNat, by omega⟩
    have h : (i.val:ℝ) - 3 = (z:ℝ) := by
      have he : (i.val:ℤ) - 3 = z := by unfold i; simp only; omega
      exact_mod_cast he
    have he : x < (i.val:ℝ)-3 ↔ y < (i.val:ℝ)-3 := decide_eq_decide.mp (congrFun heq i)
    rwa [h] at he
  have hlo : -3 ≤ ⌊x⌋ := Int.le_floor.mpr (by norm_num; exact hx.1)
  have hhi : ⌊x⌋ < 5 := Int.floor_lt.mpr (by norm_num; exact hx.2)
  apply Eq.symm
  apply Int.floor_eq_iff.mpr
  constructor
  · exact le_of_not_gt (mt (hs ⌊x⌋ hlo hhi.le).mpr (not_lt_of_ge (Int.floor_le x)))
  · have ht := hs (⌊x⌋ + 1) (by omega) (by omega)
    push_cast at ht
    exact ht.mp (Int.lt_floor_add_one x)

/-- No assumption j>=0: differences before and after the anchor and wrapping
at mesh zero are all encoded by the same nine affine comparisons. -/
theorem anchor_compare {S h k k' j : ℤ} {x d u e x' d' u' e' : ℝ}
    (hh : 0 < h) (hj : |j| ≤ h) (hd : (h:ℝ)*d = (k:ℝ)*S + u)
    (hd' : (h:ℝ)*d' = (k':ℝ)*S + u') (hr : HMod.hMod k h = HMod.hMod k' h)
    (hu : |u| ≤ 2) (hu' : |u'| ≤ 2) (he : |e| ≤ 1) (he' : |e'| ≤ 1)
    (h0 : mesh S x = mesh S x')
    (hs : localSigns (anchorLocal S h (HMod.hMod k h) j x u e) =
      localSigns (anchorLocal S h (HMod.hMod k' h) j x' u' e')) :
    mesh S (x+(j:ℝ)*d+e) = mesh S (x'+(j:ℝ)*d'+e') := by
  have hx := floor_local (anchor_local_bounds S _ x u e hh hj hu he)
    (anchor_local_bounds S _ x' u' e' hh hj hu' he') hs
  rw [anchor_decompose S h k j x d u e hh hd,anchor_decompose S h k' j x' d' u' e' hh hd',
    hx,hr,h0]

end MultiScale187
end

section
namespace MultiScale187

/-- An integer defect of size < 1 vanishes. This is used before magnifying by Q. -/
theorem affine_defect {x y z r s D : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hsmall : (r+s)*D < 1) (hxy : |y-x| ≤ D) (hyz : |z-y| ≤ D)
    (hint : ∃ k : ℤ, s*(y-x)-r*(z-y) = (k:ℝ)) :
    (r+s)*y = s*x + r*z := by
  obtain ⟨k,hk⟩ := hint
  have hb : |(k:ℝ)| < 1 := by
    rw [← hk]
    calc
      _ ≤ |s*(y-x)| + |r*(z-y)| := abs_sub _ _
      _ = s*|y-x| + r*|z-y| := by rw [abs_mul,abs_mul,abs_of_pos hs,abs_of_pos hr]
      _ ≤ s*D + r*D := add_le_add (mul_le_mul_of_nonneg_left hxy hs.le)
        (mul_le_mul_of_nonneg_left hyz hr.le)
      _ < 1 := by linarith only [hsmall]
  have hk0 : k = 0 := by
    by_contra hne
    have ha : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hne
    exact not_lt_of_ge ha hb
  rw [hk0, Int.cast_zero] at hk
  linarith only [hk]

theorem centered_affine {x v : ℝ} {r s : ℕ} {D : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hsmall : ((r:ℝ)+s)*D < 1)
    (hxy : |center (x+r*v)-center x| ≤ D)
    (hyz : |center (x+((r:ℝ)+s)*v)-center (x+r*v)| ≤ D) :
    ((r:ℝ)+s)*center (x+r*v) =
      s*center x + r*center (x+((r:ℝ)+s)*v) := by
  apply affine_defect (by positivity) (by positivity) hsmall hxy hyz
  refine ⟨(s:ℤ)*(⌊x+1/2⌋-⌊x+r*v+1/2⌋) -
    (r:ℤ)*(⌊x+r*v+1/2⌋-⌊x+((r:ℝ)+s)*v+1/2⌋),?_⟩
  push_cast
  unfold center
  ring

variable {ι : Type*} [Fintype ι]

noncomputable def sq (x : ι → ℝ) : ℝ := ∑ i, x i ^ 2

theorem sq_separated {x y : ι → ℝ} (h : ∃ i, 5 ≤ |x i-y i|) :
    25 ≤ sq (fun i => x i-y i) := by
  obtain ⟨i,hi⟩ := h
  have hi' : (25:ℝ) ≤ (x i-y i)^2 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5) hi 2
    rw [sq_abs] at hh
    norm_num at hh
    exact hh
  exact hi'.trans (Finset.single_le_sum (f:=fun i => (x i-y i)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem sq_identity {x y z : ι → ℝ} {r s : ℝ}
    (h : ∀ i, (r+s)*y i = s*x i+r*z i) :
    r*(s*sq x+r*sq z-(r+s)*sq y) = (r+s)*s*sq (fun i => x i-y i) := by
  unfold sq
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  linear_combination -(r*z i - s*x i + (r+s)*y i) * h i

theorem sq_spread {x y z : ι → ℝ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : ∀ i, (r+s)*y i = s*x i+r*z i)
    (hxy : ∃ i, 5 ≤ |x i-y i|) (hzy : ∃ i, 5 ≤ |z i-y i|) :
    25 ≤ max (sq x - sq y) (sq z - sq y) := by
  have hbig : (r+s)*25 ≤ s*sq x+r*sq z-(r+s)*sq y := by
    rcases le_total r s with hle | hle
    · apply le_of_mul_le_mul_left _ hr
      rw [sq_identity h]
      calc
        _ = (r+s)*r*25 := by ring
        _ ≤ (r+s)*s*25 := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_left (sq_separated hxy) (by positivity)
    · have h' : ∀ i, (s+r)*y i = r*z i+s*x i := by
        intro i
        rw [add_comm s r,add_comm (r*z i) (s*x i),h i]
      apply le_of_mul_le_mul_left _ hs
      rw [add_comm (s*sq x) (r*sq z),add_comm r s, sq_identity h']
      calc
        _ = (s+r)*s*25 := by ring
        _ ≤ (s+r)*r*25 := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_left (sq_separated hzy) (by positivity)
  by_contra! hlt
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hlt
  linarith only [mul_lt_mul_of_pos_left h1 hs,mul_lt_mul_of_pos_left h2 hr,hbig]

/-- A common band of the perturbed vectors cannot hold three separated
affinely ordered points. No restriction on the dimension. -/
theorem no_three_in_band {x y z x' y' z' : ι → ℝ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : ∀ i, (r+s)*y i = s*x i+r*z i)
    (hxy : ∃ i, 5 ≤ |x i-y i|) (hzy : ∃ i, 5 ≤ |z i-y i|)
    (hx : |sq x - sq x'| ≤ 1) (hy : |sq y - sq y'| ≤ 1) (hz : |sq z - sq z'| ≤ 1)
    (h1 : ⌊sq x'⌋ = ⌊sq y'⌋) (h2 : ⌊sq z'⌋ = ⌊sq y'⌋) : False := by
  have ux := Int.lt_floor_add_one (sq x')
  have uz := Int.lt_floor_add_one (sq z')
  rw [h1] at ux
  rw [h2] at uz
  have hlt : max (sq x - sq y) (sq z - sq y) < 25 := by
    rw [max_lt_iff]
    constructor <;> linarith only [ux,uz,Int.floor_le (sq y'),(abs_le.mp hx).2,
      (abs_le.mp hy).1,(abs_le.mp hz).2]
  exact (not_lt_of_ge (sq_spread hr hs h hxy hzy)) hlt

end MultiScale187
end

section
namespace MultiScale187

theorem centered_distance {x y : ℝ} (hle : x ≤ y) (hsmall : y-x ≤ 1/2) :
    y-x ≤ |center x - center y| := by
  unfold center
  rcases le_or_gt ⌊y+1/2⌋ ⌊x+1/2⌋ with h | h
  · have hh : (⌊y+1/2⌋:ℝ) ≤ (⌊x+1/2⌋:ℝ) := by exact_mod_cast h
    exact (show y-x ≤ -((x - (⌊x+1/2⌋:ℝ)) - (y - (⌊y+1/2⌋:ℝ))) by
      linarith only [hh]).trans (neg_le_abs _)
  · have hh : (⌊x+1/2⌋:ℝ)+1 ≤ (⌊y+1/2⌋:ℝ) := by
      exact_mod_cast (show ⌊x+1/2⌋+1 ≤ ⌊y+1/2⌋ by omega)
    exact (show y-x ≤ (x - (⌊x+1/2⌋:ℝ)) - (y - (⌊y+1/2⌋:ℝ)) by
      linarith only [hh,hsmall]).trans (le_abs_self _)

theorem geom_witness {x A q : ℝ} {D : ℕ} (hq : 0 < q)
    (ha : A ≤ 2*x) (hb : 2*x < A*q^D) :
    ∃ i : Fin D, A*q^i.val ≤ 2*x ∧ 2*x < A*q^(i.val+1) := by
  have hex : ∃ k : ℕ, 2*x < A*q^k := ⟨D,hb⟩
  let k := Nat.find hex
  have hmin : 2*x < A*q^k := Nat.find_spec hex
  have hle : k ≤ D := Nat.find_min' hex hb
  have hn : k ≠ 0 := by
    intro h
    rw [h,pow_zero,mul_one] at hmin
    exact not_lt_of_ge ha hmin
  refine ⟨⟨k-1,by omega⟩,?_,?_⟩
  · exact le_of_not_gt (Nat.find_min hex (show k-1 < k by omega))
  · change 2*x < A*q^(k-1+1)
    rwa [show k-1+1 = k by omega]

noncomputable def geomCoord {D : ℕ} (A q a : ℝ) (i : Fin D) : ℝ :=
  center (a/(A*q^(i.val+1)))

theorem geom_separate {a b A q : ℝ} {D : ℕ} (hq : 0 < q) (hA : 0 < A)
    (ha : A ≤ 2*(b-a)) (hb : 2*(b-a) < A*q^D) :
    ∃ i : Fin D, 5 ≤ |10*q*geomCoord A q a i - 10*q*geomCoord A q b i| := by
  obtain ⟨i,h1,h2⟩ := geom_witness hq ha hb
  refine ⟨i,?_⟩
  let L := A*q^(i.val+1)
  have hl : 0 < L := by unfold L; positivity
  have hle : a/L ≤ b/L := div_le_div_of_nonneg_right (by linarith only [ha,hA]) hl.le
  have hsm : b/L-a/L ≤ 1/2 := by
    rw [← sub_div, div_le_iff₀ hl]
    unfold L
    linarith only [h2]
  have hw : 5 ≤ 10*q*(b/L-a/L) := by
    rw [← sub_div,← mul_div_assoc,le_div_iff₀ hl]
    unfold L
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right h1 hq.le]
  rw [← mul_sub, abs_mul,abs_of_pos (by positivity : (0:ℝ)<10*q)]
  exact hw.trans (mul_le_mul_of_nonneg_left (centered_distance hle hsm) (by positivity))

variable {ι : Type*} [Fintype ι]
theorem rounded_sq_error {Q E : ℝ} {x y : ι → ℝ}
    (hx : ∀ i, 0 ≤ rho (x i)) (hy : ∀ i, 0 ≤ rho (y i))
    (he : ∀ i, |x i-y i| ≤ E)
    (hb : Fintype.card ι * (Q^2 * E) ≤ 1) :
    |sq (fun i => Q*x i) - sq (fun i => Q*y i)| ≤ 1 := by
  unfold sq
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : ι, Q^2 * E := by
      apply Finset.sum_le_sum
      intro i _
      have hm : |x i+y i| ≤ 1 := (abs_add_le _ _).trans (by
        linarith only [show |x i| ≤ 1/2 from sub_nonneg.mp (hx i),
          show |y i| ≤ 1/2 from sub_nonneg.mp (hy i)])
      rw [show (Q*x i)^2-(Q*y i)^2= Q^2*((x i-y i)*(x i+y i)) by ring,
        abs_mul,abs_of_nonneg (sq_nonneg Q),abs_mul]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg Q)
      exact (mul_le_mul_of_nonneg_left hm (abs_nonneg _)).trans (by simpa using he i)
    _ ≤ 1 := by simpa [Finset.sum_const, nsmul_eq_mul] using hb

theorem mesh_to_exact {N C : ℕ} {eps E x y x' y' : ℝ} (hc : 0 < C)
    (he : 0 < eps) (he' : eps ≤ E) (hs : 1/2 < 2^N * eps)
    (hx : |x-x'| ≤ E) (hy : |y-y'| ≤ E) (hdom : 0 ≤ rho x') (hdom' : 0 ≤ rho y')
    (h : ycell N C eps x' = ycell N C eps y') :
    |y-x| ≤ 3*max E (1/(C:ℝ)) := by
  have hh : |x'-y'| ≤ max E (1/(C:ℝ)) := by
    apply (ycell_diameter he hc hdom hdom' hs h).trans
    exact max_le_max he' (div_le_div_of_nonneg_right
      (by unfold rho; linarith only [abs_nonneg x']) (by positivity))
  have hle := le_max_left E (1/(C:ℝ))
  rw [abs_sub_le_iff] at hx hy hh ⊢
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hh.1,hh.2,hle]

end MultiScale187
end

section
namespace MultiScale187

/-- One layer with nested geometric periods and an aligned input grid. -/
structure Layer where
  D : ℕ
  A : ℝ
  q : ℝ
  B : ℝ
  C : ℕ
  E : ℝ
  m : Fin D → ℕ
  N : Fin D → ℕ
  posA : 0 < A
  posq : 0 < q
  posB : 0 < B
  posC : 0 < C
  posm : ∀ i, 0 < m i
  align : ∀ i, A*q^(i.val+1) = (2*m i:ℝ)*B
  small : ∀ i, 1/(2*m i:ℝ) ≤ E
  cover : ∀ i, 1/2 < 2^(N i) * (1/(2*m i:ℝ))
  noise : (D:ℝ)*((10*q)^2*E) ≤ 1

namespace Layer
variable (L : Layer)
noncomputable def eps (i : Fin L.D) : ℝ := 1/(2*L.m i:ℝ)
noncomputable def exactY (a : ℝ) (i : Fin L.D) := geomCoord L.A L.q a i
noncomputable def rounded (a : ℝ) (i : Fin L.D) := center ((⌊a/L.B⌋:ℝ)/(2*L.m i))
noncomputable def bands (a : ℝ) := ⌊sq (fun i => 10*L.q*L.rounded a i)⌋
noncomputable def cells (a : ℝ) (i : Fin L.D) :=
  ycell (L.N i) L.C (L.eps i) (L.rounded a i)
noncomputable def key (a : ℝ) := (L.cells a,L.bands a)

theorem eps_pos (i : Fin L.D) : 0 < L.eps i := by
  have hm := L.posm i
  unfold eps
  positivity

theorem rounding (a : ℝ) (i : Fin L.D) :
    L.rounded a i = L.exactY a i - Int.fract (a/L.B) * L.eps i := by
  unfold rounded exactY geomCoord eps
  rw [center_round _ _ (L.posm i), L.align i, mul_comm (2*(L.m i:ℝ)) L.B,
    div_div, mul_one_div]

theorem coord_error (a : ℝ) (i : Fin L.D) :
    |L.exactY a i-L.rounded a i| ≤ L.E := by
  rw [L.rounding, sub_sub_cancel]
  have hp := L.eps_pos i
  rw [abs_of_nonneg (mul_nonneg (Int.fract_nonneg _) hp.le)]
  exact (mul_le_of_le_one_left hp.le (Int.fract_lt_one _).le).trans (L.small i)

theorem band_error (a : ℝ) :
    |sq (fun i => 10*L.q*L.exactY a i) - sq (fun i => 10*L.q*L.rounded a i)| ≤ 1 := by
  apply rounded_sq_error (E:=L.E) (fun _ => center_rho _) (fun _ => center_rho _) (L.coord_error a)
  simpa using L.noise

theorem close_of_key {a b : ℝ} (h : L.key a = L.key b) (i : Fin L.D) :
    |L.exactY b i - L.exactY a i| ≤ 3*max L.E (1/(L.C:ℝ)) := by
  exact mesh_to_exact L.posC (L.eps_pos i) (L.small i) (L.cover i) (L.coord_error a i)
    (L.coord_error b i) (center_rho _) (center_rho _) (congrFun (congrArg Prod.fst h) i)

/-- The complete no-three lemma. It depends only on the active layer's Y data;
hence it also holds for any key refining these cells and bands. -/
theorem no_three {a d : ℝ} {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hmin : L.A ≤ 2*d) (hmax : 2*(((r:ℝ)+s)*d) < L.A*L.q^L.D)
    (hwidth : ((r:ℝ)+s)*(3*max L.E (1/(L.C:ℝ))) < 1)
    (hab : L.key a = L.key (a+r*d))
    (hbc : L.key (a+r*d) = L.key (a+((r:ℝ)+s)*d)) : False := by
  let b := a+r*d
  let c := a+((r:ℝ)+s)*d
  have hd : 0 < d := by linarith only [hmin,L.posA]
  have hdr : d ≤ (r:ℝ)*d := le_mul_of_one_le_left hd.le (by exact_mod_cast hr)
  have hds : d ≤ (s:ℝ)*d := le_mul_of_one_le_left hd.le (by exact_mod_cast hs)
  have hsep1 := geom_separate (a:=a) (b:=b) (D:=L.D) L.posq L.posA
    (by unfold b; linarith only [hmin,hdr]) (by unfold b; linarith only [hmax,hds,hd])
  have hsep2 := geom_separate (a:=b) (b:=c) (D:=L.D) L.posq L.posA
    (by unfold b c; linarith only [hmin,hds]) (by unfold b c; linarith only [hmax,hdr,hd])
  have haff (i : Fin L.D) : ((r:ℝ)+s)*(10*L.q*L.exactY b i) =
      s*(10*L.q*L.exactY a i) + r*(10*L.q*L.exactY c i) := by
    have h1 := L.close_of_key hab i
    have h2 := L.close_of_key hbc i
    unfold b c exactY geomCoord
    unfold exactY geomCoord at h1 h2
    simp only [add_div,mul_div_assoc] at h1 h2 ⊢
    have hf := centered_affine hr hs hwidth h1 h2
    linear_combination (10*L.q)*hf
  obtain ⟨j,hj⟩ := hsep2
  rw [abs_sub_comm] at hj
  exact no_three_in_band (by positivity) (by positivity) haff hsep1 ⟨j,hj⟩
    (L.band_error a) (L.band_error b) (L.band_error c)
    (congrArg Prod.snd hab) (congrArg Prod.snd hbc.symm)

end Layer
end MultiScale187
end
