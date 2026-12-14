import Conjectures.Goldbach.Hx1454Exceptions.Part015
import Conjectures.Goldbach.Hx1454Exceptions.Part018
import Conjectures.Goldbach.Hx1454Exceptions.Part019
import Conjectures.Goldbach.Hx1454Exceptions.Part022

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.LabelPairs -/
section
namespace HXEX19.Collision

open AddCircle Finset ArcChoice

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {α β γ : Type} {Z A D : ℝ} {S : Finset α} {E : Finset β}

private theorem closePairs_eq (S : Finset α) (x : α → AddCircle (1:ℝ)) (Z : ℝ) :
    closePairs S x Z = ∑ s ∈ S, ∑ t ∈ S, if ‖x s - x t‖ ≤ 1/(8*Z) then (1:ℝ) else 0 := by
  unfold closePairs
  exact sum_congr rfl fun s _ => by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem closePairs_repeated [DecidableEq γ] (T : Finset γ)
    (x : γ → AddCircle (1:ℝ)) (Z : ℝ) (p : α → γ) (hd : 0 ≤ D)
    (hp : ∀ s ∈ S, p s ∈ T)
    (hD : ∀ t ∈ T, ((S.filter fun s => p s = t).card:ℝ) ≤ D) :
    closePairs S (fun s => x (p s)) Z ≤ D^2 * closePairs T x Z := by
  rw [closePairs_eq,closePairs_eq]
  exact pair_repeated (fun a b => if ‖x a - x b‖ ≤ 1/(8*Z) then (1:ℝ) else 0)
    hd hp hD (by intros; split <;> simp)

theorem labelled_mass (b : β → ℂ) (f : β → ℕ) (hd : 0 ≤ D) (hz' : 0 ≤ Z)
    (hf : ∀ m ∈ E, 0 < f m ∧ (f m:ℝ) ≤ Z)
    (hD : ∀ n ∈ E.image f, ((E.filter fun m => f m = n).card:ℝ) ≤ D)
    (hb : ∀ m ∈ E, ‖b m‖ ≤ A) :
    (∑ m ∈ E, ‖b m‖^2) ≤ D * Z * A^2 := by
  have hz : E.image f ⊆ Icc 1 ⌊Z⌋₊ := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨(hf _ hm).1,Nat.le_floor (hf _ hm).2⟩
  have hp := sum_repeated (fun _ : ℕ => A^2) (fun _ hm => mem_image_of_mem f hm)
    hD (fun _ _ => sq_nonneg _)
  have hc := card_le_card hz
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  have hc' : ((E.image f).card:ℝ) ≤ Z :=
      (Nat.cast_le.mpr hc).trans (Nat.floor_le hz')
  apply (sum_le_sum (s:=E) (fun m hm => pow_le_pow_left₀ (norm_nonneg _) (hb m hm) 2)).trans
  apply hp.trans
  rw [sum_const, nsmul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc' (sq_nonneg _)) hd

variable {X L : ℕ} {V P δ H : ℝ} {J U : Finset ℕ} {t : AddCircle (1:ℝ)}

noncomputable def orbitLabel (X : ℕ) (t : AddCircle (1:ℝ)) (w : ℕ × ℕ) :
    AddCircle (1:ℝ) := w.2 • (t + sample X w.1)

theorem labelled_relations (p : α → ℕ × ℕ)
    (hx : 0 < X) (hv : 0 < V) (hc : Critical X δ t J V P)
    (hh : 1 ≤ H) (hz : 1 ≤ Z) (hl : 0 < L) (hu : Z/(2*L) ≤ 4*(X:ℝ))
    (hs : ∀ u ∈ U, 0 < u ∧ (u:ℝ) ≤ H) (hd : 0 ≤ D)
    (hp : ∀ s ∈ S, p s ∈ J ×ˢ U)
    (hD : ∀ w ∈ J ×ˢ U, ((S.filter fun s => p s = w).card:ℝ) ≤ D) :
    closePairs S (fun s => orbitLabel X t (p s)) Z * Z ≤
      D^2 * ((J.card:ℝ) * (16384 * (H*L)^2 *
        ((J.card:ℝ)*diagonal (H*L) Z + 2*rowCost X δ V H Z L))) := by
  have h := closePairs_repeated (J ×ˢ U) (orbitLabel X t) Z p hd hp hD
  apply (mul_le_mul_of_nonneg_right h (zero_le_one.trans hz)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold closePairs orbitLabel
  rw [relation_sum J U (fun i => t + sample X i) Z]
  exact all_relations hx hv hc hh hz hl hu hs

end HXEX19.Collision
end

/- Goldbach19.LabelGroup -/
section
namespace HXEX19.Collision

open AddCircle Finset ArcChoice

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {α β : Type} {S : Finset α} {E : Finset β}
  {X L d : ℕ} {V P δ H Z A B D G : ℝ} {J U : Finset ℕ} {t : AddCircle (1:ℝ)}

noncomputable def screenedSum (S : Finset α) (E : Finset β) (X : ℕ) (t : AddCircle (1:ℝ))
    (p : α → ℕ × ℕ) (f : β → ℕ) (a : α → ℂ) (b : β → ℂ)
    (cuts : List ((α → ℕ) × (β → ℕ))) (q : α → ℕ) (v : β → ℕ → ℝ) : ℂ :=
  ∑ m ∈ E, b m * ∑ s ∈ S, (v m (q s):ℂ) *
    screened (labelledPhase (fun s => orbitLabel X t (p s)) a f) cuts m s

set_option maxRecDepth 4096 in
theorem labelled_group (p : α → ℕ × ℕ) (f : β → ℕ) (a : α → ℂ) (b : β → ℂ)
    (cuts : List ((α → ℕ) × (β → ℕ))) (q : α → ℕ) (v : β → ℕ → ℝ)
    (hx : 0 < X) (hv : 0 < V) (hc : Critical X δ t J V P)
    (hh : 1 ≤ H) (hz : 1 ≤ Z) (hl : 0 < L) (hu : Z/(2*L) ≤ 4*(X:ℝ))
    (hs : ∀ u ∈ U, 0 < u ∧ (u:ℝ) ≤ H) (hd : 0 ≤ D) (hg : 0 ≤ G)
    (hp : ∀ s ∈ S, p s ∈ J ×ˢ U)
    (hD : ∀ w ∈ J ×ˢ U, ((S.filter fun s => p s = w).card:ℝ) ≤ D)
    (hf : ∀ m ∈ E, 0 < f m ∧ (f m:ℝ) ≤ Z)
    (hG : ∀ n ∈ E.image f, ((E.filter fun m => f m = n).card:ℝ) ≤ G)
    (ha : ∀ s ∈ S, ‖a s‖ ≤ A) (hb : ∀ m ∈ E, ‖b m‖ ≤ B)
    (hk : ∀ c ∈ cuts, ∀ s ∈ S, c.1 s < 2^d) (hq : ∀ s ∈ S, q s < 2^d)
    (hw : ∀ m, Antitone (v m) ∧ (∀ n, 0 ≤ v m n) ∧ (∀ n, v m n ≤ 1)) :
    ‖screenedSum S E X t p f a b cuts q v‖^2 ≤
      524288*Z*(A*D*(B*G)*((d:ℝ)+1)^(cuts.length+1))^2 * J.card * (H*L)^2 *
        (J.card*diagonal (H*L) Z + 2*rowCost X δ V H Z L) := by
  have hz' := zero_lt_one.trans_le hz
  have hm := labelled_mass b f hg hz'.le hf hG hb
  have hr := labelled_relations p hx hv hc hh hz hl hu hs hd hp hD
  have he := label_sieve (fun s => orbitLabel X t (p s)) a f b cuts q v
    hz hg (fun m h => (hf _ h).2) hG ha hk hq hw
  have hc' : 0 ≤ closePairs S (fun s => orbitLabel X t (p s)) Z :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  apply he.trans
  rw [show 2 * (cuts.length+1) = (cuts.length+1)*2 by omega, pow_mul]
  refine le_trans (mul_le_mul hm (le_refl _) (by positivity) (by positivity)) ?_
  let T := G*Z*B^2 * (((d:ℝ)+1)^(cuts.length+1))^2 * G * (32*A^2)
  have hop := mul_le_mul_of_nonneg_left hr (show 0 ≤ T by unfold T; positivity)
  refine le_trans ?_ (hop.trans_eq ?_) <;> unfold T
  · exact le_of_eq (by ring)
  · ring

end HXEX19.Collision
end

/- Goldbach19.SplitBudget -/
section
namespace HXEX19.Collision

theorem split_budget {x W M Z E V δ : ℝ} (hx : 1 ≤ x) (hw : 1 ≤ W) (hm : 0 < M)
    (hz : 1 ≤ Z) (ha : M ≤ W^4) (hb : M ≤ 4*x) (hc : Z*W ≤ 2^80*M)
    (hu : Z*W ≤ 4*x) (hv : x^(11/16+δ/2) ≤ 2*V)
    (ht : W ≤ 2*x^(3/8:ℝ) ∨ 2^20*(2^80)^3*E^2*M*W ≤ V^2) :
    let H := 2^80 * W
    1 ≤ H ∧ H*Z ≤ 2^82*x ∧ Z ≤ 2^82*x^(3/4:ℝ) ∧
    ((Z*H^2 ≤ 2^163*x^(11/8:ℝ) ∧ x^(11/16+δ/2) ≤ 2*V) ∨
      2*(524288*E^2*Z*H^2) ≤ V^2) := by
  dsimp only
  have hx' := zero_lt_one.trans_le hx
  have hw' := zero_lt_one.trans_le hw
  have hz' := zero_lt_one.trans_le hz
  have hh : 1 ≤ 2^80*W := hw.trans (le_mul_of_one_le_left hw'.le (by norm_num))
  have h1 : 2^80 * W * Z ≤ 2^82*x := by
    rw [mul_assoc,mul_comm W]
    exact (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 2^80)).trans_eq (by ring)
  refine ⟨hh,h1,long_bound hw' hm hx hz'.le ha hb hc,?_⟩
  rcases ht with hs|hs
  · refine Or.inl ⟨?_,hv⟩
    have h2 := mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 2^80)
    rw [sq, ← mul_assoc, mul_comm Z]
    apply (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq
    rw [show (11/8:ℝ) = 3/8+1 by norm_num,Real.rpow_add_one hx'.ne']
    ring
  · right
    calc
      _ = 2^20*(2^80)^2*E^2*W*(Z*W) := by ring
      _ ≤ 2^20*(2^80)^2*E^2*W*(2^80*M) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
      _ = 2^20*(2^80)^3*E^2*M*W := by ring
      _ ≤ V^2 := hs

end HXEX19.Collision
end

/- Goldbach19.LabelTest -/
section
namespace HXEX19.Collision

open AddCircle Finset ArcChoice

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {α β : Type} {S : Finset α} {E : Finset β}
  {X d : ℕ} {V P δ W M F Z A B D G : ℝ} {J U : Finset ℕ} {t : AddCircle (1:ℝ)}

noncomputable def screenCost (A B D G : ℝ) (d k : ℕ) : ℝ :=
  A*D*(B*G)*((d:ℝ)+1)^(k+1)

set_option maxRecDepth 4096 in
theorem labelled_test (p : α → ℕ × ℕ) (f : β → ℕ) (a : α → ℂ) (b : β → ℂ)
    (cuts : List ((α → ℕ) × (β → ℕ))) (q : α → ℕ) (v : β → ℕ → ℝ)
    (hx : 0 < X) (hv : 0 < V) (hc : Critical X δ t J V P)
    (hδ : 0 < δ) (hV : (X:ℝ)^(11/16+δ/2) ≤ 2*V)
    (hW : 1 ≤ W) (hM : 0 < M) (hz : 1 ≤ Z) (h1 : M ≤ W^4)
    (h2 : M ≤ 4*(X:ℝ)) (h3 : Z*W ≤ 2^80*M) (h4 : Z*W ≤ 4*(X:ℝ))
    (hs : ∀ u ∈ U, 0 < u ∧ (u:ℝ) ≤ 2^80*W) (hd : 0 ≤ D) (hg : 0 ≤ G)
    (hp' : ∀ s ∈ S, p s ∈ J ×ˢ U)
    (hD : ∀ w ∈ J ×ˢ U, ((S.filter fun s => p s = w).card:ℝ) ≤ D)
    (hf : ∀ m ∈ E, 0 < f m ∧ (f m:ℝ) ≤ Z)
    (hG : ∀ n ∈ E.image f, ((E.filter fun m => f m = n).card:ℝ) ≤ G)
    (ha : ∀ s ∈ S, ‖a s‖ ≤ A) (hb : ∀ m ∈ E, ‖b m‖ ≤ B)
    (hk : ∀ c ∈ cuts, ∀ s ∈ S, c.1 s < 2^d) (hq : ∀ s ∈ S, q s < 2^d)
    (hw : ∀ m, Antitone (v m) ∧ (∀ n, 0 ≤ v m n) ∧ (∀ n, v m n ≤ 1))
    (he : (J.card:ℝ)*V ≤ F*‖screenedSum S E X t p f a b cuts q v‖)
    (hnn : 0 ≤ F*screenCost A B D G d cuts.length)
    (hsmall : F*screenCost A B D G d cuts.length*2^160 ≤ (X:ℝ)^(δ/4))
    (hwidth : W ≤ 2*(X:ℝ)^(3/8:ℝ) ∨
      2^20*(2^80)^3*(F*screenCost A B D G d cuts.length)^2*M*W ≤ V^2) :
    (J.card:ℝ)*V^4 ≤ (X:ℝ)*(X:ℝ)^(19/8+δ) := by
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hn : 0 < (J.card:ℝ) := lt_trans (by positivity) hc.2.1
  have hp : (X:ℝ)^(11/16:ℝ) ≤ 2*V :=
    (Real.rpow_le_rpow_of_exponent_le hx' (by linarith : (11/16:ℝ) ≤ 11/16+δ/2)).trans hV
  obtain ⟨hh,hu,hz',ha'⟩ := split_budget hx' hW hM hz h1 h2 h3 h4 hV hwidth
  have hh0 := zero_lt_one.trans_le hh
  have hz0 := zero_lt_one.trans_le hz
  obtain ⟨L,hl,hl',hr⟩ := group_scale hh0 hz hx' hz'
  have hl1 : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  have hL : Z/(2*L) ≤ 4*(X:ℝ) :=
    (div_le_self hz0.le (by linarith)).trans ((le_mul_of_one_le_right hz0.le hW).trans h4)
  have hrow := group_row hx hv hh0 hz0 hl hδ hu hz' hp hr
  have hsum := labelled_group p f a b cuts q v hx hv hc hh hz hl hL hs hd hg
    hp' hD hf hG ha hb hk hq hw
  exact group_absorb_at_height hx' hδ hn hv hh0 hz0 he hnn hsum hrow hl' ha' hsmall

end HXEX19.Collision
end

/- Goldbach19.ScreenData -/
section
namespace HXEX19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset PrimeCut Collision

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

abbrev ShortLabel := ℕ × ℕ × ℕ
abbrev LongLabel := ℕ × ℕ

structure ScreenData (X : ℕ) (t : AddCircle (1:ℝ)) (J : Finset ℕ) (V : ℝ)
    (W M : ℕ) (T D : ℝ) where
  S : Finset ShortLabel
  E : Finset LongLabel
  U : Finset ℕ
  Z : ℝ
  p : ShortLabel → ℕ × ℕ
  f : LongLabel → ℕ
  a : ShortLabel → ℂ
  b : LongLabel → ℂ
  cuts : List ((ShortLabel → ℕ) × (LongLabel → ℕ))
  q : ShortLabel → ℕ
  v : LongLabel → ℕ → ℝ
  hlen : cuts.length = 3
  hW : 1 ≤ (W:ℝ)
  hM : 0 < (M:ℝ)
  hz : 1 ≤ Z
  h1 : (M:ℝ) ≤ (W:ℝ)^4
  h2 : (M:ℝ) ≤ 4*(X:ℝ)
  h3 : Z*W ≤ 2^80*(M:ℝ)
  h4 : Z*W ≤ 4*(X:ℝ)
  hs : ∀ u ∈ U, 0 < u ∧ (u:ℝ) ≤ 2^80*(W:ℝ)
  hd : 0 ≤ D
  hp : ∀ s ∈ S, p s ∈ J ×ˢ U
  hD : ∀ w ∈ J ×ˢ U, ((S.filter fun s => p s = w).card:ℝ) ≤ D
  hf : ∀ m ∈ E, 0 < f m ∧ (f m:ℝ) ≤ Z
  hG : ∀ n ∈ E.image f, ((E.filter fun m => f m = n).card:ℝ) ≤ D
  ha : ∀ s ∈ S, ‖a s‖ ≤ T
  hb : ∀ m ∈ E, ‖b m‖ ≤ T^2*D^80
  hk : ∀ r ∈ cuts, ∀ s ∈ S, r.1 s < 2^depth (4*X)
  hq : ∀ s ∈ S, q s < 2^depth (4*X)
  hw : ∀ m, Antitone (v m) ∧ (∀ n, 0 ≤ v m n) ∧ (∀ n, v m n ≤ 1)
  he : (J.card:ℝ)*V ≤ 4*(depth (4*X):ℝ)*loss (4*X)*‖screenedSum S E X t p f a b cuts q v‖

namespace SliceScreen

variable {ψ : ℝ → ℝ} {X j k : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j} {i l : Part j} {c : Bool × ℕ}

noncomputable def xs (K A : ℕ) (c : Bool × ℕ) : Finset ℕ :=
  (slice K (atomBand A) c).image shortPart

noncomputable def ys (K A : ℕ) (c : Bool × ℕ) : Finset ℕ :=
  (slice K (atomBand A) c).image longPart

def longEnd (X M W : ℕ) : ℕ := min (4*X) (2^80*M) / W

def shortLabels (J U : Finset ℕ) (L : ℕ) : Finset ShortLabel := J ×ˢ U ×ˢ atomBand L

def longLabels (X : ℕ) (R : Finset ℕ) (Z : ℕ) : Finset LongLabel :=
  (R ×ˢ Icc 1 (4*X)).filter fun m => m.1*m.2 ≤ Z

def shortKey (u : ShortLabel) : ℕ := u.2.1*u.2.2

def pairKey (u : ShortLabel) : ℕ × ℕ := (u.1,shortKey u)

def longKey (m : LongLabel) : ℕ := m.1*m.2

theorem xs_bounds (hb : SliceBlock ψ X δ t J V P j s i l k c)
    {x : ℕ} (hx : x ∈ xs (2^k) (width s i) c) :
    0 < x ∧ x ≤ 4*X ∧ 2^c.2 ≤ x ∧ x < 2*2^c.2 := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨_,_,h1,h2,h3,h4⟩ := member_window hb.start hb.below hz
  exact ⟨(by positivity : 0 < (2:ℕ)^k).trans_le h1,h2.le.trans hb.inside,h3,h4⟩

theorem ys_bounds (hb : SliceBlock ψ X δ t J V P j s i l k c)
    {y : ℕ} (hy : y ∈ ys (2^k) (width s i) c) :
    0 < y ∧ y ≤ 4*X ∧ 2^c.2*y ≤ 2*width s i := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  obtain ⟨ho,hs,_,_,hx,_⟩ := member_window hb.start hb.below hz
  have hy : 0 < longPart z := by
    unfold longPart
    split
    · exact hs.2.1
    · exact hs.2.2.2.1
  have h := (Nat.mul_le_mul_right (longPart z) hx).trans
    ((recover z).le.trans (mem_Ico.mp ho).2.le)
  exact ⟨hy,(Nat.le_mul_of_pos_left _ (by positivity)).trans (h.trans hb.inside),h⟩

theorem short_width (hb : SliceBlock ψ X δ t J V P j s i l k c) :
    4*(2^c.2*width s l) ≤ length s := by
  have h2 : 2 ≤ width s l := by
    have h := hb.start.trans_le (hb.lower.trans (hb.upper.trans hb.ordered))
    exact h
  calc
    _ = 2^c.2 * (4 * width s l) := by ring
    _ ≤ width s i * ((width s l)^3 * width s l) := Nat.mul_le_mul hb.upper
      (Nat.mul_le_mul_right _ ((by decide : 4 ≤ (2:ℕ)^3).trans (Nat.pow_le_pow_left h2 3)))
    _ = width s i * (width s l)^4 := by ring
    _ ≤ _ := hb.product

theorem short_bounds (hb : SliceBlock ψ X δ t J V P j s i l k c)
    {x z : ℕ} (hx : x ∈ xs (2^k) (width s i) c) (hz : z ∈ atomBand (width s l)) :
    2^c.2*width s l ≤ x*z ∧ x*z ≤ 4*(2^c.2*width s l) ∧ x*z ≤ 4*X := by
  obtain ⟨_,_,hx1,hx2⟩ := xs_bounds hb hx
  obtain ⟨hz1,hz2⟩ := mem_Ico.mp hz
  have h : x*z ≤ 4*(2^c.2*width s l) := (Nat.mul_le_mul hx2.le hz2.le).trans_eq (by ring)
  exact ⟨Nat.mul_le_mul hx1 hz1,h,h.trans ((short_width hb).trans hb.five.narrow.flat.product.upper.le)⟩

theorem long_limits (hb : SliceBlock ψ X δ t J V P j s i l k c) :
    let W := 2^c.2*width s l
    let Z := longEnd X (length s) W
    1 ≤ Z ∧ Z ≤ 4*X ∧ Z*W ≤ 2^80*length s ∧ Z*W ≤ 4*X := by
  let W := 2^c.2*width s l
  have hw : 0 < W := Nat.mul_pos (by positivity) (width_pos _ _)
  have hM : W ≤ length s := (Nat.le_mul_of_pos_left _ (by decide)).trans (short_width hb)
  have hu := hb.five.narrow.flat.product.upper.le
  have h : W ≤ min (4*X) (2^80*length s) := le_min (hM.trans hu)
    (hM.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have hl := Nat.div_mul_le_self (min (4*X) (2^80*length s)) W
  exact ⟨(Nat.le_div_iff_mul_le hw).mpr (by simpa only [one_mul] using h),
    (Nat.div_le_self _ _).trans (min_le_left _ _),hl.trans (min_le_right _ _),
    hl.trans (min_le_left _ _)⟩

end SliceScreen

end HXEX19.Boxes
end
