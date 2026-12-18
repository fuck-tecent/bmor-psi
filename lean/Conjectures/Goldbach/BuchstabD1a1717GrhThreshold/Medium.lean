import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Vaughan

/- 
SPDX-License-Identifier: Apache-2.0
Adapted from gfhdhytghd and contributors, Goldbach-Proofs
PortWangRefinedExcludedSemiprimeUpper/Medium.lean at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b.
The factor exponent is 717/1000. The dyadic sides now run from
0.415 through 0.585 to include the enlarged strip.
-/

/- Middle -/
section

/-! Transfer a factor across its own cutoff and the interval on its side. -/
open Goldbach.Dyadic2k.HighModulus Finset Filter BB.Blocks
open Wang2.Pack (Weight clean save)
open scoped Classical
noncomputable section
namespace Wedge717

structure Eligible (H L : ℕ) (X Y : Weight) (f : ℕ → ℂ) : Prop where
  hx : Tame H 1 0 X
  hy : Tame H 1 0 Y
  small : ∀ n, Y n ≠ 0 → (n:ℝ) ≤ r3Y H
  shape : ∀ W i, (H:ℝ)^(0.024:ℝ) ≤ left H W i →
    Interval L (left H W i) (r3Right H W i) (BB.Blocks.window H W i X) f
  avoids : ∀ n, X n ≠ 0 → (H:ℝ)^(0.024:ℝ) ≤ n → ∀ p ∈ r3Primes H, ¬p ∣ n

def rest (H M i a b : ℕ) (Y V W : Weight) :=
  shift H M i a b (shift H M i (low H) (high H) Y * V) * W

def Price (H L p : ℕ) (w : Weight) (a b c d : ℕ) (X : Weight) :=
  ∀ V W : Weight, Tame H 2 1 V → Single H c d W →
    |action H L w (cut a b (X*V)*W)| ≤ save H p

def meshPrice (J p : ℕ) : Prop :=
  ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
    ∀ L, Site k L → ∀ w, BB.Pack.Ready k L J w →
    ∀ a b c d, Rect H L a b c d →
    ∀ X Y f, Eligible H L X Y f → Cancel H (fee J (pay p)) f →
      Price H L p w a b c d (cut (low H) (high H) (X*Y))

end Wedge717
end

end

/- MiddleCell -/
section

/-!
Adapted from our PortWangSieveSbbSameBandPairLowerPremise.HBMedium
(mesh_body, medium_short), Goldbach-Proofs, Apache-2.0.
The final factor belongs to the opposite side of the rectangle and is
convolved after the two interval shifts.
-/
open Goldbach.Dyadic2k.HighModulus Finset BB.Blocks
open Wang2.Pack (Weight)
namespace Wedge717

variable {H L a b c d M i : ℕ} {X Y V W : Weight} {f : ℕ → ℂ} [hh : R6Large H]

private lemma cell_short (hm : Mesh H M) (he : Eligible H L X Y f)
    (ha : Wang2.Pack.Active (BB.Blocks.window H M i X))
    (hb : Wang2.Pack.Active (Wedge717.rest H M i a b Y V W)) :
    Short H L (left H M i) (BB.Blocks.window H M i X) f := by
  obtain ⟨n,hn⟩ := ha
  obtain ⟨m,hv⟩ := hb
  have hh' : 1 < H := by exact_mod_cast hh.large
  have hx := (window_mem hn).1
  have hr := (Wang2.Pack.pos hn).trans_le (mesh_right hh' hm hx).1
  unfold Wedge717.rest at hv
  obtain ⟨u,_,_,hu,_⟩ := Wang2.Pack.mul_item hv
  obtain ⟨y,_,_,hy,_⟩ := Wang2.Pack.mul_item (shift_mem hr hu).2
  obtain ⟨ht,hy'⟩ := shift_mem hr hy
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mesh_scale hm hx (Wang2.Pack.pos hy') (he.small y hy') ht
  have hleft : (H:ℝ)^(0.024:ℝ) ≤ left H M i :=
    (r6_mono h₃.1).trans_eq (r6_log_eq (by omega : 0 < left H M i))
  refine ⟨h₁,h₂,h₃,⟨_,h₄,he.shape M i hleft⟩,?_,he.hx.kept _⟩
  intro j hj
  obtain ⟨hj₁,hj₂⟩ := window_mem hj
  rw [r3_fiber_Ioc hh',mem_Ioc] at hj₁
  exact he.avoids j hj₂ (hleft.trans (Nat.cast_le.mpr hj₁.1.le))

private lemma cell_body (hL : 0 < L) (hr : Rect H L a b c d) (hm : Mesh H M)
    (hy : Tame H 1 0 Y) (hv : Tame H 2 1 V) (hw : Single H c d W) :
    Body H L (Wedge717.rest H M i a b Y V W) (BB.Blocks.window H M i X) := by
  refine ⟨?_,((((hy.kept _).mul hv).kept _).mul hw.1).increase (by linarith [hm.large])
    (by decide) (by decide)⟩
  intro n m hn hm'
  have hh' : 1 < H := by exact_mod_cast hh.large
  obtain ⟨hnr,hnear⟩ := mesh_right hh' hm (window_mem hn).1
  unfold Wedge717.rest at hm'
  obtain ⟨u,v,he,hu,hv'⟩ := Wang2.Pack.mul_item hm'
  have hu' := mem_Ioc.mp (shift_mem ((Wang2.Pack.pos hn).trans_le hnr) hu).1
  have hw' := mem_Ioc.mp (hw.2 v hv')
  have hlo := Nat.mul_le_mul hu'.1.le hw'.1.le
  have hhi := Nat.mul_le_mul hu'.2 hw'.2
  have eq : r3Right H M i*u*v = m*r3Right H M i := by rw [← he]; ring
  rw [eq] at hlo hhi
  have hlo' := hr.bot.trans (Nat.mul_le_mul_left 120000 hlo)
  have hhi' := (Nat.mul_le_mul_left 1000 hhi).trans hr.top
  have h₁ := Nat.mul_le_mul_left m hnear
  simp only [show m*(4*r3Right H M i) = 4*(m*r3Right H M i) by ring,
    show m*(5*n)=5*(m*n) by ring] at h₁
  have h₂ := Nat.mul_le_mul_left m hnr
  rw [mul_assoc 400000]
  omega

theorem short_body (hL : 0 < L) (hr : Rect H L a b c d) (hm : Mesh H M)
    (he : Eligible H L X Y f) (hv : Tame H 2 1 V) (hw : Single H c d W)
    (ha : Wang2.Pack.Active (BB.Blocks.window H M i X))
    (hb : Wang2.Pack.Active (Wedge717.rest H M i a b Y V W)) :
    Short H L (left H M i) (BB.Blocks.window H M i X) f ∧
      Body H L (Wedge717.rest H M i a b Y V W) (BB.Blocks.window H M i X) :=
  ⟨cell_short hm he ha hb, cell_body hL hr hm he.hy hv hw⟩

end Wedge717

end

/- MiddleMesh -/
section

/-!
Adapted from our PortWangSieveSbbSameBandPairLowerPremise.Window and HBMedium
(Goldbach-Proofs, Apache-2.0). Window draws on RoughSemiprimeJointTenth.SparseWindows
at 535756d182695a46dcc52db63def774131db933d and WeakChenLi2026S2SieveLower.SparseWindows
at 64cc7901a8629e7d3865e45143b165b6924d9e6c.
We keep the factor on the opposite side intact while moving two cutoffs
on the first side. The divisor argument follows logtrusoul's
Dyadic2kLitHighModulusGhClosure.Part009.
-/

open Goldbach.Dyadic2k.HighModulus Finset Filter BB.Blocks
open Wang2.Pack (Weight save Active)
open scoped Classical
noncomputable section
namespace Wedge717

private lemma off_walls {H M a b c d n x : ℕ} (hn : n ∈ Ico 1 H)
    (h : n ∉ walls H M a b c d) (hx : x ∈ n.divisors) :
    x ∉ walls H M a b c d := by
  have step {C : ℕ} (hm : x ∈ r3Wall H M C) : n ∈ r3Wall H M C := by
    obtain ⟨_,y,hy,he⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨hn,y,join_dvd hx hy,he⟩
  simp only [walls,mem_union] at h ⊢
  exact fun he => h (he.imp (Or.imp step step) (Or.imp step step))

private lemma with_factor {H M a b c d n : ℕ} {X Y V W : Weight}
    (hH : 1 < H) (hn : n ∈ Ico 1 H) (hw : n ∉ walls H M a b c d) :
    (cut c d (cut a b (X*Y) * V) * W) n = (tiles H M a b c d X Y V * W) n := by
  refine BB.Blocks.mul_congr fun x hx => ?_
  have hxn := Nat.le_of_dvd (mem_Ico.mp hn).1 (Nat.dvd_of_mem_divisors hx)
  have hmem : x ∈ Ico 1 H :=
    mem_Ico.mpr ⟨Nat.pos_of_mem_divisors hx,hxn.trans_lt (mem_Ico.mp hn).2⟩
  exact (tiles_match hH hmem (off_walls hn hw hx)).symm

theorem mesh_price (J p : ℕ) : meshPrice J p := by
  filter_upwards [medium_save BB.First.good J (pay p),site_mesh p,dyadic.eventually r6_large]
    with k hs hm hh H L h w hw a b c d hr X Y f he hc V W hv hW
  have : R6Large H := hh
  let M := meshFor p
  let z := tiles H M (low H) (high H) a b X Y V * W
  let F := cut a b (cut (low H) (high H) (X*Y) * V) * W
  have hl : 64 ≤ Real.log H := hm.large
  have h₁ : Tame H 7 6 F := ((((he.hx.mul he.hy).kept _).mul hv).kept _).mul hW.1
  have h₂ : Tame H 7 6 z := (tame_tiles he.hx he.hy hv).mul hW.1
  have ha : (H:ℝ)^(20/1000:ℝ) ≤ a :=
    (r6_mono (show (20/1000:ℝ) ≤ 0.415 by norm_num)).trans hr.bl
  have hd : |action H L w F - action H L w z| ≤ save H (p+1) := by
    refine sparse h hw (by linarith) h₁ h₂ _ (walls_card hm
      (edge_floor (by norm_num [bottom] : 24/1000 ≤ bottom))
      (edge_floor (by norm_num [top] : 24/1000 ≤ top))
      (Or.inr ha) (Or.inr (ha.trans (Nat.cast_le.mpr hr.ab)))) (fun n hn hn' => ?_)
    exact with_factor h.scale (Ico_subset_Ico_right h.high hn) hn'
  have ht : |action H L w z| ≤ save H (p+1) := by
    unfold z tiles
    rw [sum_mul,action_sum]
    have hcard : ((range (r3Count H M)).card:ℝ) ≤ (Real.log H)^(M+2) := by
      rw [card_range]
      exact r3_count_le (by linarith) M
    refine sum_save _ _ (by linarith) hcard (fun i _ => ?_)
    let A := window H M i X
    let B := Wedge717.rest H M i a b Y V W
    rw [cell,mul_assoc]
    change |action H L w (A*B)| ≤ save H (pay p)
    by_cases hA : Active A
    · by_cases hB : Active B
      · obtain ⟨hshort,hbody⟩ := short_body h.pos hr hm he hv hW hA hB
        exact hs L h w hw _ _ _ _ hshort hc hbody
      rw [mul_comm A]
      exact inactive hB
    exact inactive hA
  change |action H L w F| ≤ _
  have hjoin (x y : ℝ) : |x| ≤ |x-y| + |y| := by
    simpa only [sub_add_cancel] using abs_add_le (x-y) y
  exact (hjoin _ _).trans ((add_le_add hd ht).trans (save_join (by linarith) p))

end Wedge717
end

end
