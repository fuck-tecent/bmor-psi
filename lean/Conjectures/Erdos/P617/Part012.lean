import Mathlib
import Conjectures.Erdos.P617.Part011
/- Ported and split for v 4.36 from H0W4RD-dev/erdos-617-proof
609ef9b72d6d8bcdb7fa8d2207f61ee0ffe61cdf, Apache-2.0. See P617 for license. -/
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
namespace Launch
variable {V W : Type} {X Y C J L S H : Finset V} {x y i : V} 
  {r a Z d K : ℕ} {δ P u k f c α β b F : ℝ} {g e : V → ℝ}
  {G : Web V} {D : Arcs V W} {N : SimpleGraph V}
namespace Window
open Climb
variable {p T U A B w s y M t h R D X : ℝ}
variable {v : V → ℝ}
namespace Rank
variable (m : Rank L S e v Z d δ P x)
include m
lemma distance (a : CoreLine w c 0.55 s y)
    (cup : c ≤ 0.5) (small : c*w ≤ 0.24999)
    (top : 0.45 ≤ 1-v x) (price : (L.card:ℝ)*δ ≤ w)
    (due : 0.69+c*(1+depth L δ) < 0.24999*((d:ℝ)-1)+1) : False := by
  have d₀ (i : _) (hi : i ∈ L) (v₀ : v i ≤ 0.55) :
      e i ≤ c*v i+δ*P/w := center (m.localCost i hi) (mul_nonneg m.pd.le m.np) a v₀
  have d₁ (i : _) (hi : i ∈ L) : e i ≤ c*v i+δ*P/w+(0.75001-c) := by
    rcases le_or_gt (v i) 0.55 with u|u
    · linarith only [d₀ _ hi u,cup]
    rcases le_or_gt (1-v i) w with b|b
    · linarith only [clip (m.localCost i hi) (mul_nonneg m.pd.le m.np) small a.pw b]
    have s := (m.localCost i hi).raw _ a.pw
    have j : e i-δ*P/w ≤ 0.5 := by
      apply le_of_mul_le_mul_left _ (by linarith only [a.pw,b] : 0 < 1-v i+w)
      linarith only [s,b]
    linarith only [j,mul_le_mul_of_nonneg_left (by linarith only [u] : 1-v i ≤ 0.45) a.pc.le,cup]
  let R := S.erase x
  have r : R ⊆ L := (erase_subset ..).trans m.sub
  have outside (i : _) (hi : i ∈ L\R) : e i ≤ c*v i+δ*P/w := by
    obtain ⟨j,k⟩ := mem_sdiff.mp hi
    apply d₀ _ j
    by_cases n : i=x
    · subst i; linarith only [top]
    have z := m.rest _ (mem_sdiff.mpr ⟨j,fun m => k (mem_erase.mpr ⟨n,m⟩)⟩)
    linarith only [top,z]
  have i : (R.card:ℝ)+1=d := by exact_mod_cast (card_erase_add_one m.mem).trans m.card
  have e₁ := sum_le_sum (s:=R) fun i hi => d₁ i (r hi)
  have e₂ := sum_le_sum outside
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at e₁
  have z := sum_sdiff r (f:=fun i => c*v i+δ*P/w)
  rw [sum_add_distrib (s:=L),← mul_sum,sum_const,nsmul_eq_mul] at z
  have k : (L.card:ℝ)*(δ*P/w) ≤ P := by
    rw [← mul_div_assoc,div_le_iff₀ a.pw]
    linarith only [mul_le_mul_of_nonneg_right price m.np]
  unfold depth at due
  linarith only [m.coarse,due,i,congrArg (c*·) i,k,e₁,e₂,z,sum_sdiff r (f:=e),
    mul_le_mul_of_nonneg_left (m.cum _ (by rfl)) a.pc.le]

end Rank
end Window

end Launch
end
end Packet617

/- Integer estimates for the first reduction. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

namespace Launch

variable {V W : Type} {X Y C J L S H : Finset V} {x y i : V} 
  {r a Z d K : ℕ} {δ P u k f c α β b F : ℝ} {g e : V → ℝ}
  {G : Web V} {D : Arcs V W} {N : SimpleGraph V}

namespace Window
open Climb
variable {p T U A B w s y M t h R D X : ℝ}

lemma slab1_1_0 : Discount 0.8487 3 0.07 0.181 0.4533163 ∧
    Tail 0.124 0.181 0.08875 0.0893 0.13627 0.28611 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab1_1_1 : Discount 0.6323 11.2 0.45 0.102 0.5133648 ∧
    Tail 0.051 0.102 0.46875 0.4698 0.05209 0.5162 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab1_4_0 : Discount 0.7093 4 0.07 0.193 0.4748242 ∧
    Tail 0.129 0.193 0.08875 0.0899 0.14331 0.30053 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab1_4_1 : Discount 0.4932 11.2 0.45 0.159 0.4964905 ∧
    Tail 0.074 0.159 0.46875 0.4694 0.07767 0.55458 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab1_7_0 : Discount 0.5351 7 0.13 0.188 0.509729 ∧
    Tail 0.121 0.188 0.14875 0.1488 0.13315 0.33656 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab1_7_1 : Discount 0.3459 20.8 0.45 0.193 0.523727 ∧
    Tail 0.086 0.193 0.46875 0.4692 0.09214 0.57562 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab1_10_0 : Discount 0.439 10 0.11 0.188 0.5394781 ∧
    Tail 0.123 0.188 0.12875 0.1292 0.13558 0.32256 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab1_10_1 : Discount 0.3365 17.6 0.31 0.195 0.5419001 ∧
    Tail 0.104 0.195 0.32875 0.3291 0.11321 0.47298 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab1_10_2 : Discount 0.2247 49.6 0.45 0.202 0.5595075 ∧
    Tail 0.089 0.202 0.46875 0.4692 0.09592 0.58086 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab2_1_0 : Discount 0.4273 2 0.024 0.192 0.2085267 ∧
    Tail 0.129 0.192 0.0855 0.0858 0.14323 0.29647 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab2_1_1 : Discount 0.3535 3.84 0.3 0.198 0.2374868 ∧
    Tail 0.064 0.198 0.6375 0.6378 0.06743 0.70712 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab2_1_2 : Discount 0.2395 48 0.45 0.124 0.4078997 ∧
    Tail 0.036 0.124 0.7 0.7002 0.03666 0.73115 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab2_4_0 : Discount 0.3511 3 0.086 0.218 0.2416406 ∧
    Tail 0.126 0.218 0.2095 0.2101 0.1416 0.40826 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab2_4_1 : Discount 0.2596 13.76 0.3 0.252 0.351191 ∧
    Tail 0.078 0.252 0.6375 0.6376 0.08468 0.72539 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab2_4_2 : Discount 0.171 48 0.45 0.209 0.3921869 ∧
    Tail 0.057 0.209 0.7 0.7 0.05986 0.75902 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab2_7_0 : Discount 0.2406 6 0.065 0.225 0.3241932 ∧
    Tail 0.133 0.225 0.1675 0.1686 0.15114 0.38671 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab2_7_1 : Discount 0.2025 10.4 0.2 0.276 0.3625307 ∧
    Tail 0.116 0.276 0.4375 0.4379 0.13309 0.59728 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab2_7_2 : Discount 0.1745 32 0.3 0.355 0.4451339 ∧
    Tail 0.106 0.355 0.6375 0.6228 0.12484 0.74082 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab2_7_3 : Discount 0.1479 48 0.45 0.352 0.4325095 ∧
    Tail 0.098 0.352 0.7 0.6591 0.11374 0.76374 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab3_1_0 : Discount 0.0047 3.04 0.019 0.088 0 ∧
    Tail 0.07 0.088 0.1195 0.1272 0.07178 0.19857 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab3_1_1 : Discount 0.0962 3.04 0.084 0.173 0.0577343 ∧
    Tail 0.097 0.173 0.3145 0.3157 0.104 0.44513 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab3_1_2 : Discount 0.1493 13.44 0.23 0.446 0.2780503 ∧
    Tail 0.125 0.446 0.7525 0.6374 0.161 0.76163 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab3_1_3 : Discount 0.1078 36.8 0.45 0.399 0.2893287 ∧
    Tail 0.102 0.399 0.77 0.691 0.1219 0.79089 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab4_1_0 : Discount 0.007 24 0.15 0.266 0 ∧
    Tail 0.071 0.266 0.69375 0.6948 0.07682 0.77038 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab4_1_1 : Discount 0.0959 24 0.45 0.503 0.1489225 ∧
    Tail 0.112 0.503 0.85 0.748 0.14469 0.83285 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab5_1_0 : Discount 0.0109 23.2 0.145 0.394 0 ∧
    Tail 0.073 0.394 0.85625 0.7994 0.08252 0.86166 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

lemma slab5_1_1 : Discount 0.0733 23.2 0.45 0.502 0.0152255 ∧
    Tail 0.109 0.502 0.855 0.7575 0.13964 0.83898 := by
  refine ⟨?_,⟨?_,?_⟩⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  norm_num

namespace Rank
variable {v : V → ℝ} (m : Rank L S e v Z d δ P x)
include m

lemma early1_1 (k : d = 1) (_lz : 1 ≤ Z) (uz : Z ≤ 3) (last : 1-v x ≤ 0.45) : False := by
  subst d
  have hi : (Z:ℝ) ≤ 3 := by exact_mod_cast uz
  have height : depth L δ ≤ 0.0625 := by
    have a := m.short_depth hi
    norm_num at a
    linarith only [a]
  have z : (Z:ℝ)*δ ≤ 0.01875 := by
    linarith only [mul_le_mul hi m.ud m.pd.le (by norm_num)]
  have low : 3*δ ≤ pile S v := by
    have l := m.floor
    push_cast at l
    linarith only [l,mul_le_mul_of_nonneg_right (le_max_right (Z:ℝ) 3) m.pd.le]
  rcases le_total (1-v x) 0.07 with a0|l0
  · exact m.exclude slab1_1_0.1 slab1_1_0.2 a0
      (by exact Or.inr low) (by left; push_cast; linarith only [a0])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  exact m.exclude slab1_1_1.1 slab1_1_1.2 last
    (by right; linarith only [m.ud,l0,m.each m.mem]) (by left; push_cast; linarith only [last])
    (by push_cast; linarith only [z]) (by push_cast; linarith only [height])

lemma early1_4 (k : d = 1) (lz : 4 ≤ Z) (uz : Z ≤ 6) (last : 1-v x ≤ 0.45) : False := by
  subst d
  have hi : (Z:ℝ) ≤ 6 := by exact_mod_cast uz
  have height : depth L δ ≤ 0.175 := by
    have a := m.short_depth hi
    norm_num at a
    linarith only [a]
  have z : (Z:ℝ)*δ ≤ 0.0375 := by
    linarith only [mul_le_mul hi m.ud m.pd.le (by norm_num)]
  have low : 4*δ ≤ pile S v := by
    have l := m.floor
    push_cast at l
    linarith only [l,mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast lz : (4:ℝ) ≤ Z) (le_max_left _ 3)) m.pd.le]
  rcases le_total (1-v x) 0.07 with a0|l0
  · exact m.exclude slab1_4_0.1 slab1_4_0.2 a0
      (by exact Or.inr low) (by left; push_cast; linarith only [a0])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  exact m.exclude slab1_4_1.1 slab1_4_1.2 last
    (by right; linarith only [m.ud,l0,m.each m.mem]) (by left; push_cast; linarith only [last])
    (by push_cast; linarith only [z]) (by push_cast; linarith only [height])

lemma early1_7 (k : d = 1) (lz : 7 ≤ Z) (uz : Z ≤ 9) (last : 1-v x ≤ 0.45) : False := by
  subst d
  have hi : (Z:ℝ) ≤ 9 := by exact_mod_cast uz
  have height : depth L δ ≤ 0.34375 := by
    have a := m.short_depth hi
    norm_num at a
    linarith only [a]
  have z : (Z:ℝ)*δ ≤ 0.05625 := by
    linarith only [mul_le_mul hi m.ud m.pd.le (by norm_num)]
  have low : 7*δ ≤ pile S v := by
    have l := m.floor
    push_cast at l
    linarith only [l,mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast lz : (7:ℝ) ≤ Z) (le_max_left _ 3)) m.pd.le]
  rcases le_total (1-v x) 0.13 with a0|l0
  · exact m.exclude slab1_7_0.1 slab1_7_0.2 a0
      (by exact Or.inr low) (by left; push_cast; linarith only [a0])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  exact m.exclude slab1_7_1.1 slab1_7_1.2 last
    (by right; linarith only [m.ud,l0,m.each m.mem]) (by left; push_cast; linarith only [last])
    (by push_cast; linarith only [z]) (by push_cast; linarith only [height])

lemma early1_10 (k : d = 1) (lz : 10 ≤ Z) (last : 1-v x ≤ 0.45) : False := by
  subst d
  have height : depth L δ ≤ 0.50625 := by
    have a := m.height
    norm_num at a
    linarith only [a]
  have z := m.zd_max
  have low : 10*δ ≤ pile S v := by
    have l := m.floor
    push_cast at l
    linarith only [l,mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast lz : (10:ℝ) ≤ Z) (le_max_left _ 3)) m.pd.le]
  rcases le_total (1-v x) 0.11 with a0|l0
  · exact m.exclude slab1_10_0.1 slab1_10_0.2 a0
      (by exact Or.inr low) (by left; push_cast; linarith only [a0])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  rcases le_total (1-v x) 0.31 with a1|l1
  · exact m.exclude slab1_10_1.1 slab1_10_1.2 a1
      (by right; linarith only [m.ud,l0,m.each m.mem]) (by left; push_cast; linarith only [a1])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  exact m.exclude slab1_10_2.1 slab1_10_2.2 last
    (by right; linarith only [m.ud,l1,m.each m.mem]) (by left; push_cast; linarith only [last])
    (by push_cast; linarith only [z]) (by push_cast; linarith only [height])

lemma early2_1 (k : d = 2) (_lz : 1 ≤ Z) (uz : Z ≤ 3) (last : 1-v x ≤ 0.45) : False := by
  subst d
  have hi : (Z:ℝ) ≤ 3 := by exact_mod_cast uz
  have height : depth L δ ≤ 0.09375 := by
    have a := m.short_depth hi
    norm_num at a
    linarith only [a]
  have z : (Z:ℝ)*δ ≤ 0.01875 := by
    linarith only [mul_le_mul hi m.ud m.pd.le (by norm_num)]
  have low : 2*δ ≤ pile S v := by
    have l := m.floor
    push_cast at l
    linarith only [l,mul_le_mul_of_nonneg_right (le_max_right (Z:ℝ) 3) m.pd.le]
  rcases le_total (1-v x) 0.024 with a0|l0
  · exact m.exclude slab2_1_0.1 slab2_1_0.2 a0
      (by exact Or.inr low) (by left; push_cast; linarith only [a0])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  rcases le_total (1-v x) 0.3 with a1|l1
  · exact m.exclude slab2_1_1.1 slab2_1_1.2 a1
      (by right; linarith only [m.ud,l0,m.each m.mem]) (by left; push_cast; linarith only [a1])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  exact m.exclude slab2_1_2.1 slab2_1_2.2 last
    (by right; linarith only [m.ud,l1,m.each m.mem]) (by right; linarith only [l1])
    (by push_cast; linarith only [z]) (by push_cast; linarith only [height])

lemma early2_4 (k : d = 2) (lz : 4 ≤ Z) (uz : Z ≤ 6) (last : 1-v x ≤ 0.45) : False := by
  subst d
  have hi : (Z:ℝ) ≤ 6 := by exact_mod_cast uz
  have height : depth L δ ≤ 0.225 := by
    have a := m.short_depth hi
    norm_num at a
    linarith only [a]
  have z : (Z:ℝ)*δ ≤ 0.0375 := by
    linarith only [mul_le_mul hi m.ud m.pd.le (by norm_num)]
  have low : 3*δ ≤ pile S v := by
    have l := m.floor
    push_cast at l
    linarith only [l,mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast lz : (4:ℝ) ≤ Z) (le_max_left _ 3)) m.pd.le]
  rcases le_total (1-v x) 0.086 with a0|l0
  · exact m.exclude slab2_4_0.1 slab2_4_0.2 a0
      (by exact Or.inr low) (by left; push_cast; linarith only [a0])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  rcases le_total (1-v x) 0.3 with a1|l1
  · exact m.exclude slab2_4_1.1 slab2_4_1.2 a1
      (by right; linarith only [m.ud,l0,m.each m.mem]) (by left; push_cast; linarith only [a1])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  exact m.exclude slab2_4_2.1 slab2_4_2.2 last
    (by right; linarith only [m.ud,l1,m.each m.mem]) (by right; linarith only [l1])
    (by push_cast; linarith only [z]) (by push_cast; linarith only [height])

lemma early2_7 (k : d = 2) (lz : 7 ≤ Z) (last : 1-v x ≤ 0.45) : False := by
  subst d
  have height : depth L δ ≤ 0.58775 := by
    have a := m.height
    norm_num at a
    linarith only [a]
  have z := m.zd_max
  have low : 6*δ ≤ pile S v := by
    have l := m.floor
    push_cast at l
    linarith only [l,mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast lz : (7:ℝ) ≤ Z) (le_max_left _ 3)) m.pd.le]
  rcases le_total (1-v x) 0.065 with a0|l0
  · exact m.exclude slab2_7_0.1 slab2_7_0.2 a0
      (by exact Or.inr low) (by left; push_cast; linarith only [a0])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  rcases le_total (1-v x) 0.2 with a1|l1
  · exact m.exclude slab2_7_1.1 slab2_7_1.2 a1
      (by right; linarith only [m.ud,l0,m.each m.mem]) (by left; push_cast; linarith only [a1])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  rcases le_total (1-v x) 0.3 with a2|l2
  · exact m.exclude slab2_7_2.1 slab2_7_2.2 a2
      (by right; linarith only [m.ud,l1,m.each m.mem]) (by left; push_cast; linarith only [a2])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  exact m.exclude slab2_7_3.1 slab2_7_3.2 last
    (by right; linarith only [m.ud,l2,m.each m.mem]) (by right; linarith only [l2])
    (by push_cast; linarith only [z]) (by push_cast; linarith only [height])

lemma early3_1 (k : d = 3) (_lz : 1 ≤ Z) (last : 1-v x ≤ 0.45) : False := by
  subst d
  have height : depth L δ ≤ 0.6755 := by
    have a := m.height
    norm_num at a
    linarith only [a]
  have z := m.zd_max
  rcases le_total (1-v x) 0.019 with a0|l0
  · exact m.exclude slab3_1_0.1 slab3_1_0.2 a0
      (by left; rfl) (by left; push_cast; linarith only [a0])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  rcases le_total (1-v x) 0.084 with a1|l1
  · exact m.exclude slab3_1_1.1 slab3_1_1.2 a1
      (by right; linarith only [m.ud,l0,m.each m.mem]) (by left; push_cast; linarith only [a1])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  rcases le_total (1-v x) 0.23 with a2|l2
  · exact m.exclude slab3_1_2.1 slab3_1_2.2 a2
      (by right; linarith only [m.ud,l1,m.each m.mem]) (by left; push_cast; linarith only [a2])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  exact m.exclude slab3_1_3.1 slab3_1_3.2 last
    (by right; linarith only [m.ud,l2,m.each m.mem]) (by right; linarith only [l2])
    (by push_cast; linarith only [z]) (by push_cast; linarith only [height])

lemma early4_1 (k : d = 4) (_lz : 1 ≤ Z) (last : 1-v x ≤ 0.45) : False := by
  subst d
  have height : depth L δ ≤ 0.7695 := by
    have a := m.height
    norm_num at a
    linarith only [a]
  have z := m.zd_max
  rcases le_total (1-v x) 0.15 with a0|l0
  · exact m.exclude slab4_1_0.1 slab4_1_0.2 a0
      (by left; rfl) (by left; push_cast; linarith only [a0])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  exact m.exclude slab4_1_1.1 slab4_1_1.2 last
    (by right; linarith only [m.ud,l0,m.each m.mem]) (by right; linarith only [l0])
    (by push_cast; linarith only [z]) (by push_cast; linarith only [height])

lemma early5_1 (k : d = 5) (_lz : 1 ≤ Z) (last : 1-v x ≤ 0.45) : False := by
  subst d
  have height : depth L δ ≤ 0.86975 := by
    have a := m.height
    norm_num at a
    linarith only [a]
  have z := m.zd_max
  rcases le_total (1-v x) 0.145 with a0|l0
  · exact m.exclude slab5_1_0.1 slab5_1_0.2 a0
      (by left; rfl) (by left; push_cast; linarith only [a0])
      (by push_cast; linarith only [z]) (by push_cast; linarith only [height])
  exact m.exclude slab5_1_1.1 slab5_1_1.2 last
    (by right; linarith only [m.ud,l0,m.each m.mem]) (by right; linarith only [l0])
    (by push_cast; linarith only [z]) (by push_cast; linarith only [height])

lemma far (big : 0.45 ≤ 1-v x) : False := by
  have z := m.zd_max
  have u := m.narrow
  have k := m.sizeR
  have h := m.height
  have f := m.ud
  by_cases j : d=1
  · subst d
    exact m.distance (w:=0.076) (c:=0.196) (s:=0.08083) (y:=0.63927)
      (by constructor <;> norm_num) (by norm_num) (by norm_num) big
      (by rw [k,Nat.cast_one]; linarith only [z,f])
      (by push_cast at h ⊢; linarith only [h])
  have l : 2 ≤ d := by have := m.zd; omega
  apply m.distance (w:=0.101) (c:=0.284) (s:=0.11413) (y:=0.67519)
    (by constructor <;> norm_num) (by norm_num) (by norm_num) big
  · rw [k]
    have a : (d:ℝ) ≤ 5 := by exact_mod_cast u
    linarith only [z,mul_le_mul a f m.pd.le (by norm_num)]
  interval_cases d <;> push_cast at h ⊢ <;> linarith only [h]

theorem stop : False := by
  rcases le_total (1-v x) 0.45 with sm|lg
  · have k := m.narrow
    have h := m.zd
    have y := m.zp
    interval_cases d
    · by_cases u : Z ≤ 3
      · exact m.early1_1 rfl y u sm
      by_cases j : Z ≤ 6
      · exact m.early1_4 rfl (by omega) j sm
      by_cases a : Z ≤ 9
      · exact m.early1_7 rfl (by omega) a sm
      exact m.early1_10 rfl (by omega) sm
    · by_cases u : Z ≤ 3
      · exact m.early2_1 rfl y u sm
      by_cases j : Z ≤ 6
      · exact m.early2_4 rfl (by omega) j sm
      exact m.early2_7 rfl (by omega) sm
    · exact m.early3_1 rfl y sm
    · exact m.early4_1 rfl y sm
    exact m.early5_1 rfl y sm
  exact m.far lg

end Rank
end Window

namespace Initiate
open Local617 Window
section
variable (h : Launch.Open N Y C J δ P g D)
include h

lemma high (q : D.total ≤ δ*(Z+Climb.boost δ)) (n : (Y\C).card = Z+d) :
    (d:ℝ)-Climb.boost δ+P ≤ ∑ i ∈ Y\C, (1-g i) := by
  have p := h.book.value
  simp only [mul_zero,sum_const_zero,sub_zero,← mul_sum] at p
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,n,Nat.cast_add,mul_one]
  apply le_of_mul_le_mul_left _ h.pd
  linarith only [p,q]

lemma costly (pal : Palette N r) (rate : (r:ℝ)*δ=1) (ud : δ ≤ 0.00625)
    (n : C.card+d=r) (pd : 1 ≤ d) (size : Y.card=r+Z) (z : 1 ≤ Z)
    (gap : Z*(Z+3) < r) (f : Few N Y r 3) (g' : Few N Y r Z) :
    δ*(Z+Climb.boost δ) < D.total := by
  have m := h.book
  have l : (Y\C).card=Z+d := by
    have := card_sdiff_add_card_eq_card m.sub; omega
  have a : (Z:ℝ)*((Z:ℝ)+3)*δ ≤ 1 := by
    rw [← rate]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast gap.le) h.pd.le
  by_contra! q
  have y : ListData (Y\C) (fun i => 1-g i) (view N C δ) Z d δ P :=
    ⟨pd,z,l,h.pd,ud,a,h.positive,fun _ hi => h.point hi,
      fun _ s => sum_cap pal h.pd rate m.cl n s,
      fun _ s => sum_gap h.pd m.cl n m.sub s f g',high h q l⟩
  obtain ⟨S,x,h⟩ := Window.sort y
  exact h.stop
end

theorem seek [Fintype V] (M : Core N r X a) (rate : (r:ℝ)*δ=1) (pd : 0<δ)
    (ud : δ≤0.00625) (sub : Y⊆X) (size : Y.card=r+Z) (z : 1≤Z) (gap : Z*(Z+3) < r)
    (f : Few N X r 3) (g' : Few N X r Z) :
    ∃ (D : Arcs V (V×V)) (C : Finset V),
      D.Pattern (fromGraph N) Y C (fun _ => δ) δ ∧ D.total=δ*(Z+Climb.boost δ) := by
  obtain ⟨C,J,g,A,D,m⟩ := Desk.obtain_book (fromGraph N)
    (show Positive Y (fun _ => δ) from fun _ _ => pd)
    (show Nonneg Y (fun _ => 0) from fun _ _ => le_rfl) (show δ < 1 by linarith)
    (show (0.49998:ℝ)<1/2 by norm_num)
  have n := M.cl C (m.sub.trans sub)
    (fun i hi j hj ne => (m.cl i hi j hj).resolve_left ne)
  have nr : C.card ≤ r := by omega
  have h : Open N Y C J δ (A/δ) g D := by
    refine ⟨by rwa [mul_div_cancel₀ _ pd.ne'],pd,?_⟩
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr nr) pd.le).trans_eq rate
  have q := costly h M.pal rate ud (Nat.add_sub_of_le nr) (by have := M.hr; omega)
    size z gap (fun S s => f S (s.trans sub)) (fun S s => g' S (s.trans sub))
  have pos : 0 < Climb.boost δ := by unfold Climb.boost; linarith only [ud]
  obtain ⟨E,v,t,-⟩ := (Arcs.Pattern.of_book m).thin (by linarith) (by positivity) q.le
  exact ⟨E,C,v,t⟩


theorem impossible [Fintype V] {K : SimpleGraph V}
    (M : Local617.Core K r X (a+1)) (hr : 160 ≤ r) (ur : r ≤ 1000) : False := by
  have lo := M.lo
  have rp : (160:ℝ) ≤ r := by exact_mod_cast hr
  have pr : (0:ℝ) < r := by linarith
  let δ : ℝ := 1/r
  have pd : 0 < δ := by unfold δ; positivity
  have ld : 0.001 ≤ δ := (le_div_iff₀ pr).mpr (by linarith only [show (r:ℝ)≤1000 by exact_mod_cast ur])
  have ud : δ ≤ 0.00625 := (div_le_iff₀ pr).mpr (by linarith)
  have rate : (r:ℝ)*δ=1 := mul_div_cancel₀ _ pr.ne'
  obtain ⟨h,size,L,en⟩ := initial M rate
  obtain ⟨x,hx,Z,loz,s,mi,gap,_,_,f,g⟩ := M.first (by omega)
  rw [← fromGraph_row K hx] at s
  let z : ℝ := Z*δ
  have pz : δ ≤ z := le_mul_of_one_le_left pd.le (by exact_mod_cast loz)
  have curve : z^2+3*δ*z ≤ δ := by
    have u : (Z:ℝ)*(Z+3:ℝ) ≤ r := by exact_mod_cast gap.le
    unfold z
    linarith only [mul_le_mul_of_nonneg_right u (sq_nonneg δ),congrArg (· * δ) rate]
  have n : (∑ _i ∈ row (fromGraph K) X x, δ) = 1+z := by
    rw [sum_const,nsmul_eq_mul,s,Nat.cast_add,add_mul,rate]
  have min : ∀ i ∈ X, 1+z ≤ load (fromGraph K) X (fun _ => δ) i := by
    intro i hi
    rw [← row_sum,fromGraph_row K hi,sum_const,nsmul_eq_mul,block_card]
    have l := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (mi i hi)) pd.le
    rw [Nat.cast_add,add_mul,rate] at l
    exact l
  obtain ⟨D,C,v,k⟩ := seek M rate pd ud (row_sub _ _ _) s loz gap f g
  exact Climb.launch h ((Initial.density M.pal (by omega) rate).box X) (Sharp.Gap.one _)
    (by omega) ld ud en L size hx n min pz curve v (by unfold z; linarith only [k])

theorem oneSixty (r : ℕ) (hr : 160 ≤ r) (ur : r ≤ 1000) {V : Type} [Fintype V]
    (hn : Fintype.card V = r^2+1) (coloring : Sym2 V → Fin r) :
    ∃ (S : Finset V) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k := by
  change Erdos617.ColoredLists.Witness (fun e => coloring e.val)
  by_contra no
  obtain ⟨K,a,X,M⟩ := get_core (by omega) hn _ no
  cases a with
  | zero => have := M.lo; omega
  | succ a => exact impossible M hr ur

end Initiate

end Launch
end
end Packet617

end Bounty
