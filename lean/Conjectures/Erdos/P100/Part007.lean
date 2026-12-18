import Conjectures.Erdos.P100.Part006

namespace Diameter100.Scales
open scoped Classical Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem separated_scales_from_doubling (F Z : Finset Plane) (u : Circle) (w t : ℕ) (r : ℕ → ℝ)
    (hw : 1000 ≤ w) (hF : F.Nonempty) (hFZ : F ⊆ Z) (hrot : ∀ x ∈ F, AdditivePacking.scale (u:ℂ) x ∈ Z)
    {K : ℝ} (hd : ((Z-Z).card:ℝ) ≤ K*Z.card) (hdeg : K^5 ≤ Real.log w)
    (hsize : K^3*Z.card ≤ w*F.card)
    (hu : 1 / (w : ℝ) ≤ |(u : ℂ).im|) (hr : ∀ i, 0 ≤ r i)
    (hwide : ∀ i < t, (w : ℝ) ^ 6 ≤ r i)
    (hstep : ∀ i, i+1 < t → (64 * (w : ℝ) ^ 57) * r i ≤ r (i+1))
    (hD : ∀ i < t, Dense F w (r i)) (hc : ∀ s, 1 ≤ s → DiskCap F s (w * s))
    (hs : ((F + (F + F)).card : ℝ) ≤ w * F.card) : (t : ℝ) ≤ 12 + 50 * Real.log w := by
  have hw' : (1000 : ℝ) ≤ w := by exact_mod_cast hw
  have hw₂ : (2 : ℝ) ≤ w := by linarith
  let H := w ^ 50
  have heH : (H : ℝ) = (w : ℝ) ^ 50 := Nat.cast_pow _ _
  have hH : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
  obtain ⟨z,hz⟩ := hF
  have h0 : (0:Plane) ∈ Z-Z := by simpa only [sub_self] using Finset.sub_mem_sub (hFZ hz) (hFZ hz)
  have hh := scale_growth F (Z-Z) u H t w r hw₂ hH ⟨z,hz⟩ h0
    hu hr (fun i hi => (one_le_pow₀ (by linarith : 1 ≤ (w : ℝ))).trans (hwide i hi)) (by
      intro i hi
      rw [heH]
      convert hstep i hi using 1
      ring) (by
      intro i hi
      obtain ⟨b, D, hDF, hp, hb⟩ := hD i hi
      obtain ⟨B, v, h⟩ := covered_directions F {0} Z D u b hw₂ (hwide i hi) hDF hp hb
        (by change F ⊆ (0:Finset Plane)+Z; simpa only [zero_add] using hFZ)
        (by change ∀ x ∈ F, _ ∈ (0:Finset Plane)+Z; simpa only [zero_add] using hrot)
        (by simp; linarith) hc
      exact ⟨B, b, v, h⟩) hc hs
  obtain ⟨d,hd',hg⟩ := difference_polynomial F Z ⟨z,hFZ hz⟩ hFZ hd
  apply scale_log_bound d t hw' (hd'.trans hdeg)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨z,hz⟩) : 0 < (F.card : ℝ))
  calc
    _ ≤ (F.card : ℝ) * ((H : ℝ) / (1000 * (w : ℝ) ^ 20)) ^ t := by
      rw [heH]
      gcongr
      exact gain_lower hw'
    _ ≤ _ := hh
    _ ≤ _ := hg (t*(2*H))
    _ ≤ (3+8*(t:ℝ)*(w:ℝ)^50)^d*((w:ℝ)*F.card) := by
      apply mul_le_mul _ hsize _ (by positivity)
      · apply pow_le_pow_left₀ (by positivity)
        push_cast
        rw [heH]
        nlinarith only [mul_nonneg (Nat.cast_nonneg t) (pow_nonneg (Nat.cast_nonneg (α := ℝ) w) 50)]
      · exact (show 0 ≤ ((F+ (0:ℕ) • (Z-Z)).card:ℝ) by positivity).trans
          (by simpa only [Nat.cast_zero,mul_zero,zero_add,one_pow,one_mul] using hg 0)
    _ ≤ _ := by
      have hw2 : (w:ℝ) ≤ (w:ℝ)^2 := by nlinarith only [mul_nonneg (show 0 ≤ (w:ℝ) by positivity) (show 0 ≤ (w:ℝ)-1 by linarith)]
      calc
        _ = (F.card:ℝ)*((w:ℝ)*(3+8*(t:ℝ)*(w:ℝ)^50)^d) := by ring
        _ ≤ _ := by gcongr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_from_doubling (F Z : Finset Plane) (u : Circle) (w : ℕ) (E : Finset ℕ)
    (hw : 1000 ≤ w) (hF : F.Nonempty) (hFZ : F ⊆ Z) (hrot : ∀ x ∈ F, AdditivePacking.scale (u:ℂ) x ∈ Z)
    {K : ℝ} (hd : ((Z-Z).card:ℝ) ≤ K*Z.card) (hdeg : K^5 ≤ Real.log w)
    (hsize : K^3*Z.card ≤ w*F.card)
    (hu : 1 / (w : ℝ) ≤ |(u : ℂ).im|) (hD : ∀ i ∈ E, Dense F w (2 ^ i))
    (hc : ∀ s, 1 ≤ s → DiskCap F s (w * s)) (hs : ((F + (F + F)).card : ℝ) ≤ w * F.card) :
    (E.card : ℝ) ≤ 64 * (2 * Real.log w + 1) * (13 + 50 * Real.log w) := by
  apply dyadic_of_scale_bound F w E hw hD
  intro t r hr hwide hstep hpop
  exact separated_scales_from_doubling F Z u w t r hw hF hFZ hrot hd hdeg hsize hu hr hwide hstep hpop hc hs
end Diameter100.Scales
namespace Diameter100.Scales
open scoped Classical Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mixed_triples (F V Z : Finset Plane) (hF : F ⊆ Z) (hV : V ⊆ Z) (hZ : Z.Nonempty)
    {K : ℝ} (hd : ((Z-Z).card:ℝ) ≤ K*Z.card) :
    ((F+(F+V)).card:ℝ) ≤ K^3*Z.card ∧ ((F+(F-V)).card:ℝ) ≤ K^3*Z.card := by
  have h₁ : F+(F+V) ⊆ 3 • Z - 0 • Z := by
    rw [zero_nsmul,sub_zero,show (3:ℕ) = 2+1 by decide,succ_nsmul,two_nsmul,add_assoc]
    exact Finset.add_subset_add hF (Finset.add_subset_add hF hV)
  have h₂ : F+(F-V) ⊆ 2 • Z - 1 • Z := by
    rw [one_nsmul,two_nsmul]
    intro x hx
    obtain ⟨a,ha,u,hu,rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_sub.mp hu
    rw [← add_sub_assoc]
    exact Finset.sub_mem_sub (Finset.add_mem_add (hF ha) (hF hb)) (hV hc)
  exact ⟨(Nat.cast_le.mpr (Finset.card_le_card h₁)).trans (difference_growth Z hZ hd 3 0),
    (Nat.cast_le.mpr (Finset.card_le_card h₂)).trans (difference_growth Z hZ hd 2 1)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rotated_count_of_cover_or_doubling {A F : Finset Plane} (hA : Maximal A) (hF : F ⊆ A) (hne : F.Nonempty)
    (u : Circle) (hp : 1+(u:ℂ) ≠ 0) (hn : 1-(u:ℂ) ≠ 0) {c : Plane} {s K M L : ℝ}
    (hK : 0 < K) (hM : 0 < M) (hL : 0 < L) (hden : density A ≤ M)
    (hsmall : 2*(2*K^3)*M*L < s) (hpop : s/L ≤ F.card) (hin : ∀ x ∈ F, dist x c ≤ s)
    (hd : let Z := F ∪ F.image (AdditivePacking.scale (u:ℂ)); ((Z-Z).card:ℝ) ≤ K*Z.card)
    (w : ℕ) (hw : 1000 ≤ w) (hmethod : Nonempty (Cover F u w) ∨ K^5 ≤ Real.log w) (hW : 2*K^3 ≤ w) (hWM : 2*M ≤ w)
    (hangle : 2*(2*(2*K^3)*M*L)^2 ≤ w) (E : Finset ℕ) (hE : ∀ i ∈ E, Dense F w (2^i)) :
    (E.card:ℝ) ≤ 64*(2*Real.log w+1)*(13+50*Real.log w) := by
  let V := F.image (AdditivePacking.scale (u:ℂ))
  let Z := F ∪ V
  have hFZ : F ⊆ Z := Finset.subset_union_left
  have hVZ : V ⊆ Z := Finset.subset_union_right
  have hr (x : Plane) (hx : x ∈ F) : AdditivePacking.scale (u:ℂ) x ∈ Z := hVZ (Finset.mem_image_of_mem _ hx)
  have hz : Z.Nonempty := hne.mono hFZ
  have hcard : (Z.card:ℝ) ≤ 2*F.card := by
    exact_mod_cast (Finset.card_union_le F V).trans (show F.card+V.card ≤ 2*F.card by
      have hh : V.card ≤ F.card := Finset.card_image_le
      omega)
  have h₀ : K^3*Z.card ≤ (2*K^3)*F.card := by
    nlinarith only [mul_le_mul_of_nonneg_left hcard (pow_nonneg hK.le 3)]
  obtain ⟨hs,ht⟩ := mixed_triples F V Z hFZ hVZ hz hd
  have ha := AdditivePacking.transverse hA hF hne u hp hn (show 0 < 2*K^3 by positivity) hM hL hden
    hsmall hpop hin (hs.trans h₀) (ht.trans h₀)
  have ht' : 1/(w:ℝ) ≤ |(u:ℂ).im| := by
    apply le_trans _ ha
    have hh := one_div_le_one_div_of_le (by positivity : 0 < 2*(2*(2*K^3)*M*L)^2) hangle
    convert hh using 1
    ring
  have hsize := h₀.trans (mul_le_mul_of_nonneg_right hW (Nat.cast_nonneg _))
  have hb := (mixed_triples F F Z hFZ hFZ hz hd).1.trans hsize
  have hc : ∀ s, 1 ≤ s → DiskCap F s (w*s) := by
    intro a ha b B hB hdisk
    exact (maximal_diskCap hA hF ha b B hB hdisk).trans
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hden (by norm_num : (0:ℝ) ≤ 2)).trans hWM)
      (by linarith))
  rcases hmethod with hcover | hdeg
  · obtain ⟨C⟩ := hcover
    exact dense_exponents F u w E hw hne C ht' hE hc hb
  exact dyadic_from_doubling F Z u w E hw hne hFZ hr hd hdeg hsize ht' hE hc hb
end Diameter100.Scales
namespace Diameter100.Annular
open scoped Classical Pointwise
end Diameter100.Annular
namespace Diameter100.Scales
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_from_geometric_tail {α : Type*} (F : Finset α) (v : α → ℕ) {H : ℝ}
    (hH : 1 ≤ H) (htail : ∀ j : ℕ,
      ((F.filter fun x => H*4^j < (v x:ℝ)).card:ℝ)*8^j ≤ F.card) :
    (∑ x ∈ F, (v x:ℝ)) ≤ 9*H*F.card := by
  classical
  let a := fun j : ℕ => ∑ x ∈ F, min (v x:ℝ) (H*4^j)
  let bad := fun j : ℕ => F.filter fun x => H*4^j < (v x:ℝ)
  have hi (j : ℕ) : a (j+1) ≤ a j + (bad j).card*(H*4^(j+1)) := by
    have h (x : α) (_ : x ∈ F) : min (v x:ℝ) (H*4^(j+1)) ≤
        min (v x:ℝ) (H*4^j) + if H*4^j < (v x:ℝ) then H*4^(j+1) else 0 := by
      split_ifs with hh
      · exact (min_le_right ..).trans (le_add_of_nonneg_left (le_min (Nat.cast_nonneg _) (by positivity)))
      rw [min_eq_left (le_of_not_gt hh),add_zero]
      exact min_le_left ..
    exact (Finset.sum_le_sum h).trans_eq (by
      rw [Finset.sum_add_distrib,← Finset.sum_filter]
      simp [bad,a])
  have hmain (j : ℕ) : a j*2^j+8*H*F.card ≤ 9*H*F.card*2^j := by
    induction j with
    | zero =>
      have h0 : a 0 ≤ F.card*H := (Finset.sum_le_sum (s := F)
        (fun x _ => min_le_right (v x:ℝ) (H*4^0))).trans_eq (by simp)
      simp only [pow_zero,mul_one]
      linarith only [h0]
    | succ j ih =>
      have hbad := htail j
      change ((bad j).card:ℝ)*8^j ≤ F.card at hbad
      have hpow : (4:ℝ)^j*2^j = 8^j := by rw [← mul_pow]; norm_num
      have hstep := mul_le_mul_of_nonneg_right (hi j) (show (0:ℝ) ≤ 2^(j+1) by positivity)
      have hm : (bad j).card*(H*4^(j+1))*2^(j+1) ≤ 8*H*F.card := calc
        _ = (8*H)*((bad j).card*8^j) := by rw [pow_succ,pow_succ,← hpow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hbad (by positivity)
      rw [add_mul] at hstep
      rw [pow_succ (2:ℝ)] at hstep hm ⊢
      nlinarith only [ih,hstep,hm]
  let N := F.sup v
  have hall : (∑ x ∈ F, (v x:ℝ)) = a N := by
    apply Finset.sum_congr rfl
    intro x hx
    apply (min_eq_left ?_).symm
    have hN : v x ≤ 2^N := (Finset.le_sup hx).trans N.lt_two_pow_self.le
    have h4 : v x ≤ 4^N := hN.trans (Nat.pow_le_pow_left (by decide) _)
    exact (show (v x:ℝ) ≤ (4:ℝ)^N by exact_mod_cast h4).trans (le_mul_of_one_le_left (by positivity) hH)
  rw [hall]
  apply le_of_mul_le_mul_right (a := (2:ℝ)^N) _ (by positivity)
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ 8*H*(F.card:ℝ))).trans (hmain N)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def scaleLimit (w : ℕ) : ℝ :=
  64*(2*Real.log w+1)*(13+50*Real.log w)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scaleLimit_pos (w : ℕ) : 1 ≤ scaleLimit w := by
  have h := Real.log_natCast_nonneg w
  unfold scaleLimit
  nlinarith [sq_nonneg (Real.log w)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scaleLimit_grow {w : ℕ} (hw : 4 ≤ w) (i : ℕ) :
    scaleLimit (w*4^i) ≤ scaleLimit w*4^i := by
  have hw' : (4:ℝ) ≤ w := by exact_mod_cast hw
  have hwpos : (0:ℝ) < w := by linarith
  have hlog := Real.log_natCast_nonneg w
  have h4 := Real.log_le_log (by norm_num : (0:ℝ) < 4) hw'
  have hi : (i:ℝ)+1 ≤ (2:ℝ)^i := by exact_mod_cast i.lt_two_pow_self
  have ht : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
  have hu : Real.log (↑(w*4^i):ℝ) ≤ 2^i*Real.log w := by
    push_cast
    rw [Real.log_mul hwpos.ne' (by positivity),Real.log_pow]
    nlinarith only [mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg i),mul_le_mul_of_nonneg_right hi hlog]
  unfold scaleLimit
  calc
    _ ≤ (64*((2:ℝ)^i*(2*Real.log w+1)))*((2:ℝ)^i*(13+50*Real.log w)) := by
      apply mul_le_mul _ _ _ (by positivity)
      · linarith only [hu,ht]
      · linarith only [hu,ht]
      · have hh := Real.log_natCast_nonneg (w*4^i); linarith
    _ = _ := by rw [show (4:ℝ)^i = 2^i*2^i by rw [← mul_pow]; norm_num]; ring
end Diameter100.Scales
namespace Diameter100.Scales
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem transfer_dense_levels (A F : Finset Plane) (cells : Finset (Finset Plane))
    (hA : ∀ S ∈ cells, S ⊆ A)
    (hlam : ∀ S ∈ cells, ∀ T ∈ cells, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (I : Plane → Finset ℕ) {Q : ℝ} (hQ : 0 ≤ Q)
    (hI : ∀ x ∈ F, ∀ i ∈ I x, ∃ S ∈ cells, x ∈ S ∧ (2:ℝ)^i ≤ Q*S.card ∧
      ∃ b : Plane, ∀ y ∈ S, dist y b ≤ (2:ℝ)^i)
    (w : ℕ) (hw : 4 ≤ w) (hpop : Q*A.card ≤ (w:ℝ)^2*F.card)
    (hscale : ∀ v : ℕ, w ≤ v → ∀ E : Finset ℕ, (∀ i ∈ E, Dense F v ((2:ℝ)^i)) →
      (E.card:ℝ) ≤ scaleLimit v) :
    (∑ x ∈ F, ((I x).card:ℝ)) ≤ 9*scaleLimit w*F.card := by
  classical
  apply sum_from_geometric_tail F (fun x => (I x).card) (scaleLimit_pos _)
  intro j
  let v := w*4^j
  have hwv : w ≤ v := Nat.le_mul_of_pos_right w (by positivity)
  have hv : 0 < (v:ℝ) := by exact_mod_cast (show 0 < v by omega)
  let q := Q/(v:ℝ)^2
  let bad := F.filter fun x => ∃ S ∈ cells, x ∈ S ∧ ((F ∩ S).card:ℝ) ≤ q*S.card
  have hb : ((bad.card:ℝ)) ≤ q*A.card := low_ratio A F cells (by dsimp [q]; positivity) hA hlam
  have hc : (F.filter fun x => scaleLimit w*4^j < ((I x).card:ℝ)) ⊆ bad := by
    intro x hx
    obtain ⟨hF,hgt⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_filter.mpr
    refine ⟨hF,?_⟩
    by_contra! he
    apply hgt.not_ge
    apply (hscale v hwv (I x) ?_).trans (scaleLimit_grow hw j)
    intro i hi
    obtain ⟨S,hS,hxS,hsize,b,hdisk⟩ := hI x hF i hi
    refine ⟨b,F ∩ S,Finset.inter_subset_left,?_,fun y hy => hdisk y (Finset.mem_inter.mp hy).2⟩
    apply le_trans _ (he S hS hxS).le
    dsimp only [q]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hsize (by positivity)
  have hvpow : (v:ℝ)^2 = (w:ℝ)^2*(16:ℝ)^j := by
    dsimp [v]
    push_cast
    rw [mul_pow,pow_two (a := (4:ℝ)^j),← mul_pow]
    norm_num
  have hp : q*A.card*(16:ℝ)^j ≤ F.card := by
    apply (le_of_mul_le_mul_right (a := (w:ℝ)^2) _ (by exact_mod_cast (show 0 < w^2 by positivity)))
    calc
      _ = Q*A.card := by dsimp [q]; rw [hvpow]; field_simp
      _ ≤ _ := hpop.trans_eq (mul_comm ..)
  have hn : (8:ℝ)^j ≤ 16^j := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  apply le_trans _ hp
  apply mul_le_mul ((Nat.cast_le.mpr (Finset.card_le_card hc)).trans hb) hn (by positivity)
  dsimp [q]
  positivity
end Diameter100.Scales
namespace Diameter100.Scales
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem peel_cost {α : Type*} (U : Finset α) (cost : α → ℝ) (l : ℕ) {C N : ℝ}
    (hC : 0 ≤ C) (hN : 0 ≤ N) (hmax : ∀ x ∈ U, cost x ≤ N)
    (extract : ∀ Y ⊆ U, l < Y.card → ∃ F ⊆ Y, F.Nonempty ∧ ∑ x ∈ F, cost x ≤ C*F.card) :
    ∑ x ∈ U, cost x ≤ C*U.card+N*l := by
  classical
  suffices h : ∀ n, ∀ Y ⊆ U, Y.card = n → ∑ x ∈ Y, cost x ≤ C*Y.card+N*l from h _ U (Finset.Subset.refl _) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Y hY hcard
    by_cases hn : l < Y.card
    · obtain ⟨F,hF,hne,hle⟩ := extract Y hY hn
      have hf := hne.card_pos
      have split := Finset.card_sdiff_add_card_eq_card hF
      have hsmall := ih (Y \ F).card (by omega) (Y \ F) (Finset.sdiff_subset.trans hY) rfl
      have he : ((Y \ F).card:ℝ)+F.card = Y.card := by exact_mod_cast split
      rw [← Finset.sum_sdiff hF]
      calc
        _ ≤ C*(Y \ F).card+N*l+C*F.card := add_le_add hsmall hle
        _ = _ := by rw [← he]; ring
    apply (Finset.sum_le_sum (fun x hx => hmax x (hY hx))).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    calc
      _ ≤ N*l := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_of_not_gt hn)) hN
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
end Diameter100.Scales
namespace Diameter100.Annular
open scoped Classical Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def retainedLoss (J : ℝ) : ℝ := 8*Direct.angleLoss (256*J^2)^3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def doublingLoss (J : ℝ) : ℝ :=
  let L := retainedLoss J
  let Q := 8*256^2*Direct.angleLoss (256*J^2)^21
  (2*Q+2*256^2*L^5*Q^4)*L
end Diameter100.Annular
namespace Diameter100.Dyadic
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Shift := Fin 2 → Bool
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Address := Fin 2 → ℤ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def offset (g : Shift) (i : ℕ) (j : Fin 2) : ℤ :=
  if g j then (-1:ℤ)^i else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem offset_succ (g : Shift) (i : ℕ) (j : Fin 2) : offset g (i+1) j = -offset g i j := by
  cases h : g j <;> simp [offset,h,pow_succ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def address (g : Shift) (i : ℕ) (x : Plane) : Address :=
  fun j => ⌊x.ofLp j / (2:ℝ)^i - (offset g i j:ℝ)/3⌋
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem parent (g : Shift) (i : ℕ) (x : Plane) (j : Fin 2) :
    address g (i+1) x j = (address g i x j + offset g i j)/2 := by
  unfold address
  have he : x.ofLp j / (2:ℝ)^(i+1) - (offset g (i+1) j:ℝ)/3 =
      ((x.ofLp j / (2:ℝ)^i - (offset g i j:ℝ)/3) + (offset g i j:ℝ))/2 := by
    rw [offset_succ,pow_succ,Int.cast_neg]
    ring
  rw [he,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Int.floor_div_natCast,Int.floor_add_intCast]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ancestors {g : Shift} {i k : ℕ} (hik : i ≤ k) {x y : Plane}
    (h : address g i x = address g i y) : address g k x = address g k y := by
  induction k, hik using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    funext j
    rw [parent,parent,ih]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def center (g : Shift) (i : ℕ) (a : Address) : Plane :=
  WithLp.toLp 2 (fun j => (2:ℝ)^i*((a j:ℝ)+(offset g i j:ℝ)/3+1/2))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem in_disk (g : Shift) (i : ℕ) (x : Plane) :
    dist x (center g i (address g i x)) ≤ (2:ℝ)^i := by
  let s := (2:ℝ)^i
  let b := center g i (address g i x)
  have hs : 0 < s := by dsimp [s]; positivity
  have hcoord (j : Fin 2) : dist (x.ofLp j) (b.ofLp j)^2 ≤ (s/2)^2 := by
    let t := x.ofLp j / s - (offset g i j:ℝ)/3
    have hl := mul_le_mul_of_nonneg_left (Int.floor_le t) hs.le
    have hu := mul_lt_mul_of_pos_left (Int.lt_floor_add_one t) hs
    have he : s*t = x.ofLp j-s*((offset g i j:ℝ)/3) := by dsimp [t]; field_simp
    have he' : b.ofLp j = s*((⌊t⌋:ℝ)+(offset g i j:ℝ)/3+1/2) := rfl
    rw [he] at hl
    rw [mul_add,he] at hu
    have hh : dist (x.ofLp j) (b.ofLp j) ≤ s/2 := by
      rw [he',Real.dist_eq,abs_le]
      constructor <;> linarith only [hl,hu]
    exact pow_le_pow_left₀ dist_nonneg hh 2
  have he := EuclideanSpace.dist_sq_eq x b
  rw [Fin.sum_univ_two] at he
  change dist x b ≤ s
  nlinarith only [he,hcoord 0,hcoord 1,dist_nonneg (x := x) (y := b),hs,sq_nonneg s]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem floor_choice {x y : ℝ} {t : ℤ} (ht : t=1 ∨ t = -1) (h : |x-y| ≤ 1/4) :
    ⌊x⌋=⌊y⌋ ∨ ⌊x-(t:ℝ)/3⌋=⌊y-(t:ℝ)/3⌋ := by
  suffices aux : ∀ a b : ℝ, a ≤ b → b-a ≤ 1/4 →
      ⌊a⌋=⌊b⌋ ∨ ⌊a-(t:ℝ)/3⌋=⌊b-(t:ℝ)/3⌋ by
    have hd := abs_le.mp h
    rcases le_total x y with hxy|hyx
    · exact aux x y hxy (by linarith)
    exact (aux y x hyx (by linarith)).imp Eq.symm Eq.symm
  intro a b hab hba
  by_contra! hn
  let p := ⌊b⌋
  let q := ⌊b-(t:ℝ)/3⌋
  have h₁ : ⌊a⌋+1 ≤ p := by have := Int.floor_mono hab; dsimp [p]; omega
  have h₂ : ⌊a-(t:ℝ)/3⌋+1 ≤ q := by
    have := Int.floor_mono (sub_le_sub_right hab ((t:ℝ)/3)); dsimp [q]; omega
  have hp : a < (p:ℝ) := (Int.lt_floor_add_one a).trans_le (by exact_mod_cast h₁)
  have hq : a-(t:ℝ)/3 < (q:ℝ) := (Int.lt_floor_add_one _).trans_le (by exact_mod_cast h₂)
  have hpb : (p:ℝ) ≤ b := Int.floor_le _
  have hqb : (q:ℝ) ≤ b-(t:ℝ)/3 := Int.floor_le _
  have h₃ : (-1:ℤ) < 3*(p-q)-t := by exact_mod_cast (show (-1:ℝ) < 3*((p:ℝ)-q)-t by linarith)
  have h₄ : 3*(p-q)-t < (1:ℤ) := by exact_mod_cast (show 3*((p:ℝ)-q)-t < (1:ℝ) by linarith)
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem capture (i : ℕ) {x y : Plane} (hd : dist x y ≤ (2:ℝ)^i/4) :
    ∃ g : Shift, address g i x = address g i y := by
  classical
  let s := (2:ℝ)^i
  let t := (-1:ℤ)^i
  have hs : 0 < s := by dsimp [s]; positivity
  have ht : t=1 ∨ t = -1 := by dsimp [t]; rw [neg_one_pow_eq_ite]; split <;> simp
  let g : Shift := fun j => decide (⌊x.ofLp j/s⌋ ≠ ⌊y.ofLp j/s⌋)
  refine ⟨g,funext fun j => ?_⟩
  have hh := (PiLp.dist_apply_le x y j).trans hd
  rw [Real.dist_eq] at hh
  have hdiff : |x.ofLp j/s-y.ofLp j/s| ≤ 1/4 := by
    rw [← sub_div,abs_div,abs_of_pos hs,div_le_iff₀ hs]
    linarith only [hh]
  rcases floor_choice ht hdiff with h|h
  · simp [address,offset,g,s,h]
  by_cases he : ⌊x.ofLp j/s⌋ = ⌊y.ofLp j/s⌋
  · simp [address,offset,g,s,he]
  simpa [address,offset,g,s,t,he] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cell (U : Finset Plane) (g : Shift) (i : ℕ) (b : Address) : Finset Plane :=
  U.filter fun y => address g i y = b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cells (U : Finset Plane) (g : Shift) (i : ℕ) : Finset (Finset Plane) :=
  (U.image (address g i)).image (cell U g i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_cells {U : Finset Plane} {g : Shift} {i : ℕ} {S : Finset Plane} :
    S ∈ cells U g i ↔ ∃ x ∈ U, S = cell U g i (address g i x) := by
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨x,hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nested {U : Finset Plane} {g : Shift} {i k : ℕ} {S T : Finset Plane}
    (hS : S ∈ cells U g i) (hT : T ∈ cells U g k) :
    Disjoint S T ∨ S ⊆ T ∨ T ⊆ S := by
  by_cases h : Disjoint S T
  · exact Or.inl h
  obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨a,_,rfl⟩ := mem_cells.mp hS
  obtain ⟨b,_,rfl⟩ := mem_cells.mp hT
  have he := (Finset.mem_filter.mp hx).2
  have hf := (Finset.mem_filter.mp hy).2
  right
  rcases le_total i k with hik|hki
  · left
    intro z hz
    obtain ⟨hz,he'⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hz,(ancestors hik (he'.trans he.symm)).trans hf⟩
  right
  intro z hz
  obtain ⟨hz,hf'⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hz,(ancestors hki (hf'.trans hf.symm)).trans he⟩
end Diameter100.Dyadic
namespace Diameter100.Dyadic
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem self_cell {U : Finset Plane} {x : Plane} (hx : x ∈ U) (g : Shift) (i : ℕ) :
    x ∈ cell U g i (address g i x) := Finset.mem_filter.mpr ⟨hx,rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cell_sub {U : Finset Plane} {g : Shift} {i : ℕ} {S : Finset Plane} (h : S ∈ cells U g i) : S ⊆ U := by
  obtain ⟨x,_,rfl⟩ := mem_cells.mp h
  exact Finset.filter_subset ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cell_disjoint (U : Finset Plane) (g : Shift) (i : ℕ) :
    (cells U g i : Set (Finset Plane)).PairwiseDisjoint id := by
  intro S hS T hT hne
  apply Finset.disjoint_left.mpr
  intro z hz ht
  obtain ⟨a,_,rfl⟩ := mem_cells.mp hS
  obtain ⟨b,_,rfl⟩ := mem_cells.mp hT
  exact hne (congrArg (cell U g i) ((Finset.mem_filter.mp hz).2.symm.trans (Finset.mem_filter.mp ht).2))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cell_union (U : Finset Plane) (g : Shift) (i : ℕ) : (cells U g i).biUnion id = U := by
  ext x
  constructor
  · intro h
    obtain ⟨S,hS,hx⟩ := Finset.mem_biUnion.mp h
    exact cell_sub hS hx
  intro hx
  exact Finset.mem_biUnion.mpr ⟨_,mem_cells.mpr ⟨x,hx,rfl⟩,self_cell hx g i⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cell_sum (U : Finset Plane) (g : Shift) (i : ℕ) :
    (∑ S ∈ cells U g i, (S.card:ℝ)) = U.card := by
  exact_mod_cast ((Finset.card_biUnion (cell_disjoint U g i)).symm.trans (congrArg Finset.card (cell_union U g i)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def energy (U : Finset Plane) (g : Shift) (i : ℕ) : ℝ :=
  (∑ S ∈ cells U g i, (S.card:ℝ)^2)/(2:ℝ)^i
end Diameter100.Dyadic
namespace Diameter100.Dyadic
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_pair_cost (A : Finset Plane) (g h : Shift) (i : ℕ) (C : ℝ) :
    (∑ p ∈ cells A g i ×ˢ cells A h i,
      C*((p.1.card:ℝ)+p.2.card)*(p.1.card*p.2.card)/((2:ℝ)^i/8)) =
    8*C*A.card*(energy A g i+energy A h i) := by
  let s := (2:ℝ)^i
  have hs : s ≠ 0 := by positivity
  have he (X Y : Finset Plane) :
      C*((X.card:ℝ)+Y.card)*(X.card*Y.card)/(s/8) =
      (8*C/s)*((X.card:ℝ)^2*Y.card+X.card*(Y.card:ℝ)^2) := by ring
  rw [Finset.sum_product]
  change (∑ X ∈ cells A g i, ∑ Y ∈ cells A h i, C*((X.card:ℝ)+Y.card)*((X.card:ℝ)*Y.card)/(s/8)) = _
  simp_rw [he]
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,cell_sum]
  dsimp only [energy,s]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def together (g h : Shift) (i : ℕ) (e : Link) : Prop :=
  address g i e.1.1 = address g i e.2.1 ∧ address h i e.1.2 = address h i e.2.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def inside (p : Finset Plane × Finset Plane) (e : Link) : Prop :=
  e.1 ∈ p.1 ×ˢ p.2 ∧ e.2 ∈ p.1 ×ˢ p.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graph_square_energy : ∃ C : ℝ, 0 < C ∧ ∀ (A : Finset Plane), Separated A →
    ∀ (J : Finset ℕ) (E : Circle → Finset Link), (∀ z, Ready (A ×ˢ A) z (E z)) →
    (∀ z, ∀ e ∈ E z, ∃ i ∈ J, (2:ℝ)^i/8 ≤ span e ∧ span e ≤ (2:ℝ)^i/4) →
    weight E ≤ C*A.card*∑ i ∈ J, ∑ g : Shift, energy A g i := by
  classical
  obtain ⟨C,hC,hcell⟩ := MotionIncidence.cell_weight
  refine ⟨64*C,by positivity,fun A hs J E hE hJ => ?_⟩
  let P := (A ×ˢ A) ×ˢ (A ×ˢ A)
  let EI := fun (i : ℕ) z => (E z).filter fun e => (2:ℝ)^i/8 ≤ span e ∧ span e ≤ (2:ℝ)^i/4
  have hsub (i : ℕ) (z : Circle) : EI i z ⊆ E z := Finset.filter_subset ..
  have he0 := MotionIncidence.weight_cover J P E EI (fun z => (hE z).1.sub)
    (fun i _ z => (hsub i z).trans (hE z).1.sub) (by
      intro z e he
      obtain ⟨i,hi,h⟩ := hJ z e he
      exact ⟨i,hi,Finset.mem_filter.mpr ⟨he,h⟩⟩)
  have hband (i : ℕ) : weight (EI i) ≤ 64*C*A.card*∑ g : Shift, energy A g i := by
    let G := fun (gh : Shift × Shift) z => (EI i z).filter (together gh.1 gh.2 i)
    have hg (gh : Shift × Shift) (z : Circle) : G gh z ⊆ E z := (Finset.filter_subset ..).trans (hsub i z)
    have he1 := MotionIncidence.weight_cover (Finset.univ ×ˢ Finset.univ) P (EI i) G
      (fun z => (hsub i z).trans (hE z).1.sub) (fun gh _ z => (hg gh z).trans (hE z).1.sub) (by
        intro z e he
        obtain ⟨he,_,hr⟩ := Finset.mem_filter.mp he
        obtain ⟨g,hg'⟩ := capture i hr
        have hm := ((hE z).matches hs he).2
        obtain ⟨h,hh⟩ := capture i (show dist e.1.2 e.2.2 ≤ (2:ℝ)^i/4 from hm ▸ hr)
        exact ⟨(g,h),by simp,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he,by assumption,hr⟩,hg',hh⟩⟩)
    have hgr (gh : Shift × Shift) :
        weight (G gh) ≤ 8*C*A.card*(energy A gh.1 i+energy A gh.2 i) := by
      let T := cells A gh.1 i ×ˢ cells A gh.2 i
      let W := fun (p : Finset Plane × Finset Plane) z => (G gh z).filter (inside p)
      have hw (p : Finset Plane × Finset Plane) (z : Circle) : W p z ⊆ E z := (Finset.filter_subset ..).trans (hg gh z)
      have h₂ := MotionIncidence.weight_cover T P (G gh) W (fun z => (hg gh z).trans (hE z).1.sub)
        (fun p _ z => (hw p z).trans (hE z).1.sub) (by
          intro z e he
          have hgood := (Finset.mem_filter.mp he).2
          obtain ⟨ha,hb⟩ := Finset.mem_product.mp ((hE z).1.sub (hg gh z he))
          obtain ⟨ha,ha'⟩ := Finset.mem_product.mp ha
          obtain ⟨hb,hb'⟩ := Finset.mem_product.mp hb
          let X := cell A gh.1 i (address gh.1 i e.1.1)
          let Y := cell A gh.2 i (address gh.2 i e.1.2)
          refine ⟨(X,Y),Finset.mem_product.mpr ⟨mem_cells.mpr ⟨_,ha,rfl⟩,mem_cells.mpr ⟨_,ha',rfl⟩⟩,Finset.mem_filter.mpr ⟨he,?_⟩⟩
          exact ⟨Finset.mem_product.mpr ⟨self_cell ha ..,self_cell ha' ..⟩,Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨hb,hgood.1.symm⟩,Finset.mem_filter.mpr ⟨hb',hgood.2.symm⟩⟩⟩)
      apply h₂.trans
      rw [← sum_pair_cost]
      apply Finset.sum_le_sum
      intro p _
      have hc := hcell A p.1 p.2 (p.1 ×ˢ p.2) (Finset.Subset.refl _) hs ((2:ℝ)^i/8) (by positivity) (W p)
        (fun z => MotionIncidence.ready_subset (hE z) (hw p z)) (by
          intro z e he
          obtain ⟨hg',hxy⟩ := Finset.mem_filter.mp he
          exact ⟨hxy.1,hxy.2,(Finset.mem_filter.mp (Finset.mem_filter.mp hg').1).2.1⟩)
      simpa only [Finset.card_product,Nat.cast_mul] using hc
    apply he1.trans (le_trans (Finset.sum_le_sum (fun gh _ => hgr gh)) ?_)
    have hcount : Fintype.card Shift = 4 := by decide
    rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hcount]
    simp_rw [← Finset.mul_sum]
    ring_nf
    exact le_rfl
  exact he0.trans ((Finset.sum_le_sum fun i _ => hband i).trans_eq (Finset.mul_sum ..).symm)
end Diameter100.Dyadic
namespace Diameter100.Dyadic
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_maximal_cells {α : Type*} (A : Finset α) (C : Finset (Finset α)) (v : α → ℝ) {H : ℝ}
    (hH : 0 ≤ H) (hsub : ∀ S ∈ C, S ⊆ A)
    (hlam : ∀ S ∈ C, ∀ T ∈ C, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (hsupp : ∀ x ∈ A, v x ≠ 0 → ∃ S ∈ C, x ∈ S)
    (hlocal : ∀ U ∈ C, Erdos100Aux.rootMaximal (· ∈ C) U → ∑ x ∈ U, v x ≤ H*U.card) :
    ∑ x ∈ A, v x ≤ H*A.card := by
  classical
  let M := C.filter fun U => Erdos100Aux.rootMaximal (· ∈ C) U
  have hdis : (M : Set (Finset α)).PairwiseDisjoint id := by
    intro S hS T hT hn
    obtain ⟨hS,hm⟩ := Finset.mem_filter.mp hS
    obtain ⟨hT,hk⟩ := Finset.mem_filter.mp hT
    rcases hlam S hS T hT with h|h|h
    · exact h
    · exact (hn (le_antisymm h (hm.2 hT h))).elim
    exact (hn (le_antisymm (hk.2 hS h) h)).elim
  have hU : M.biUnion id ⊆ A := by
    intro x hx
    obtain ⟨S,hS,hx⟩ := Finset.mem_biUnion.mp hx
    exact hsub S (Finset.mem_filter.mp hS).1 hx
  rw [← Finset.sum_subset hU (fun x hx hh => by
    by_contra hn
    obtain ⟨S,hS,hs⟩ := hsupp x hx hn
    obtain ⟨T,hT,hm⟩ := C.exists_le_maximal (Finset.mem_coe.mpr hS)
    exact hh (Finset.mem_biUnion.mpr ⟨T,Finset.mem_filter.mpr ⟨hm.1,hm⟩,hT hs⟩))]
  rw [Finset.sum_biUnion hdis]
  calc
    _ ≤ ∑ U ∈ M, H*U.card := Finset.sum_le_sum fun U hU' => hlocal U (Finset.mem_filter.mp hU').1 (Finset.mem_filter.mp hU').2
    _ = H*(M.biUnion id).card := by rw [Finset.card_biUnion hdis,Nat.cast_sum,Finset.mul_sum]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hU)) hH
end Diameter100.Dyadic
namespace Diameter100.Dyadic
open scoped Classical
end Diameter100.Dyadic
namespace Diameter100.Dyadic
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cell_density {A : Finset Plane} (hmax : Maximal A) (g : Shift) (i : ℕ)
    (S : Finset Plane) (hS : S ∈ cells A g i) : (S.card:ℝ)/(2:ℝ)^i ≤ 2*density A := by
  apply (div_le_iff₀ (by positivity)).mpr
  obtain ⟨x,hx,he⟩ := mem_cells.mp hS
  apply disk_bound hmax (cell_sub hS) (c:=center g i (address g i x)) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  intro y hy
  rw [he] at hy
  change dist y (center g i (address g i x)) ≤ _
  rw [← (Finset.mem_filter.mp hy).2]
  exact in_disk ..
end Diameter100.Dyadic
namespace Diameter100.Laminar
open scoped Classical
variable {α β : Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def inside (P : Finset β) (s : β → Finset α) (U : Finset α) :=
  P.filter fun i => s i ⊆ U
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_inside {P : Finset β} {s : β → Finset α} {U : Finset α} {i : β} :
    i ∈ inside P s U ↔ i ∈ P ∧ s i ⊆ U := Finset.mem_filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def members (P : Finset β) (s : β → Finset α) (x : α) :=
  P.filter fun i => x ∈ s i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_members {P : Finset β} {s : β → Finset α} {x : α} {i : β} :
    i ∈ members P s x ↔ i ∈ P ∧ x ∈ s i := Finset.mem_filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def depth (P : Finset β) (s : β → Finset α) (x : α) : ℕ :=
  (members P s x).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem depth_sum (P : Finset β) (s : β → Finset α) (U : Finset α)
    (hs : ∀ i ∈ P, s i ⊆ U) (f : α → ℝ) :
    ∑ x ∈ U, f x*(depth P s x:ℝ) = ∑ i ∈ P, ∑ x ∈ s i, f x := by
  classical
  have he (x : α) : (depth P s x:ℝ) = ∑ i ∈ P, if x ∈ s i then (1:ℝ) else 0 := (Finset.sum_boole ..).symm
  simp_rw [he,Finset.mul_sum,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_filter]
  congr 1
  ext x
  exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨hs i hi h,h⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem depth_mass (P : Finset β) (s : β → Finset α) (U : Finset α) (hs : ∀ i ∈ P, s i ⊆ U) :
    (∑ x ∈ U, (depth P s x:ℝ)) = ∑ i ∈ P, ((s i).card:ℝ) := by
  simpa using depth_sum P s U hs (fun _ => 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem depth_square (P : Finset β) (s : β → Finset α) (U : Finset α) (hs : ∀ i ∈ P, s i ⊆ U)
    (hlam : ∀ i ∈ P, ∀ j ∈ P, Disjoint (s i) (s j) ∨ s i ⊆ s j ∨ s j ⊆ s i)
    {B : ℝ} (hB : ∀ i ∈ P, ∑ j ∈ inside P s (s i), ((s j).card:ℝ) ≤ B*(s i).card) :
    (∑ x ∈ U, (depth P s x:ℝ)^2) ≤ 2*B*(∑ x ∈ U, (depth P s x:ℝ)) := by
  classical
  have he (i : β) : (∑ x ∈ s i, (depth P s x:ℝ)) =
      ∑ j ∈ P, (((s i) ∩ (s j)).card:ℝ) := by
    let s' := fun j => (s i) ∩ (s j)
    have hh (x : α) (hx : x ∈ s i) : depth P s x = depth P s' x := by simp [depth,members,s',hx]
    exact (Finset.sum_congr rfl (fun x hx => by rw [hh x hx])).trans
      (depth_mass P s' (s i) (fun _ _ => Finset.inter_subset_left))
  let z := fun (i j : β) => if s j ⊆ s i then ((s j).card:ℝ) else 0
  have hz (i : β) : (∑ j ∈ P, z i j) = ∑ j ∈ inside P s (s i), ((s j).card:ℝ) := (Finset.sum_filter ..).symm
  have hi (i : β) (hi : i ∈ P) (j : β) (hj : j ∈ P) :
      (((s i) ∩ (s j)).card:ℝ) ≤ z i j+z j i := by
    dsimp [z]
    rcases hlam i hi j hj with h|h|h
    · rw [Finset.disjoint_iff_inter_eq_empty.mp h,Finset.card_empty,Nat.cast_zero]
      positivity
    · rw [Finset.inter_eq_left.mpr h,ite_eq_left h]
      exact le_add_of_nonneg_left (by positivity)
    rw [Finset.inter_eq_right.mpr h,ite_eq_left h]
    exact le_add_of_nonneg_right (by positivity)
  have hh : ∑ i ∈ P, ∑ j ∈ P, z i j ≤ B*(∑ i ∈ P, ((s i).card:ℝ)) := by
    simp_rw [hz]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => hB i hi
  calc
    _ = ∑ i ∈ P, ∑ j ∈ P, (((s i) ∩ (s j)).card:ℝ) := by
      simp_rw [sq]; rw [depth_sum P s U hs]; simp_rw [he]
    _ ≤ ∑ i ∈ P, ∑ j ∈ P, (z i j+z j i) := Finset.sum_le_sum fun i hi' => Finset.sum_le_sum fun j hj => hi i hi' j hj
    _ = 2*(∑ i ∈ P, ∑ j ∈ P, z i j) := by simp_rw [Finset.sum_add_distrib]; rw [Finset.sum_comm (f:=fun i j => z j i)]; ring
    _ ≤ _ := by rw [depth_mass P s U hs]; linarith only [hh]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem absorb_truncated_average (U : Finset α) (d : α → ℕ) {B H : ℝ} (hB : 0 ≤ B)
    (hu : (0:ℝ) < U.card) (hm : (∑ x ∈ U, (d x:ℝ)) = B*U.card)
    (h₂ : (∑ x ∈ U, (d x:ℝ)^2) ≤ 2*B*(∑ x ∈ U, (d x:ℝ)))
    (htr : ∀ N : ℕ, (∑ x ∈ U, ((min (d x) N:ℕ):ℝ)) ≤ H*U.card+(N:ℝ)*U.card/16) :
    B ≤ 4*H+1 := by
  let N := ⌈4*B⌉₊+1
  have hn : (0:ℝ) < N := by exact_mod_cast Nat.succ_pos _
  have hl : 4*B ≤ (N:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ ⌈4*B⌉₊)
  have hh : (N:ℝ) ≤ 4*B+2 := by
    have hh' := Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hB)
    dsimp only [N]; rw [Nat.cast_add,Nat.cast_one]; linarith only [hh']
  have hcut (x : α) : (N:ℝ)*d x ≤ (N:ℝ)*((min (d x) N:ℕ):ℝ)+(d x:ℝ)^2 := by
    rcases le_total (d x) N with h|h
    · rw [min_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)
    rw [min_eq_right h]
    have hh' : (N:ℝ) ≤ d x := by exact_mod_cast h
    nlinarith only [mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg (d x) : (0:ℝ) ≤ d x),
      sq_nonneg (N:ℝ)]
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ U) => hcut x)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hsum
  have ht := htr N
  change (∑ x ∈ U, ((min (d x) N:ℕ):ℝ)) ≤ H*U.card+N*U.card/16 at ht
  have hstep := hsum.trans (add_le_add (mul_le_mul_of_nonneg_left ht hn.le) h₂)
  rw [hm] at hstep
  by_contra! hbad
  have hbad' : H+N/16 < B/2 := by linarith only [hbad,hh]
  have hmain := mul_lt_mul_of_pos_right hbad' hu
  have herr := mul_le_mul_of_nonneg_right hl (mul_nonneg hB hu.le)
  nlinarith only [mul_lt_mul_of_pos_left hmain hn,herr,hstep]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem absorb_depth (P : Finset β) (s : β → Finset α) (A : Finset α) (hs : ∀ i ∈ P, s i ⊆ A)
    (hlam : ∀ i ∈ P, ∀ j ∈ P, Disjoint (s i) (s j) ∨ s i ⊆ s j ∨ s j ⊆ s i)
    {H : ℝ} (hH : 0 ≤ H)
    (htr : ∀ i ∈ P, ∀ N : ℕ, (∑ x ∈ s i, ((min (depth (inside P s (s i)) s x) N:ℕ):ℝ)) ≤
      H*(s i).card+(N:ℝ)*(s i).card/16) :
    (∑ i ∈ P, ((s i).card:ℝ)) ≤ (4*H+1)*A.card := by
  classical
  by_cases hp : P.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp hp]
    positivity
  let v := fun i => (∑ j ∈ inside P s (s i), ((s j).card:ℝ))/(s i).card
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image P v hp
  let B := v i
  have hb (j : β) (hj : j ∈ P) : ∑ k ∈ inside P s (s j), ((s k).card:ℝ) ≤ B*(s j).card := by
    by_cases hz : (s j).card = 0
    · rw [hz,Nat.cast_zero,mul_zero]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro k hk
      have he := Finset.card_le_card (Finset.mem_filter.mp hk).2
      simp [show (s k).card = 0 by omega]
    exact (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hz)).mp (hmax j hj)
  have hbb : B ≤ 4*H+1 := by
    let U := s i
    let T := inside P s U
    have hsub (j : β) (hj : j ∈ T) : s j ⊆ U := (Finset.mem_filter.mp hj).2
    have hmem (j : β) (hj : j ∈ T) : j ∈ P := (Finset.mem_filter.mp hj).1
    by_cases hz : U.card = 0
    · change _/(U.card:ℝ) ≤ _
      simp [hz]; positivity
    have hu : (0:ℝ) < U.card := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hm : (∑ x ∈ U, (depth T s x:ℝ)) = B*U.card := by
      rw [depth_mass T s U hsub]
      exact (div_mul_cancel₀ (∑ j ∈ T, ((s j).card:ℝ)) hu.ne').symm
    have h₂ := depth_square T s U hsub (fun j hj k hk => hlam j (hmem j hj) k (hmem k hk)) (B:=B) (by
      intro j hj
      apply le_trans _ (hb j (hmem j hj))
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
      exact fun k hk => Finset.mem_filter.mpr ⟨hmem k (Finset.mem_filter.mp hk).1,(Finset.mem_filter.mp hk).2⟩)
    have hB : 0 ≤ B := div_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    exact absorb_truncated_average U (Laminar.depth T s) hB hu hm h₂ (htr i hi)
  rw [← depth_mass P s A hs]
  let C := P.image s
  apply Dyadic.sum_maximal_cells A C _ (by positivity)
  · intro S hS
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hS
    exact hs j hj
  · intro S hS T hT
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hT
    exact hlam j hj k hk
  · intro x _ hn
    have hh : 0 < depth P s x := Nat.pos_of_ne_zero (fun hz => hn (by simp [hz]))
    obtain ⟨j,hj⟩ := Finset.card_pos.mp hh
    obtain ⟨hj,hx⟩ := Finset.mem_filter.mp hj
    exact ⟨s j,Finset.mem_image_of_mem _ hj,hx⟩
  intro U hU hm
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hU
  have he (x : α) (hx : x ∈ s j) : depth P s x = depth (inside P s (s j)) s x := by
    apply congrArg Finset.card
    ext k
    simp only [mem_members,mem_inside]
    constructor
    · rintro ⟨hk,hx'⟩
      refine ⟨⟨hk,?_⟩,hx'⟩
      rcases hlam k hk j hj with hh|hh|hh
      · exact (Finset.disjoint_left.mp hh hx' hx).elim
      · exact hh
      exact hm.2 (Finset.mem_image_of_mem _ hk) hh
    tauto
  calc
    _ = ∑ x ∈ s j, (depth (inside P s (s j)) s x:ℝ) := Finset.sum_congr rfl fun x hx => by rw [he x hx]
    _ = _ := depth_mass _ _ _ fun k hk => (Finset.mem_filter.mp hk).2
    _ ≤ _ := (hb j hj).trans (mul_le_mul_of_nonneg_right hbb (Nat.cast_nonneg _))
end Diameter100.Laminar
namespace Diameter100.Dyadic
open scoped Classical
end Diameter100.Dyadic
namespace Diameter100.Dyadic
open scoped Classical
end Diameter100.Dyadic
namespace Diameter100.Dyadic
open scoped Classical
end Diameter100.Dyadic
namespace Diameter100.Dyadic
open scoped Classical
end Diameter100.Dyadic
namespace Diameter100.Dyadic
open scoped Classical
end Diameter100.Dyadic
namespace Diameter100.Dyadic
open scoped Classical
end Diameter100.Dyadic
namespace Diameter100.Dyadic
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ancestor (g : Shift) (i : ℕ) : ℕ → Address → Address
  | 0, a => a
  | d+1, a => fun j => (ancestor g i d a j+offset g (i+d) j)/2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ancestor_address (g : Shift) (i d : ℕ) (x : Plane) :
    ancestor g i d (address g i x) = address g (i+d) x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    funext j
    change (ancestor g i d (address g i x) j+offset g (i+d) j)/2 = address g ((i+d)+1) x j
    rw [parent,ih]
end Diameter100.Dyadic
namespace Diameter100.Scales
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def missingFrac {α ι : Type*} [DecidableEq ι] (A F : Finset α)
    (coarse fine : α → ι) (i : ι) : ℝ :=
  ((A.filter fun x => coarse x = i ∧ fine x ∉ F.image fine).card:ℝ) / cellPop A coarse i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem missingFrac_sum {α ι : Type*} [DecidableEq ι] (A F : Finset α) (hF : F ⊆ A)
    (coarse fine : α → ι) (p : ι → ι) (hp : ∀ x ∈ A, p (fine x) = coarse x) :
    ∑ x ∈ F, missingFrac A F coarse fine (coarse x) =
      (occupiedOfMap A F hF coarse).missing (occupiedOfMap A F hF fine) p := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (fun x (hx : x ∈ F) => Finset.mem_image_of_mem coarse hx)]
  apply Finset.sum_congr rfl
  intro i hi
  have hrow : (∑ x ∈ F.filter (fun x => coarse x = i), missingFrac A F coarse fine (coarse x)) =
      cellPop F coarse i*missingFrac A F coarse fine i := by
    calc
      _ = ∑ x ∈ F.filter (fun x => coarse x = i), missingFrac A F coarse fine i :=
        Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; rfl
  rw [hrow]
  let Y := A.filter fun x => coarse x = i
  let good := (F.image fine).filter fun j => p j = i
  have he : A.filter (fun x => fine x ∈ good) = Y.filter (fun x => fine x ∈ F.image fine) := by
    ext x
    simp only [good,Y,Finset.mem_filter]
    constructor
    · rintro ⟨hx,hf,he⟩
      exact ⟨⟨hx,(hp x hx).symm.trans he⟩,hf⟩
    rintro ⟨⟨hx,he⟩,hf⟩
    exact ⟨hx,hf,(hp x hx).trans he⟩
  have hpop : (∑ j ∈ good, cellPop A fine j) = ((Y.filter (fun x => fine x ∈ F.image fine)).card:ℝ) := by
    unfold cellPop
    exact_mod_cast (Finset.sum_card_fiberwise_eq_card_filter A good fine).trans (congrArg Finset.card he)
  have hb : A.filter (fun x => coarse x = i ∧ fine x ∉ F.image fine) =
      Y.filter (fun x => fine x ∉ F.image fine) := by ext x; simp [Y,and_assoc]
  have hsplit := Finset.card_filter_add_card_filter_not (s:=Y) (fun x => fine x ∈ F.image fine)
  obtain ⟨x,hx,hx'⟩ := Finset.mem_image.mp hi
  have hy : (0:ℝ) < Y.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hF hx,hx'⟩⟩)
  change cellPop F coarse i * (((A.filter _).card:ℝ)/(Y.card:ℝ)) =
      cellPop F coarse i - (cellPop F coarse i / (Y.card:ℝ)) * (∑ j ∈ good, cellPop A fine j)
  rw [hb,hpop]
  have hsplit' : ((Y.filter (fun x => fine x ∈ F.image fine)).card:ℝ)+
      ((Y.filter (fun x => fine x ∉ F.image fine)).card:ℝ) = Y.card := by exact_mod_cast hsplit
  field_simp
  nlinarith only [congrArg (fun z : ℝ => cellPop F coarse i*z) hsplit']
end Diameter100.Scales
namespace Diameter100.Dyadic
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem missing_descendants (A F : Finset Plane) (hF : F ⊆ A) (hne : F.Nonempty) (g : Shift) (b N : ℕ) :
    (∑ x ∈ F, ∑ j ∈ Finset.range N, Scales.missingFrac A F
      (address g (N+b-j)) (address g (N-j)) (address g (N+b-j) x)) ≤
        (b:ℝ)*F.card*Real.log (A.card/(F.card:ℝ)) := by
  let k := fun n => address g (N+b-n)
  let p := fun n => ancestor g (N-n) b
  have hp (n : ℕ) (hn : n < N) (x : Plane) (_ : x ∈ A) : p n (k (n+b) x) = k n x := by
    dsimp only [p,k]
    rw [show N+b-(n+b) = N-n by omega,ancestor_address,show N-n+b = N+b-n by omega]
  have hh := Scales.entropy_of_nested_maps A F hF hne k b N p hp
  apply le_trans _ (((div_le_iff₀ (Nat.cast_pos.mpr hne.card_pos)).mp hh).trans_eq (by ring))
  rw [Finset.sum_comm]
  have he (j : ℕ) (hj : j ∈ Finset.range N) :
      (∑ x ∈ F, Scales.missingFrac A F (address g (N+b-j)) (address g (N-j)) (address g (N+b-j) x)) =
      (Scales.occupiedOfMap A F hF (k j)).missing (Scales.occupiedOfMap A F hF (k (j+b))) (p j) := by
    have ht := Scales.missingFrac_sum A F hF (k j) (k (j+b)) (p j) (hp j (Finset.mem_range.mp hj))
    dsimp only [k] at ht ⊢
    simpa only [show N+b-(j+b) = N-j by omega] using ht
  exact le_of_eq (Finset.sum_congr rfl he)
end Diameter100.Dyadic
namespace Diameter100.Scales
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem density_and_cost {α : Type*} [DecidableEq α] (A F : Finset α) (hF : F ⊆ A) (hne : F.Nonempty)
    (cells : Finset (Finset α)) (hA : ∀ S ∈ cells, S ⊆ A)
    (hlam : ∀ S ∈ cells, ∀ T ∈ cells, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (v : α → ℝ) {H : ℝ} (hH : 0 ≤ H) (hv : ∀ x ∈ F, 0 ≤ v x)
    (hs : ∑ x ∈ F, v x ≤ H*F.card) :
    ∃ x ∈ F, v x ≤ 2*H ∧
      ∀ S ∈ cells, x ∈ S → (F.card:ℝ)/(4*A.card)*S.card < (F ∩ S).card := by
  classical
  let q := (F.card:ℝ)/(4*A.card)
  let B := F.filter fun x => ∃ S ∈ cells, x ∈ S ∧ ((F ∩ S).card:ℝ) ≤ q*S.card
  let G := F \ B
  have hb : (B.card:ℝ) ≤ q*A.card := low_ratio A F cells (by dsimp only [q]; positivity) hA hlam
  have ha : (0:ℝ) < A.card := Nat.cast_pos.mpr (hne.mono hF).card_pos
  have he : q*A.card = F.card/4 := by dsimp only [q]; field_simp
  have hh : (G.card:ℝ)+B.card = F.card := by exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (s:=F) _)
  rw [he] at hb
  have hf : (0:ℝ) < F.card := Nat.cast_pos.mpr hne.card_pos
  have hg : (0:ℝ) < G.card := by linarith only [hh,hb,hf]
  have hgf : G ⊆ F := Finset.sdiff_subset
  obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image G v (Finset.card_pos.mp (by exact_mod_cast hg))
  have hsum := (Finset.sum_le_sum (fun y (hy : y ∈ G) => hmin y hy)).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg hgf (fun y hy _ => hv y hy)).trans hs)
  rw [Finset.sum_const,nsmul_eq_mul] at hsum
  refine ⟨x,hgf hx,?_,?_⟩
  · apply le_of_mul_le_mul_left (a:=(G.card:ℝ)) _ hg
    have := mul_le_mul_of_nonneg_left (show (F.card:ℝ) ≤ 2*G.card by linarith only [hh,hb]) hH
    linarith only [this,hsum]
  intro S hS hxS
  by_contra! hh'
  exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hgf hx,S,hS,hxS,hh'⟩)
end Diameter100.Scales
namespace Diameter100.Dyadic
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem entropy_point (A F : Finset Plane) (hF : F ⊆ A) (hne : F.Nonempty) (g : Shift) (b N : ℕ) :
    ∃ x ∈ F,
      (∑ j ∈ Finset.range N, Scales.missingFrac A F (address g (N+b-j)) (address g (N-j))
          (address g (N+b-j) x)) ≤ 2*b*Real.log (A.card/(F.card:ℝ)) ∧
      ∀ i ≤ N+b, ∀ S ∈ cells A g i, x ∈ S →
        (F.card:ℝ)/(4*A.card)*S.card < (F ∩ S).card := by
  classical
  let C := (Finset.range (N+b+1)).biUnion (cells A g)
  have hC (S : Finset Plane) (hS : S ∈ C) : S ⊆ A := by
    obtain ⟨_,_,hs⟩ := Finset.mem_biUnion.mp hS
    exact cell_sub hs
  have hnest (S : Finset Plane) (hS : S ∈ C) (T : Finset Plane) (hT : T ∈ C) :
      Disjoint S T ∨ S ⊆ T ∨ T ⊆ S := by
    obtain ⟨_,_,hs⟩ := Finset.mem_biUnion.mp hS
    obtain ⟨_,_,ht⟩ := Finset.mem_biUnion.mp hT
    exact nested hs ht
  have hf : (0:ℝ) < F.card := Nat.cast_pos.mpr hne.card_pos
  have hlog := Real.log_nonneg ((one_le_div hf).mpr (Nat.cast_le.mpr (Finset.card_le_card hF)))
  let v := fun x => ∑ j ∈ Finset.range N, Scales.missingFrac A F (address g (N+b-j)) (address g (N-j))
      (address g (N+b-j) x)
  have hsum : ∑ x ∈ F, v x ≤ ((b:ℝ)*Real.log (A.card/(F.card:ℝ)))*F.card :=
    (missing_descendants A F hF hne g b N).trans_eq (by ring)
  obtain ⟨x,hx,hv,hd⟩ := Scales.density_and_cost A F hF hne C hC hnest v (by positivity) (by
    intro x _
    exact Finset.sum_nonneg (fun j _ => by dsimp [Scales.missingFrac,Scales.cellPop]; positivity)) hsum
  refine ⟨x,hx,hv.trans_eq (by ring),fun i hi S hS hxS => ?_⟩
  exact hd S (Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (by omega),hS⟩) hxS
end Diameter100.Dyadic
namespace Diameter100.Directions
open scoped Classical
end Diameter100.Directions
namespace Diameter100.Directions
open scoped Classical ComplexConjugate
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def liftZ {d : ℕ} (z : Fin d → ℤ) : Fin d → ℝ := fun i => z i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def shortVectors {d : ℕ} (T : (Fin d → ℝ) →ₗ[ℝ] ℂ) (N : Fin d → ℕ) (r : ℝ) :
    Set (Fin d → ℝ) := liftZ '' {z | z ∈ Scales.box N 4 ∧ ‖T (liftZ z)‖ ≤ r}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def shortSpan {d : ℕ} (T : (Fin d → ℝ) →ₗ[ℝ] ℂ) (N : Fin d → ℕ) (r : ℝ) :=
  Submodule.span ℝ (shortVectors T N r)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shortSpan_mono {d : ℕ} (T : (Fin d → ℝ) →ₗ[ℝ] ℂ) (N : Fin d → ℕ) :
    Monotone (shortSpan T N) := by
  intro r s hrs
  apply Submodule.span_mono
  rintro _ ⟨z,⟨hz,h⟩,rfl⟩
  exact ⟨z,⟨hz,h.trans hrs⟩,rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shortSpan_rank {d : ℕ} (U : Submodule ℝ (Fin d → ℝ)) : Module.finrank ℝ U ≤ d := by
  simpa using Submodule.finrank_le U
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rank_changes {d : ℕ} (V : ℕ → Submodule ℝ (Fin d → ℝ)) (hV : Monotone V)
    (b n : ℕ) : ((Finset.range n).filter (fun i => V i ≠ V (i+b))).card ≤ b*d := by
  classical
  let D := fun i => (Module.finrank ℝ (V i):ℝ)
  let e := fun i => if V i ≠ V (i+b) then (1:ℝ) else 0
  have hh := Scales.entropy_telescope D e b n (lo:=0) (hi:=(d:ℝ))
    (fun _ => Nat.cast_nonneg _) (fun i => Nat.cast_le.mpr (shortSpan_rank (V i))) (by
      intro i _
      have h := hV (Nat.le_add_right i b)
      by_cases hn : V i = V (i+b)
      · rw [show e i = 0 by simp [e,hn]]
        change 0 ≤ (Module.finrank ℝ (V (i+b)):ℝ) - Module.finrank ℝ (V i)
        rw [hn,sub_self]
      rw [show e i = 1 by simp [e,hn]]
      have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne h hn)
      change 1 ≤ (Module.finrank ℝ (V (i+b)):ℝ) - Module.finrank ℝ (V i)
      have h₁ : (Module.finrank ℝ (V i):ℝ)+1 ≤ Module.finrank ℝ (V (i+b)) := by exact_mod_cast hlt
      linarith only [h₁])
  have he : (∑ i ∈ Finset.range n, e i) = (((Finset.range n).filter (fun i => V i ≠ V (i+b))).card:ℝ) := Finset.sum_boole ..
  rw [he,sub_zero] at hh
  exact_mod_cast hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem round_short {d : ℕ} (T : (Fin d → ℝ) →ₗ[ℝ] ℂ) (N : Fin d → ℕ) {δ : ℝ}
    (hδ : 0 ≤ δ) {x : Fin d → ℝ} (hx : x ∈ shortSpan T N δ)
    (hbox : ∀ j, |x j| ≤ 4*(N j:ℝ)) :
    ∃ z ∈ Scales.box N (4+2*d), ‖T (liftZ z)-T x‖ ≤ d*δ/2 := by
  classical
  obtain ⟨c,hcard,hsub,hx'⟩ := Submodule.mem_span_set_iff_exists_finsupp_le_finrank.mp hx
  let S := c.support
  have hd : S.card ≤ d := hcard.trans (shortSpan_rank _)
  have hmem (v : Fin d → ℝ) (hv : v ∈ S) : ∃ z : Fin d → ℤ,
      (z ∈ Scales.box N 4 ∧ ‖T (liftZ z)‖ ≤ δ) ∧ liftZ z = v := hsub hv
  let p := fun (v : Fin d → ℝ) j => round (v j)
  have hcast (v : Fin d → ℝ) (hv : v ∈ S) : liftZ (p v) = v := by
    obtain ⟨z,_,rfl⟩ := hmem v hv
    funext i
    simp [liftZ,p]
  let z : Fin d → ℤ := ∑ v ∈ S, round (c v) • p v
  let t := fun v => (round (c v):ℝ)-c v
  have ht (v) : |t v| ≤ 1/2 := by dsimp only [t]; rw [abs_sub_comm]; exact abs_sub_round (c v)
  have hreal : liftZ z = ∑ v ∈ S, (round (c v):ℝ) • v := by
    funext i
    change (z i:ℝ) = _
    rw [show z i = ∑ v ∈ S, round (c v)*(p v i) by simp [z,Finset.sum_apply],Int.cast_sum,Finset.sum_apply]
    exact Finset.sum_congr rfl fun v hv => by rw [Int.cast_mul,Pi.smul_apply,smul_eq_mul,← (congrFun (hcast v hv) i)]; rfl
  have hsum : liftZ z-x = ∑ v ∈ S, t v • v := by
    rw [hreal,← hx']
    change _ - (∑ v ∈ S, c v • v) = _
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => (sub_smul ..).symm
  have hcoord (v : Fin d → ℝ) (hv : v ∈ S) (j : Fin d) : |v j| ≤ 4*(N j:ℝ) := by
    obtain ⟨p,⟨hp,_⟩,rfl⟩ := hmem v hv
    change |(p j:ℝ)| ≤ _
    exact_mod_cast Scales.mem_box.mp hp j
  refine ⟨z,Scales.mem_box.mpr (fun j => ?_),?_⟩
  · have he := congrFun hsum j
    simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
    have hh : |liftZ z j - x j| ≤ S.card*(2*(N j:ℝ)) := by
      rw [he]
      apply (Finset.abs_sum_le_sum_abs ..).trans
      calc
        _ ≤ ∑ v ∈ S, (1/2:ℝ)*(4*(N j:ℝ)) := Finset.sum_le_sum fun v hv => by
          rw [abs_mul]; exact mul_le_mul (ht v) (hcoord v hv j) (abs_nonneg _) (by norm_num)
        _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring
    have hle := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd : (S.card:ℝ) ≤ d) (by positivity : 0 ≤ 2*(N j:ℝ))
    have hh' : |(z j:ℝ)| ≤ ((4+2*d:ℕ):ℝ)*(N j:ℝ) := by
      have ha := abs_add_le (liftZ z j-x j) (x j)
      rw [sub_add_cancel] at ha
      change |(z j:ℝ)| ≤ _ at ha
      push_cast
      linarith only [ha,hh,hbox j,hle]
    exact_mod_cast hh'
  rw [← map_sub,hsum,map_sum]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _v ∈ S, (1/2:ℝ)*δ := Finset.sum_le_sum fun v hv => by
      obtain ⟨p,⟨_,hp⟩,he⟩ := hmem v hv
      rw [map_smul,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (ht v) (he ▸ hp) (norm_nonneg _) (by norm_num)
    _ = S.card*δ/2 := by simp [nsmul_eq_mul]; ring
    _ ≤ _ := by gcongr
end Diameter100.Directions
namespace Diameter100.Directions
open scoped Classical ComplexConjugate
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def area (z w : ℂ) : ℝ := |(z*conj w).im|
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem area_le (z w : ℂ) : area z w ≤ ‖z‖*‖w‖ := by
  simpa [area,norm_mul] using Complex.abs_im_le_norm (z*conj w)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem area_sub_error (z w v : ℂ) : area z v ≤ area z w+‖z‖*‖v-w‖ := by
  have he : z*conj v = z*conj w + z*conj (v-w) := by rw [map_sub]; ring
  change |(z*conj v).im| ≤ _
  rw [he,Complex.add_im]
  exact (abs_add_le ..).trans (add_le_add (le_refl _) (area_le z (v-w)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem doubled_area {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    dist (doubled z) (doubled w)*‖z‖*‖w‖ = 2*area z w := by
  have he : ((doubled z:ℂ)-(doubled w:ℂ))*conj z*conj w = z*conj w-w*conj z := by
    calc
      _ = (doubled z:ℂ)*conj z*conj w-(doubled w:ℂ)*conj w*conj z := by ring
      _ = _ := by rw [doubled_mul hz,doubled_mul hw]
  have hI : z*conj w-w*conj z = ((2*(z*conj w).im:ℝ):ℂ)*Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
  simpa only [circle_dist,norm_mul,Complex.norm_conj,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_mul,show |(2:ℝ)|=2 by norm_num,area] using congrArg norm (he.trans hI)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem doubled_perturb {z w : ℂ} (hw : w ≠ 0) :
    dist (doubled z) (doubled w)*‖z‖ ≤ 2*‖z-w‖ := by
  by_cases hz : z = 0
  · subst z; simp
  have he : ((doubled z:ℂ)-(doubled w:ℂ))*conj z =
      (z-w)+(doubled w:ℂ)*conj (w-z) := by
    rw [map_sub,sub_mul,mul_sub,doubled_mul hz,doubled_mul hw]; ring
  have h := norm_add_le (z-w) ((doubled w:ℂ)*conj (w-z))
  rw [← he,norm_mul,Complex.norm_conj,norm_mul,Circle.norm_coe,one_mul,Complex.norm_conj,norm_sub_rev w z] at h
  simpa only [circle_dist,two_mul] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem doubled_smul {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ≠ 0) : doubled (a • z) = doubled z := by
  apply phase_eq
  · simp [Complex.real_smul,ha.ne',hz]
  rw [Complex.real_smul,map_mul,Complex.conj_ofReal,mul_left_comm,doubled_mul hz]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem stable_phase {d W : ℕ} (T : (Fin d → ℝ) →ₗ[ℝ] ℂ) (N : Fin d → ℕ)
    {r : ℝ} (hr : 0 < r) (hW : 2048 ≤ W) (hd : 4+2*d ≤ W)
    (z₀ : Fin d → ℤ) (h₀ : z₀ ∈ Scales.box N 4) (hlong : r/16 ≤ ‖T (liftZ z₀)‖)
    (hspan : liftZ z₀ ∈ shortSpan T N (3*r/(W:ℝ)^3))
    (z : Fin d → ℤ) (hz : r/16 ≤ ‖T (liftZ z)‖)
    (hflat : ∀ p ∈ Scales.box N W, ‖T (liftZ p)‖ ≤ 3*r →
      area (T (liftZ z)) (T (liftZ p)) ≤ r^2/(W:ℝ)^3) :
    dist (doubled (T (liftZ z))) (doubled (T (liftZ z₀))) ≤ 1/(W:ℝ) := by
  let v := T (liftZ z)
  let u := T (liftZ z₀)
  have hw : (2048:ℝ) ≤ W := by exact_mod_cast hW
  have hd' : (d:ℝ) ≤ W := by exact_mod_cast (show d ≤ W by omega)
  have hu : 0 < ‖u‖ := (by linarith only [hr] : 0 < r/16).trans_le hlong
  have hv : 0 < ‖v‖ := (by linarith only [hr] : 0 < r/16).trans_le hz
  let a := r/(32*‖u‖)
  have ha : 0 < a := by dsimp only [a]; positivity
  have ha' : a ≤ 1 := (div_le_one (by positivity)).mpr (by change r ≤ 32*‖T (liftZ z₀)‖; linarith only [hlong,hr])
  have hnorm : ‖a • u‖ = r/32 := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]; dsimp only [a]; field_simp
  have hbox (j : Fin d) : |(a • liftZ z₀) j| ≤ 4*(N j:ℝ) := by
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos ha]
    have h : |liftZ z₀ j| ≤ 4*(N j:ℝ) := by dsimp only [liftZ]; exact_mod_cast Scales.mem_box.mp h₀ j
    exact (mul_le_of_le_one_left (abs_nonneg _) ha').trans h
  obtain ⟨p,hp,he⟩ := round_short T N (by positivity) ((shortSpan T N _).smul_mem a hspan) hbox
  rw [map_smul] at he
  change ‖T (liftZ p)-a • u‖ ≤ _ at he
  have hw0 : (0:ℝ) < W := by linarith only [hw]
  have hw2 : (2048:ℝ) ≤ (W:ℝ)^2 := hw.trans (le_self_pow₀ (by linarith) (by decide))
  have he' : ‖T (liftZ p)-a • u‖ ≤ 2*r/(W:ℝ)^2 := by
    apply he.trans
    apply (le_div_iff₀ (by positivity)).mpr
    field_simp
    nlinarith only [hd',hw0]
  have hpn : ‖T (liftZ p)‖ ≤ 3*r := by
    have he'' := he'.trans (div_le_self (by positivity) (by linarith only [hw2]))
    have ht := norm_add_le (T (liftZ p)-a • u) (a • u)
    rw [sub_add_cancel,hnorm] at ht
    linarith
  have hpW : p ∈ Scales.box N W := Scales.mem_box.mpr fun j => (Scales.mem_box.mp hp j).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity))
  have hthin := hflat p hpW hpn
  change area v (T (liftZ p)) ≤ _ at hthin
  have harea := area_sub_error v (T (liftZ p)) (a • u)
  rw [norm_sub_rev] at harea
  have hsum := harea.trans (add_le_add hthin (mul_le_mul_of_nonneg_left he' hv.le))
  have hdist := doubled_area (norm_pos_iff.mp hv) (norm_pos_iff.mp (by rw [hnorm]; positivity))
  rw [doubled_smul ha (norm_pos_iff.mp hu),hnorm] at hdist
  change dist (doubled v) (doubled u) ≤ 1/(W:ℝ)
  have hv' : r ≤ 16*‖v‖ := by change r/16 ≤ ‖v‖ at hz; linarith only [hz]
  have hs : 2*(r^2/(W:ℝ)^3+‖v‖*(2*r/(W:ℝ)^2)) ≤ (1/(W:ℝ))*‖v‖*(r/32) := by
    field_simp
    nlinarith only [hv',mul_le_mul_of_nonneg_right (by nlinarith only [hw,mul_le_mul_of_nonneg_left hw hw0.le] :
        1024+128*(W:ℝ) ≤ (W:ℝ)^2) hv.le]
  exact le_of_mul_le_mul_right (a:=‖v‖*(r/32)) (by
    rw [← mul_assoc,hdist,← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 2)).trans hs) (by positivity)
end Diameter100.Directions
namespace Diameter100.Directions
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def longVectors {d : ℕ} (T : (Fin d → ℝ) →ₗ[ℝ] ℂ) (N : Fin d → ℕ) (r : ℝ) :=
  (Scales.box N 4).filter fun z => r/16 ≤ ‖T (liftZ z)‖ ∧ ‖T (liftZ z)‖ ≤ 3*r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Flat {d : ℕ} (T : (Fin d → ℝ) →ₗ[ℝ] ℂ) (N : Fin d → ℕ) (W : ℕ) (r : ℝ) : Prop :=
  ∀ z ∈ longVectors T N r, ∀ p ∈ Scales.box N W, ‖T (liftZ p)‖ ≤ 3*r →
    area (T (liftZ z)) (T (liftZ p)) ≤ r^2/(W:ℝ)^3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem common_directions {d W : ℕ} (T : (Fin d → ℝ) →ₗ[ℝ] ℂ) (N : Fin d → ℕ)
    (hW : 2048 ≤ W) (hd : 4+2*d ≤ W) (E : Finset ℕ) :
    ∃ D : Finset Circle, D.card ≤ d+1 ∧ ∀ i ∈ E,
      shortSpan T N (3*(2:ℝ)^i) = shortSpan T N (3*(2:ℝ)^i/(W:ℝ)^3) →
      Flat T N W ((2:ℝ)^i) → ∀ z ∈ longVectors T N ((2:ℝ)^i), ∃ a ∈ D,
        dist (doubled (T (liftZ z))) a ≤ 1/(W:ℝ) := by
  classical
  let R := fun i : ℕ => (2:ℝ)^i
  let V := fun i : ℕ => shortSpan T N (3*R i)
  let rank := fun i => Module.finrank ℝ (V i)
  let S := E.filter fun i => (longVectors T N (R i)).Nonempty
  let J := S.image rank
  have hJ : J.card ≤ d+1 := by
    apply (Finset.card_le_card (t:=Finset.range (d+1)) ?_).trans_eq (Finset.card_range _)
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (shortSpan_rank (V i)))
  have hmax (j : ℕ) (hj : j ∈ J) : ∃ k ∈ S, rank k = j ∧ ∀ i ∈ S, rank i = j → i ≤ k := by
    let U := S.filter fun i => rank i = j
    obtain ⟨i,hi,hh⟩ := Finset.mem_image.mp hj
    have hu : U.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,hh⟩⟩
    obtain ⟨hk,hr⟩ := Finset.mem_filter.mp (Finset.max'_mem U hu)
    exact ⟨U.max' hu,hk,hr,fun i hi hr => Finset.le_max' _ i (Finset.mem_filter.mpr ⟨hi,hr⟩)⟩
  have hdir (j : ℕ) (hj : j ∈ J) : ∃ a : Circle, ∀ i ∈ S, rank i = j →
      V i = shortSpan T N (3*R i/(W:ℝ)^3) → Flat T N W (R i) →
      ∀ z ∈ longVectors T N (R i), dist (doubled (T (liftZ z))) a ≤ 1/(W:ℝ) := by
    obtain ⟨k,hk,hkj,hkmax⟩ := hmax j hj
    obtain ⟨z₀,hz₀⟩ := (Finset.mem_filter.mp hk).2
    obtain ⟨hz₀',hl₀,hu₀⟩ := Finset.mem_filter.mp hz₀
    refine ⟨doubled (T (liftZ z₀)),?_⟩
    intro i hi hij hst hflat z hz
    have hr : R i ≤ R k := pow_le_pow_right₀ (by norm_num) (hkmax i hi hij)
    have hv := shortSpan_mono T N (show 3*R i ≤ 3*R k by linarith only [hr])
    have he : V i = V k := Submodule.eq_of_le_of_finrank_le hv (le_of_eq (hkj.trans hij.symm))
    have hm : liftZ z₀ ∈ V k := Submodule.subset_span ⟨z₀,⟨hz₀',hu₀⟩,rfl⟩
    rw [← he,hst] at hm
    exact stable_phase T N (by dsimp only [R]; positivity) hW hd z₀ hz₀' ((by
      linarith only [hr] : R i/16 ≤ R k/16).trans hl₀) hm z (Finset.mem_filter.mp hz).2.1 (hflat z hz)
  choose! a ha using hdir
  refine ⟨J.image a,Finset.card_image_le.trans hJ,?_⟩
  intro i hi hst hflat z hz
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨hi,z,hz⟩
  have hj : rank i ∈ J := Finset.mem_image_of_mem _ hiS
  exact ⟨a (rank i),Finset.mem_image_of_mem _ hj,ha (rank i) hj i hiS rfl hst hflat z hz⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def depthStride (W : ℕ) := 3*(Nat.log 2 W+1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem depthStride_pow (W : ℕ) : (W:ℝ)^3 ≤ (2:ℝ)^depthStride W := by
  have hh : (W:ℝ) ≤ (2:ℝ)^(Nat.log 2 W+1) := by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) W).le
  simpa only [depthStride,Nat.mul_comm 3, pow_mul] using pow_le_pow_left₀ (Nat.cast_nonneg W) hh 3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unstable_card {d W : ℕ} (T : (Fin d → ℝ) →ₗ[ℝ] ℂ) (N : Fin d → ℕ)
    (hW : 1 ≤ W) (E : Finset ℕ) :
    (E.filter (fun i => shortSpan T N (3*(2:ℝ)^i) ≠ shortSpan T N (3*(2:ℝ)^i/(W:ℝ)^3))).card
      ≤ depthStride W*(d+1) := by
  classical
  let b := depthStride W
  let V := fun i : ℕ => shortSpan T N (3*(2:ℝ)^i)
  have hm : Monotone V := fun i j hij => shortSpan_mono T N
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hij) (by norm_num))
  let n := E.sup id+1
  let U := (Finset.range n).filter fun i => V i ≠ V (i+b)
  have hsub : (E.filter (fun i => V i ≠ shortSpan T N (3*(2:ℝ)^i/(W:ℝ)^3))) ⊆
      Finset.range b ∪ U.image (fun j => j+b) := by
    intro i hi
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
    by_cases hh : i < b
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hh)
    apply Finset.mem_union_right
    let j := i-b
    have hj : j+b=i := by dsimp only [j]; omega
    have hlow : V j ≤ shortSpan T N (3*(2:ℝ)^i/(W:ℝ)^3) := by
      apply shortSpan_mono
      apply (le_div_iff₀ (by exact_mod_cast (show 0 < W^3 by positivity))).mpr
      rw [← hj,pow_add,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (depthStride_pow W) (by positivity)) (by norm_num)
    have hhigh : shortSpan T N (3*(2:ℝ)^i/(W:ℝ)^3) ≤ V i :=
      shortSpan_mono T N (div_le_self (by positivity) (one_le_pow₀ (by exact_mod_cast hW)))
    have hdiff : V j ≠ V (j+b) := by
      rw [hj]
      exact fun eq => he (le_antisymm (eq ▸ hlow) hhigh)
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have hi' : i ≤ E.sup id := Finset.le_sup (f:=id) hi
      dsimp only [n,j]; omega),hdiff⟩,hj⟩
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (Finset.range b).card+(U.image (fun j => j+b)).card := Finset.card_union_le ..
    _ ≤ b+b*d := add_le_add (Finset.card_range _).le (Finset.card_image_le.trans (rank_changes V hm b n))
    _ = _ := by dsimp only [b]; ring
end Diameter100.Directions
namespace Diameter100.Directions
open scoped Classical ComplexConjugate Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def detC (u v : ℂ) : ℝ := (u*conj v).im
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem detC_flip (u v : ℂ) : detC u v = -detC v u := by simp [detC,Complex.mul_im]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem area_symm (u v : ℂ) : area u v = area v u := by
  change |detC u v| = |detC v u|
  rw [detC_flip,abs_neg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def latticePoint (u v : ℂ) (p : ℕ × ℕ) : ℂ := p.1 • u+p.2 • v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lattice_area (u v : ℂ) (p q : ℕ × ℕ) :
    area (latticePoint u v p-latticePoint u v q) v = |(p.1:ℝ)-q.1| * area u v := by
  change |detC _ v| = _*|detC u v|
  rw [← abs_mul]
  apply congrArg abs
  simp [detC,latticePoint,nsmul_eq_mul,Complex.mul_im,Complex.mul_re]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lattice_flip (u v : ℂ) (p : ℕ × ℕ) : latticePoint u v p = latticePoint v u p.swap := add_comm ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lattice_gap {u v : ℂ} {p q : ℕ × ℕ} (hn : p ≠ q) {r : ℝ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    area u v ≤ ‖latticePoint u v p-latticePoint u v q‖*r := by
  have h (a b : ℂ) (h : ‖b‖ ≤ r) (i j : ℕ × ℕ) (hne : i.1 ≠ j.1) :
      area a b ≤ ‖latticePoint a b i-latticePoint a b j‖*r := by
    calc
      _ ≤ |(i.1:ℝ)-j.1| * area a b := le_mul_of_one_le_left (abs_nonneg _) (Scales.nat_gap hne)
      _ = _ := (lattice_area a b i j).symm
      _ ≤ _ := (area_le ..).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  by_cases hh : p.1 = q.1
  · rw [area_symm,lattice_flip u v p,lattice_flip u v q]
    exact h v u hu p.swap q.swap fun he => hn (Prod.ext hh he)
  exact h u v hv p q hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def mesh (H : ℕ) (u v : ℂ) : Finset Plane :=
  ((Finset.range H) ×ˢ (Finset.range H)).image (fun p => planeIso (latticePoint u v p))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mesh_card {u v : ℂ} (H : ℕ) {r : ℝ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) (ha : 0 < area u v) :
    (mesh H u v).card = H^2 := by
  have hinj : Function.Injective (fun p => planeIso (latticePoint u v p)) := by
    intro p q he
    by_contra hn
    have hh := lattice_gap hn hu hv
    rw [planeIso.injective he,sub_self,norm_zero,zero_mul] at hh
    exact (not_le_of_gt ha) hh
  simp [mesh,Finset.card_image_of_injective _ hinj,pow_two]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mesh_bounds (H : ℕ) {u v : ℂ} {r : ℝ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    (∀ x ∈ mesh H u v, ‖x‖ ≤ 2*H*r) ∧
    ∀ x ∈ mesh H u v, ∀ y ∈ mesh H u v, x ≠ y → area u v ≤ dist x y*r := by
  constructor
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hp
    have hp' : (p.1:ℝ) ≤ H := Nat.cast_le.mpr (Finset.mem_range.mp hp).le
    have hq' : (p.2:ℝ) ≤ H := Nat.cast_le.mpr (Finset.mem_range.mp hq).le
    rw [planeIso.norm_map]
    apply (norm_add_le ..).trans
    simp only [nsmul_eq_mul,norm_mul,Complex.norm_natCast]
    exact (add_le_add (mul_le_mul hp' hu (norm_nonneg _) (Nat.cast_nonneg _))
      (mul_le_mul hq' hv (norm_nonneg _) (Nat.cast_nonneg _))).trans_eq (by ring)
  intro x hx y hy hn
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hy
  rw [planeIso.dist_map,dist_eq_norm]
  exact lattice_gap (p:=p) (q:=q) (fun h => hn (congrArg (fun a => planeIso (latticePoint u v a)) h)) hu hv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mesh_subset (S : Finset Plane) (H : ℕ) {u v : ℂ} (hu : planeIso u ∈ S) (hv : planeIso v ∈ S)
    (h0 : 0 ∈ S) : mesh H u v ⊆ (2*H) • S := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
  rw [latticePoint,map_add,map_nsmul,map_nsmul,two_mul,add_nsmul]
  exact Finset.add_mem_add
    (Finset.nsmul_subset_nsmul_right h0 (Finset.mem_range.mp ha).le (Finset.nsmul_mem_nsmul hu))
    (Finset.nsmul_subset_nsmul_right h0 (Finset.mem_range.mp hb).le (Finset.nsmul_mem_nsmul hv))
end Diameter100.Directions
namespace Diameter100.Directions
open scoped Classical Pointwise
open Scales
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mesh_gain (F U D G : Finset Plane) (H : ℕ) (b : Plane) {W r : ℝ}
    (hW : 2 ≤ W) (hH : 1 ≤ H) (hscale : 1 ≤ r) (hF : F.Nonempty)
    (hDF : D ⊆ F) (hD : ∀ x ∈ D, dist x b ≤ r) (hpop : r/W^4 ≤ D.card)
    (hU : ∀ a ∈ U, ‖a‖ ≤ r/(8*W^7)) (hcG : G.card = H^2)
    (hGn : ∀ g ∈ G, ‖g‖ ≤ 4*H*r) (hGs : ∀ g ∈ G, ∀ h ∈ G, g ≠ h → r/W^7 ≤ dist g h)
    (hcap : ∀ t, 1 ≤ t → DiskCap F t (W*t)) (hsum : ((F+(F+F)).card:ℝ) ≤ W*F.card) :
    ((H:ℝ)/(1000*W^20))*(F+U).card ≤ ((F+U+G).card:ℝ) := by
  have hw : 0 < W := by linarith
  have hr : 0 < r := by linarith
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast hH
  let e := r/(8*W^7)
  let d := r/(2*W^7)
  let R := 4*(H:ℝ)*r
  let cap := W*(W*(R+e+r))
  have he : 0 < e := by dsimp only [e]; positivity
  have hd : 0 < d := by dsimp only [d]; positivity
  have hR : 0 < R := by dsimp only [R]; positivity
  have hcap' : DiskCap (F+F) (R+e+r) cap :=
    sumset_diskCap hF (by positivity) (hcap _ (by linarith)) hsum
  have he' : e ≤ r := div_le_self hr.le (by
    linarith only [one_le_pow₀ (by linarith : 1 ≤ W) (n:=7)])
  have hbound : cap ≤ W*(W*(6*H*r)) := by
    have hHr : r ≤ (H:ℝ)*r := le_mul_of_one_le_left hr.le hH'
    dsimp only [cap,R]; gcongr; linarith only [he',hHr]
  have hfactor : 4*(r/d)+1 ≤ 9*W^7 := by
    rw [show r/d=2*W^7 by dsimp only [d]; field_simp]
    linarith only [one_le_pow₀ (by linarith : 1 ≤ W) (n:=7)]
  have hc : 0 < (D.card:ℝ) := lt_of_lt_of_le (by positivity) hpop
  let f := (4*(r/d)+1)^2*cap
  have hpack (c : Plane) (S : Finset Plane) (hs : S ⊆ F) (h₁ : ∀ x ∈ S, dist x c ≤ R+e)
      (h₂ : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ dist x y) : (S.card:ℝ) ≤ f/D.card :=
    (le_div_iff₀ hc).mpr (separated_count F S D hr.le hd hs hDF h₁ hD h₂ hcap')
  have hgap : d+2*e ≤ r/W^7 := by dsimp only [d,e]; field_simp; linarith
  have hh := layer F U G hd hU hGn (fun x hx y hy hn => hgap.trans (hGs x hx y hy hn)) hpack
  rw [hcG,Nat.cast_pow] at hh
  have hprod := (le_div_iff₀ hc).mp (show ((F+U).card:ℝ)*(H:ℝ)^2 ≤ (F+U+G).card*f/D.card
    by simpa only [mul_div_assoc] using hh)
  have hbal : ((H:ℝ)/(1000*W^20))*f ≤ (H:ℝ)^2*D.card := by
    calc
      _ ≤ ((H:ℝ)/(1000*W^20))*((9*W^7)^2*(W*(W*(6*H*r)))) := by dsimp only [f]; gcongr
      _ ≤ (H:ℝ)^2*(r/W^4) := by field_simp; nlinarith only [mul_nonneg (sq_nonneg (H:ℝ)) hr.le]
      _ ≤ _ := by gcongr
  apply le_of_mul_le_mul_right (a:=f) _ (by dsimp only [f,cap]; positivity)
  calc
    _ = ((F+U).card:ℝ)*(((H:ℝ)/(1000*W^20))*f) := by ring
    _ ≤ ((F+U).card:ℝ)*((H:ℝ)^2*D.card) := mul_le_mul_of_nonneg_left hbal (Nat.cast_nonneg _)
    _ = ((F+U).card:ℝ)*(H:ℝ)^2*D.card := by ring
    _ ≤ _ := hprod
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem transverse_growth (F S : Finset Plane) (w t : ℕ) (r : ℕ → ℝ)
    (hw : 1000 ≤ w) (hne : F.Nonempty) (h0 : 0 ∈ S) (hr : ∀ j, 0 ≤ r j)
    (hwide : ∀ j < t, 1 ≤ r j)
    (hstep : ∀ j, j+1 < t → 64*(w:ℝ)^57*r j ≤ r (j+1)) (hdense : ∀ j < t, Dense F w (r j))
    (hdir : ∀ j < t, ∃ u v : ℂ, planeIso u ∈ S ∧ planeIso v ∈ S ∧ ‖u‖ ≤ 3*r j ∧ ‖v‖ ≤ 3*r j ∧
      (r j)^2/(w:ℝ)^3 < area u v)
    (hc : ∀ s, 1 ≤ s → DiskCap F s (w*s)) (hs : ((F+(F+F)).card:ℝ) ≤ w*F.card) :
    (F.card:ℝ)*((w:ℝ)^28)^t ≤ ((F+(t*(2*w^50)) • S).card:ℝ) := by
  classical
  have hw' : (1000:ℝ) ≤ w := by exact_mod_cast hw
  have hw0 : (0:ℝ) < w := by linarith
  have hw2 : (2:ℝ) ≤ w := by linarith
  let H := w^50
  have hH : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
  have hHr : (H:ℝ)=(w:ℝ)^50 := Nat.cast_pow ..
  choose! u v hus hvs hun hvn ha using hdir
  let G := fun j => mesh H (u j) (v j)
  have hnorm (j : ℕ) (hj : j < t) (g : Plane) (hg : g ∈ G j) : ‖g‖ ≤ 4*H*(2*r j) := by
    have hp := (mesh_bounds H (hun j hj) (hvn j hj)).1 g hg
    nlinarith only [hp,mul_nonneg (Nat.cast_nonneg H : (0:ℝ) ≤ H) (hr j)]
  have hgain := successive_gain G F (g:=(H:ℝ)/(1000*(w:ℝ)^20)) (by positivity) t (by
    intro j hj
    have h₁ := hwide j hj
    have hrj : 0 < r j := by linarith
    obtain ⟨b,D,hDF,hD,hb⟩ := hdense j hj
    have hcn := mesh_card H (hun j hj) (hvn j hj) ((by positivity : 0 ≤ (r j)^2/(w:ℝ)^3).trans_lt (ha j hj))
    have hU := previous_grids G (fun i => 2*r i) j H hw2 hH (fun i => mul_nonneg (by norm_num) (hr i)) (by
      intro i hi
      have h := hstep i (lt_of_le_of_lt (Nat.succ_le_of_lt hi) hj)
      rw [hHr]; linarith only [h]) (fun i hi => hnorm i (hi.trans hj))
    refine mesh_gain F (gridSum G j) D (G j) H b hw2 hH (by linarith only [h₁] : 1 ≤ 2*r j) hne hDF
      (fun x hx => (hb x hx).trans (by linarith only [hrj])) ?_ hU hcn (hnorm j hj) ?_ hc hs
    · apply le_trans _ hD
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left
        (by nlinarith only [hw',sq_nonneg ((w:ℝ)-1)] : 2 ≤ (w:ℝ)^2) (mul_nonneg (sq_nonneg (w:ℝ)) hrj.le)]
    intro x hx y hy hn
    have hp := (mesh_bounds H (hun j hj) (hvn j hj)).2 x hx y hy hn
    have hh := (ha j hj).le.trans hp
    have hl : r j/(3*(w:ℝ)^3) ≤ dist x y := by
      apply (div_le_iff₀ (by positivity)).mpr
      have he := (div_le_iff₀ (by positivity)).mp hh
      apply le_of_mul_le_mul_left (a:=r j) _ hrj
      nlinarith only [he]
    apply le_trans _ hl
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hw4 := (le_self_pow₀ (by linarith : 1 ≤ (w:ℝ)) (by decide : 4 ≠ 0))
    nlinarith only [mul_le_mul_of_nonneg_right (by linarith only [hw',hw4] : 6 ≤ (w:ℝ)^4)
      (mul_nonneg hrj.le (pow_nonneg hw0.le 3))])
  apply le_trans _ (hgain.trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.add_subset_add_left
    (gridSum_subset S G (2*H) t (fun j hj => mesh_subset S H (hus j hj) (hvs j hj) h0))))))
  rw [hHr]
  have hh : (w:ℝ)^28 ≤ (w:ℝ)^50/(1000*(w:ℝ)^20) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have h2 := le_self_pow₀ (by linarith only [hw'] : 1 ≤ (w:ℝ)) (n:=2) (by decide)
    nlinarith only [mul_le_mul_of_nonneg_right (hw'.trans h2) (pow_nonneg hw0.le 48)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh t) (Nat.cast_nonneg _)
end Diameter100.Directions
namespace Diameter100.Directions
open scoped Classical Pointwise
open Scales
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem transverse_level_count (F S : Finset Plane) (w d : ℕ) (E : Finset ℕ)
    (hw : 1000 ≤ w) (hne : F.Nonempty) (h0 : 0 ∈ S) (hd : (d:ℝ) ≤ Real.log w)
    (hpoly : ∀ m : ℕ, ((F+m • S).card:ℝ) ≤ (w:ℝ)^2*(3+4*(m:ℝ)*w)^d*F.card)
    (hE : ∀ i ∈ E, Dense F w ((2:ℝ)^i) ∧ ∃ u v : ℂ, planeIso u ∈ S ∧ planeIso v ∈ S ∧
      ‖u‖ ≤ 3*(2:ℝ)^i ∧ ‖v‖ ≤ 3*(2:ℝ)^i ∧ ((2:ℝ)^i)^2/(w:ℝ)^3 < area u v)
    (hc : ∀ s, 1 ≤ s → DiskCap F s (w*s)) (hs : ((F+(F+F)).card:ℝ) ≤ w*F.card) :
    (E.card:ℝ) ≤ scaleLimit (w^2) := by
  let W := w^2
  have hww : w ≤ W := Nat.le_self_pow (by decide) _
  have hw' : (1000:ℝ) ≤ w := by exact_mod_cast hw
  have hW : (W:ℝ) = (w:ℝ)^2 := Nat.cast_pow ..
  have hww' : (w:ℝ) ≤ W := by exact_mod_cast hww
  let P := fun r : ℝ => Dense F w r ∧ ∃ u v : ℂ, planeIso u ∈ S ∧ planeIso v ∈ S ∧
    ‖u‖ ≤ 3*r ∧ ‖v‖ ≤ 3*r ∧ r^2/(w:ℝ)^3 < area u v
  apply dyadic_count_of_separated P W E (hw.trans hww) hE
  intro t r hr hwide hstep hp
  have h₁ : (1:ℝ) ≤ w := by linarith only [hw']
  have hh := transverse_growth F S w t r hw hne h0 hr
    (fun j hj => (one_le_pow₀ (h₁.trans hww')).trans (hwide j hj))
    (fun j hj => le_trans (by gcongr; exact hr j) (hstep j hj)) (fun j hj => (hp j hj).1)
    (fun j hj => (hp j hj).2) hc hs
  have hub := hpoly (t*(2*w^50))
  push_cast at hub
  have hp51 : (w:ℝ)^50*w ≤ (W:ℝ)^50 := by
    rw [hW,← pow_succ,← pow_mul]
    exact pow_le_pow_right₀ h₁ (by decide)
  apply scale_log_bound d t (hw'.trans hww') (hd.trans (Real.log_le_log (by positivity) hww'))
  apply le_of_mul_le_mul_right (a:=(F.card:ℝ)) _ (Nat.cast_pos.mpr hne.card_pos)
  calc
    _ = (F.card:ℝ)*((w:ℝ)^28)^t := by rw [hW,← pow_mul]; ring
    _ ≤ _ := hh
    _ ≤ _ := hub
    _ ≤ _ := by
      have hbase : 3+4*((t:ℝ)*(2*(w:ℝ)^50))*w ≤ 3+8*(t:ℝ)*(W:ℝ)^50 := by
        nlinarith only [mul_le_mul_of_nonneg_left hp51 (Nat.cast_nonneg t : (0:ℝ) ≤ t)]
      gcongr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def coord {d : ℕ} (T : (Fin d → ℝ) →ₗ[ℝ] ℂ) : (Fin d → ℤ) →+ Plane where
  toFun z := planeIso (T (liftZ z))
  map_zero' := by rw [show liftZ (0 : Fin d → ℤ) = 0 by funext j; simp [liftZ],map_zero,map_zero]
  map_add' z v := by
    have he : liftZ (z+v)=liftZ z+liftZ v := by ext i; simp [liftZ]
    rw [he,map_add,map_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem box_mono {d : ℕ} (N : Fin d → ℕ) {a b : ℕ} (hab : a ≤ b) :
    Scales.box N a ⊆ Scales.box N b :=
  fun _ hz => Scales.mem_box.mpr fun j => (Scales.mem_box.mp hz j).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (by positivity))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prog_growth_image {d : ℕ} (L : (Fin d → ℤ) →+ Plane) (N : Fin d → ℕ) (k : ℕ) :
    (prog L N k).card ≤ (k+1)^d*(prog L N 1).card := by
  classical
  let a := fun i : Fin d => (N i:ℤ)
  let e := fun i => 2*a i+1
  have he (i : Fin d) : 0 < e i := by dsimp only [e,a]; positivity
  let centers := fun q : Fin d → Fin (k+1) => L (fun i => (q i:ℕ)*e i+a i-k*a i)
  let V := Finset.univ.image centers
  have hv : V.card ≤ (k+1)^d := by
    apply Finset.card_image_le.trans
    simp
  have hsub : prog L N k ⊆ V+prog L N 1 := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    let m := fun i => z i+(k:ℤ)*a i
    have hm (i : Fin d) : 0 ≤ m i ∧ m i < (k+1:ℕ)*e i := by
      obtain ⟨h₀,h₁⟩ := abs_le.mp (mem_box.mp hz i)
      dsimp only [m,e,a]
      push_cast
      constructor <;> nlinarith only [h₀,h₁,Nat.cast_nonneg k (α:=ℤ),Nat.cast_nonneg (N i) (α:=ℤ)]
    let q' := fun i => m i / e i
    have hq i : 0 ≤ q' i := Int.ediv_nonneg (hm i).1 (he i).le
    have hlt i : q' i < (k+1:ℕ) := (Int.ediv_lt_iff_lt_mul (he i)).mpr (hm i).2
    let q : Fin d → Fin (k+1) := fun i => ⟨(q' i).toNat,by exact_mod_cast
      (show ((q' i).toNat:ℤ) < (k+1:ℕ) from (Int.toNat_of_nonneg (hq i)) ▸ hlt i)⟩
    let p := fun i => m i % e i - a i
    have hp : p ∈ box N 1 := by
      apply mem_box.mpr
      intro i
      have hh := Int.emod_lt_of_pos (m i) (he i)
      have hh' := Int.emod_nonneg (m i) (he i).ne'
      dsimp only [p,e,a] at *
      rw [Int.cast_ofNat_Int,one_mul,abs_le]
      omega
    refine Finset.mem_add.mpr ⟨centers q,Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩,
      L p,Finset.mem_image.mpr ⟨p,hp,rfl⟩,?_⟩
    dsimp only [centers]
    rw [← map_add]
    congr 1
    funext i
    change (((q' i).toNat:ℤ)*e i+a i-k*a i)+(m i % e i-a i)=z i
    rw [Int.toNat_of_nonneg (hq i)]
    have hh := Int.emod_add_mul_ediv (m i) (e i)
    dsimp only [q']
    rw [mul_comm (m i / e i)]
    dsimp only [m] at *
    linarith only [hh]
  exact (Finset.card_le_card hsub).trans (Finset.card_add_le.trans (Nat.mul_le_mul_right _ hv))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dilation_growth {d : ℕ} (L : (Fin d → ℤ) →+ Plane) (N : Fin d → ℕ) (F V : Finset Plane)
    (hcov : F ⊆ V+prog L N 2) (m W : ℕ) :
    (F+m • prog L N W).card ≤ V.card*((3+m*W)^d*(prog L N 1).card) := by
  have hs : F+m • prog L N W ⊆ V+prog L N (2+m*W) := by
    apply (Finset.add_subset_add hcov (prog_nsmul L N (Finset.Subset.refl _) m)).trans
    rw [add_assoc]
    exact Finset.add_subset_add_left (prog_add L N ..)
  calc
    _ ≤ _ := Finset.card_le_card hs
    _ ≤ _ := Finset.card_add_le
    _ ≤ V.card*((2+m*W+1)^d*(prog L N 1).card) := Nat.mul_le_mul_left _ (prog_growth_image ..)
    _ = _ := by congr 3; omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nonflat_card {d W w : ℕ} (T : (Fin d → ℝ) →ₗ[ℝ] ℂ) (N : Fin d → ℕ) (F V : Finset Plane)
    (hw : 1000 ≤ w) (hW : 4 ≤ W) (hWw : W ≤ w) (hne : F.Nonempty) (hd : (d:ℝ) ≤ Real.log w)
    (hcov : F ⊆ V+prog (coord T) N 2)
    (hV : (V.card:ℝ) ≤ w) (hP : ((prog (coord T) N 1).card:ℝ) ≤ w*F.card)
    (E : Finset ℕ) (hD : ∀ i ∈ E, Dense F w ((2:ℝ)^i))
    (hc : ∀ s, 1 ≤ s → DiskCap F s (w*s)) (hs : ((F+(F+F)).card:ℝ) ≤ w*F.card) :
    (((E.filter fun i => ¬Flat T N W ((2:ℝ)^i)).card):ℝ) ≤ scaleLimit (w^2) := by
  let S := prog (coord T) N W
  have hw' : (1000:ℝ) ≤ w := by exact_mod_cast hw
  apply transverse_level_count F S w d _ hw hne (zero_prog ..) hd _ _ hc hs
  · intro m
    have hh : ((F+m • S).card:ℝ) ≤ V.card*((3+(m:ℝ)*W)^d*((prog (coord T) N 1).card:ℝ)) := by
      exact_mod_cast dilation_growth (coord T) N F V hcov m W
    apply hh.trans
    have hbase : 3+(m:ℝ)*W ≤ 3+4*(m:ℝ)*w := by
      have hh := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hWw : (W:ℝ) ≤ w) (Nat.cast_nonneg m : (0:ℝ) ≤ m)
      nlinarith only [hh,mul_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m) (Nat.cast_nonneg w)]
    calc
      _ ≤ (w:ℝ)*((3+4*(m:ℝ)*w)^d*(w*F.card)) := by gcongr
      _ = _ := by ring
  intro i hi
  obtain ⟨hi,hn⟩ := Finset.mem_filter.mp hi
  simp only [Flat,not_forall] at hn
  push Not at hn
  obtain ⟨z,hz,p,hp,hl,ha⟩ := hn
  obtain ⟨hz',_,hzu⟩ := Finset.mem_filter.mp hz
  refine ⟨hD i hi,T (liftZ z),T (liftZ p),Finset.mem_image.mpr ⟨z,box_mono N hW hz',rfl⟩,
    Finset.mem_image.mpr ⟨p,hp,rfl⟩,hzu,hl,lt_of_le_of_lt ?_ ha⟩
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (Nat.cast_nonneg W) (Nat.cast_le.mpr hWw) 3)
end Diameter100.Directions
namespace Diameter100.Directions
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def arcCount {α : Type*} (I : Finset ℕ) (Y : ℕ → Finset α) (f : ℕ → α → Circle)
    (ε : ℕ → ℝ) (ψ : Circle) : ℝ := ∑ i ∈ I, ∑ y ∈ Y i, arc (f i y) (ε i) ψ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem arcCount_bnd {α : Type*} (I : Finset ℕ) (Y : ℕ → Finset α) (f : ℕ → α → Circle) (ε : ℕ → ℝ) :
    Bnd (arcCount I Y f ε) := Bnd.sum I _ fun i _ => Bnd.sum (Y i) _ fun _ _ => ind_bnd _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem arcCount_nonneg {α : Type*} (I : Finset ℕ) (Y : ℕ → Finset α) (f : ℕ → α → Circle)
    (ε : ℕ → ℝ) (ψ : Circle) : 0 ≤ arcCount I Y f ε ψ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (ind_bounds _ _).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem arcCount_mean {α : Type*} (I : Finset ℕ) (Y : ℕ → Finset α) (f : ℕ → α → Circle)
    (ε : ℕ → ℝ) (hε : ∀ i ∈ I, 0 < ε i) :
    angleMean.val (arcCount I Y f ε) ≤ ∑ i ∈ I, (Y i).card*(5*ε i) := by
  unfold arcCount
  rw [angleMean.sum I (fun i ψ => ∑ y ∈ Y i, arc (f i y) (ε i) ψ) (fun i _ => Bnd.sum (Y i) (fun y => arc (f i y) (ε i)) fun _ _ => ind_bnd _)]
  apply Finset.sum_le_sum
  intro i hi
  rw [arc_sum (Y i) (f i) 1]
  exact mul_le_mul_of_nonneg_left (arc_upper 1 _ (hε i hi)) (Nat.cast_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem capped_arcs {α : Type*} (I : Finset ℕ) (Y M : ℕ → Finset α) (f : ℕ → α → Circle)
    (ε : ℕ → ℝ) (hε : ∀ i ∈ I, 0 < ε i) (D : Finset Circle) {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    (hdir : ∀ i ∈ I, ∀ y ∈ Y i, y ∉ M i → ∃ a ∈ D, ε i+dist (f i y) a ≤ R) :
    angleMean.val (fun ψ => min B (arcCount I Y f ε ψ)) ≤
      (∑ i ∈ I, (M i).card*(5*ε i))+B*(D.card*(5*R)) := by
  classical
  let q := fun ψ => ∑ a ∈ D, arc a R ψ
  have hq : Bnd q := Bnd.sum D (fun a => arc a R) fun _ _ => ind_bnd _
  have hcost : Bnd (fun ψ => min B (arcCount I Y f ε ψ)) :=
    ⟨B,fun ψ => (abs_of_nonneg (le_min hB (arcCount_nonneg ..))).trans_le (min_le_left ..)⟩
  have hh (ψ : Circle) : min B (arcCount I Y f ε ψ) ≤ arcCount I M f ε ψ+B*q ψ := by
    by_cases hc : ∃ a ∈ D, dist ψ a ≤ R
    · obtain ⟨a,ha,hc⟩ := hc
      have hq' : 1 ≤ q ψ := by
        apply le_trans _ (Finset.single_le_sum (f:=fun a => arc a R ψ) (fun a _ => (ind_bounds _ _).1) ha)
        simp [arc,ind,hc]
      exact (min_le_left ..).trans (by linarith only [le_mul_of_one_le_right hB hq',arcCount_nonneg I M f ε ψ])
    have hsub (i : ℕ) (hi : i ∈ I) : ∑ y ∈ Y i, arc (f i y) (ε i) ψ ≤ ∑ y ∈ M i, arc (f i y) (ε i) ψ := by
      let Z := (Y i).filter fun y => y ∈ M i
      have he : ∑ y ∈ Z, arc (f i y) (ε i) ψ = ∑ y ∈ Y i, arc (f i y) (ε i) ψ := by
        apply Finset.sum_subset (Finset.filter_subset ..)
        intro y hy hz
        have hnm : y ∉ M i := fun h => hz (Finset.mem_filter.mpr ⟨hy,h⟩)
        obtain ⟨a,ha,hd⟩ := hdir i hi y hy hnm
        have hn : ¬ dist ψ (f i y) ≤ ε i := fun h => hc ⟨a,ha,(dist_triangle ψ (f i y) a).trans ((add_le_add h (le_refl _)).trans hd)⟩
        exact ite_eq_right hn
      rw [← he]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => (Finset.mem_filter.mp hy).2) (fun _ _ _ => (ind_bounds _ _).1)
    exact (min_le_right ..).trans ((Finset.sum_le_sum hsub).trans
      (le_add_of_nonneg_right (mul_nonneg hB (Finset.sum_nonneg fun _ _ => (ind_bounds _ _).1))))
  have hm := arcCount_bnd I M f ε
  apply (angleMean.mono hcost (hm.add (hq.scale B)) hh).trans
  rw [angleMean.add hm (hq.scale B),angleMean.scale B hq]
  change _+B*angleMean.val (fun ψ => ∑ a ∈ D, arc a R ψ) ≤ _
  have hd := arc_sum D id 1 R
  simp only [id_eq] at hd
  rw [hd]
  exact add_le_add (arcCount_mean I M f ε hε) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (arc_upper 1 R hR) (Nat.cast_nonneg _)) hB)
end Diameter100.Directions
namespace Diameter100.Directions
open scoped Classical Pointwise
open Scales Diameter100.Dyadic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def annularRow (A : Finset Plane) (g : Shift) (x : Plane) (i : ℕ) :=
  (cell A g i (address g i x)).filter fun y => (2:ℝ)^i/8 ≤ dist y x ∧ dist y x ≤ (2:ℝ)^i/4
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def omitted (A F : Finset Plane) (g : Shift) (x : Plane) (b i : ℕ) :=
  A.filter fun y => address g i y = address g i x ∧ address g (i-b) y ∉ F.image (address g (i-b))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem same_address_close {x y : Plane} {g : Shift} {i : ℕ} (h : address g i x = address g i y) :
    dist x y ≤ 2*(2:ℝ)^i := by
  have hx := in_disk g i x
  rw [h] at hx
  linarith only [hx,in_disk g i y,dist_triangle x (center g i (address g i y)) y,
    dist_comm y (center g i (address g i y))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem translate_difference {d : ℕ} (T : (Fin d → ℝ) →ₗ[ℝ] ℂ) (N : Fin d → ℕ)
    {F : Finset Plane} {c x y : Plane} (hF : F ⊆ {c}+prog (coord T) N 2) (hx : x ∈ F) (hy : y ∈ F) :
    ∃ z ∈ box N 4, T (liftZ z) = vec y x := by
  obtain ⟨a,ha,p,hp,he⟩ := Finset.mem_add.mp (hF hy)
  obtain ⟨b,hb,q,hq,hf⟩ := Finset.mem_add.mp (hF hx)
  have hy' : c+p = y := (Finset.mem_singleton.mp ha) ▸ he
  have hx' : c+q = x := (Finset.mem_singleton.mp hb) ▸ hf
  have hz := prog_sub (coord T) N 2 2 (Finset.sub_mem_sub hp hq)
  obtain ⟨z,hz,hh⟩ := Finset.mem_image.mp hz
  refine ⟨z,hz,?_⟩
  have heq : y-x = p-q := by rw [← hy',← hx']; abel
  change planeIso (T (liftZ z)) = p-q at hh
  rw [← planeIso.symm_apply_apply (T (liftZ z)),hh,← heq,map_sub]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem replacement_angle {d W : ℕ} (T : (Fin d → ℝ) →ₗ[ℝ] ℂ) (N : Fin d → ℕ) (hW : 2048 ≤ W)
    {A F : Finset Plane} (g : Shift) {x y c : Plane} (hx : x ∈ F) (hF : F ⊆ {c}+prog (coord T) N 2)
    {b i : ℕ} (hbi : b ≤ i) (hb : (W:ℝ)^3 ≤ (2:ℝ)^b)
    (hy : y ∈ annularRow A g x i) (hcover : y ∉ omitted A F g x b i) :
    ∃ z ∈ longVectors T N ((2:ℝ)^i),
      10/(2:ℝ)^i+dist (doubled (vec y x)) (doubled (T (liftZ z))) ≤ 11/(W:ℝ) := by
  obtain ⟨hy',hlo,hhi⟩ := Finset.mem_filter.mp hy
  obtain ⟨hyA,hyC⟩ := Finset.mem_filter.mp hy'
  have hmem : address g (i-b) y ∈ F.image (address g (i-b)) := by
    by_contra h
    exact hcover (Finset.mem_filter.mpr ⟨hyA,hyC,h⟩)
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hmem
  obtain ⟨z,hz,hz'⟩ := translate_difference T N hF hx hp
  let r := (2:ℝ)^i
  have hr : 0 < r := by dsimp only [r]; positivity
  have hw : (2048:ℝ) ≤ W := by exact_mod_cast hW
  have hw0 : (0:ℝ) < W := by linarith
  have hpow : (2:ℝ)^b*(2:ℝ)^(i-b) = r := by rw [← pow_add, Nat.add_sub_of_le hbi]
  have hclose : dist y p ≤ 2*r/(W:ℝ)^3 := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ (2*(2:ℝ)^(i-b))*((2:ℝ)^b) :=
        mul_le_mul (same_address_close he.symm) hb (by positivity) (by positivity)
      _ = _ := by linarith only [hpow]
  have he32 : dist y p ≤ r/32 := by
    apply hclose.trans
    rw [div_le_iff₀ (by positivity)]
    have h := (le_self_pow₀ (by linarith : 1 ≤ (W:ℝ)) (by decide : 3 ≠ 0))
    nlinarith only [mul_le_mul_of_nonneg_left (hw.trans h) hr.le,hr]
  have hlo' : r/16 ≤ dist p x := by change r/8 ≤ dist y x at hlo; linarith only [hlo,he32,dist_triangle y p x,hr]
  have hhi' : dist p x ≤ 3*r := by change dist y x ≤ r/4 at hhi; linarith only [hhi,he32,dist_triangle p y x,dist_comm p y,hr]
  refine ⟨z,Finset.mem_filter.mpr ⟨hz,by rw [hz',norm_vec]; exact ⟨hlo',hhi'⟩⟩,?_⟩
  rw [hz']
  have hv : vec p x ≠ 0 := norm_pos_iff.mp (by rw [norm_vec]; linarith only [hlo',hr])
  have hh := doubled_perturb (z:=vec y x) hv
  have hd : ‖vec y x-vec p x‖ = dist y p := by rw [vec,vec,sub_sub_sub_cancel_right]; exact norm_vec y p
  rw [hd,norm_vec] at hh
  let a := dist (doubled (vec y x)) (doubled (vec p x))
  have ha : 0 ≤ a := dist_nonneg
  have h₁ : a ≤ 32/(W:ℝ)^3 := by
    apply le_of_mul_le_mul_right (a:=r) _ hr
    change r/8 ≤ dist y x at hlo
    have h₂ := mul_le_mul_of_nonneg_left hlo ha
    change a*dist y x ≤ 2*dist y p at hh
    calc
      a*r ≤ 8*(2*dist y p) := by linarith only [hh,h₂]
      _ ≤ 8*(2*(2*r/(W:ℝ)^3)) := by gcongr
      _ = _ := by ring
  have hW2 : 32 ≤ (W:ℝ)^2 := by nlinarith only [hw,sq_nonneg ((W:ℝ)-1)]
  have hd' : a ≤ 1/(W:ℝ) := h₁.trans (by rw [div_le_div_iff₀ (by positivity) hw0]; nlinarith only [mul_le_mul_of_nonneg_right hW2 hw0.le])
  have hWr : (W:ℝ) ≤ r := (le_self_pow₀ (by linarith) (by decide : 3 ≠ 0)).trans
    (hb.trans (pow_le_pow_right₀ (by norm_num) hbi))
  change 10/r+a ≤ _
  have h₃ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 10) hw0 hWr
  linarith only [hd',h₃,show 10/(W:ℝ)+1/W=11/W by ring]
end Diameter100.Directions
namespace Diameter100.Directions
open scoped Classical Pointwise
open Scales Diameter100.Dyadic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def angularCost (A : Finset Plane) (g : Shift) (x : Plane) (E : Finset ℕ) (B : ℝ) :=
  angleMean.val (fun ψ => min B (arcCount E (annularRow A g x) (fun _ y => doubled (vec y x))
    (fun i => 10/(2:ℝ)^i) ψ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def missingLevel (A F : Finset Plane) (g : Shift) (x : Plane) (b i : ℕ) : ℝ :=
  missingFrac A F (address g i) (address g (i-b)) (address g i x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem missingLevel_nonneg (A F : Finset Plane) (g : Shift) (x : Plane) (b i : ℕ) :
    0 ≤ missingLevel A F g x b i := by
  dsimp only [missingLevel,missingFrac,cellPop]; positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem omitted_eq (A F : Finset Plane) (g : Shift) {x : Plane} (hx : x ∈ A) (b i : ℕ) :
    ((omitted A F g x b i).card:ℝ) = missingLevel A F g x b i*(cell A g i (address g i x)).card := by
  have hp : 0 < (cell A g i (address g i x)).card := Finset.card_pos.mpr ⟨x,self_cell hx ..⟩
  change _ = (((omitted A F g x b i).card:ℝ)/_)*_
  exact (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne')).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem capped_angular_levels {d W w : ℕ} (T : (Fin d → ℝ) →ₗ[ℝ] ℂ) (N : Fin d → ℕ)
    (A F : Finset Plane) (g : Shift) {x c : Plane} (hFA : F ⊆ A) (hx : x ∈ F)
    (hW : 2048 ≤ W) (hWw : W ≤ w) (hd : 4+2*d ≤ W) (hrank : (d:ℝ) ≤ Real.log w)
    (hF : F ⊆ {c}+prog (coord T) N 2)
    (hP : ((prog (coord T) N 1).card:ℝ) ≤ w*F.card) (E : Finset ℕ)
    (hbot : ∀ i ∈ E, depthStride W ≤ i) (hD : ∀ i ∈ E, Dense F w ((2:ℝ)^i))
    (hc : ∀ s, 1 ≤ s → DiskCap F s (w*s)) (hs : ((F+(F+F)).card:ℝ) ≤ w*F.card)
    {u B : ℝ} (hu : 0 ≤ u) (hB : 0 ≤ B)
    (hupper : ∀ i ∈ E, ((cell A g i (address g i x)).card:ℝ) ≤ u*(2:ℝ)^i) :
    angularCost A g x E B ≤ 50*u*((∑ i ∈ E, missingLevel A F g x (depthStride W) i)+
      scaleLimit (w^2)+(depthStride W:ℝ)*(d+1))+60*B*(d+1)/W := by
  classical
  let b := depthStride W
  let R := fun i : ℕ => (2:ℝ)^i
  let stable := fun i => shortSpan T N (3*R i) = shortSpan T N (3*R i/(W:ℝ)^3)
  let flat := fun i => Flat T N W (R i)
  let Z := E.filter fun i => ¬(stable i ∧ flat i)
  have hw0 : (0:ℝ) < W := by exact_mod_cast (show 0 < W by omega)
  have hbad : (Z.card:ℝ) ≤ scaleLimit (w^2)+(b:ℝ)*(d+1) := by
    have hh : Z ⊆ (E.filter fun i => ¬flat i) ∪ (E.filter fun i => ¬stable i) := by
      intro i hi
      obtain ⟨hi,hz⟩ := Finset.mem_filter.mp hi
      by_cases hf : flat i
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,fun hh => hz ⟨hh,hf⟩⟩)
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,hf⟩)
    have h₁ := nonflat_card T N F {c} (by omega : 1000 ≤ w) (by omega) hWw ⟨x,hx⟩ hrank hF
      (by simp; exact_mod_cast (show 1 ≤ w by omega)) hP E hD hc hs
    have h₂ := unstable_card T N (by omega : 1 ≤ W) E
    have hcard := (Finset.card_le_card hh).trans (Finset.card_union_le ..)
    apply (Nat.cast_le.mpr hcard : (Z.card:ℝ) ≤ _).trans
    rw [Nat.cast_add]
    have h₂' : (E.filter fun i => ¬stable i).card ≤ b*(d+1) := h₂
    exact add_le_add h₁ (by exact_mod_cast h₂')
  obtain ⟨D,hcD,hdirs⟩ := common_directions T N hW hd E
  let C := fun i => cell A g i (address g i x)
  let M := fun i => if i ∈ Z then C i else omitted A F g x b i
  let μ := missingLevel A F g x b
  have hμ (i : ℕ) : 0 ≤ μ i := missingLevel_nonneg ..
  have he := capped_arcs E (annularRow A g x) M (fun _ y => doubled (vec y x)) (fun i => 10/R i)
    (fun i _ => by dsimp only [R]; positivity) D (R:=12/(W:ℝ)) (by positivity) hB (by
      intro i hi y hy hyM
      by_cases hh : i ∈ Z
      · have hy' := (Finset.mem_filter.mp hy).1
        exact (hyM (by simpa only [M,ite_eq_left hh] using hy')).elim
      have hgood : stable i ∧ flat i := by by_contra hn; exact hh (Finset.mem_filter.mpr ⟨hi,hn⟩)
      have hnot : y ∉ omitted A F g x b i := by simpa only [M,ite_eq_right hh] using hyM
      obtain ⟨z,hz,hclose⟩ := replacement_angle T N hW g hx hF (hbot i hi) (depthStride_pow W) hy hnot
      obtain ⟨a,ha,hcone⟩ := hdirs i hi hgood.1 hgood.2 z hz
      exact ⟨a,ha,by
        have ht := dist_triangle (doubled (vec y x)) (doubled (T (liftZ z))) a
        change 10/(2:ℝ)^i+_ ≤ _
        linarith only [hclose,hcone,ht,show 11/(W:ℝ)+1/W=12/W by ring]⟩)
  have hcost (i : ℕ) (hi : i ∈ E) : (M i).card*(5*(10/R i)) ≤
      50*u*(μ i+(if i ∈ Z then 1 else 0)) := by
    have hr : 0 < R i := by dsimp only [R]; positivity
    have hbound : (C i).card*(5*(10/R i)) ≤ 50*u := by
      apply (le_of_mul_le_mul_right (a:=R i) _ hr)
      field_simp
      linarith only [hupper i hi]
    by_cases hh : i ∈ Z
    · simp only [M,ite_eq_left hh]
      nlinarith only [hbound,mul_nonneg hu (hμ i)]
    simp only [M,ite_eq_right hh,add_zero]
    rw [omitted_eq A F g (hFA hx)]
    change μ i*(C i).card*(5*(10/R i)) ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left hbound (hμ i)]
  have hZ : Z ⊆ E := Finset.filter_subset ..
  have hsum := Finset.sum_le_sum (fun i (hi : i ∈ E) => hcost i hi)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_boole] at hsum
  have hfil : E.filter (fun i => i ∈ Z) = Z := by ext i; exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨hZ h,h⟩⟩
  rw [hfil] at hsum
  apply he.trans
  apply (add_le_add hsum (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcD : (D.card:ℝ) ≤ (d+1:ℕ)) (by positivity)) hB)).trans
  push_cast
  change _ ≤ 50*u*((∑ i ∈ E, μ i)+scaleLimit (w^2)+(b:ℝ)*(d+1))+_
  calc
    _ ≤ 50*u*((∑ i ∈ E, μ i)+(scaleLimit (w^2)+(b:ℝ)*(d+1)))+B*((d+1)*(5*(12/(W:ℝ)))) := by gcongr
    _ = _ := by ring
end Diameter100.Directions
namespace Diameter100.Directions
open scoped Classical Pointwise
open Scales Diameter100.Dyadic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem missing_over_levels (A F : Finset Plane) (g : Shift) (x : Plane) (b n : ℕ) (E : Finset ℕ)
    (hE : ∀ i ∈ E, b < i ∧ i ≤ n+b) :
    (∑ i ∈ E, missingLevel A F g x b i) ≤
      ∑ j ∈ Finset.range n, missingFrac A F (address g (n+b-j)) (address g (n-j)) (address g (n+b-j) x) := by
  classical
  let f := fun i : ℕ => n+b-i
  let v := fun j => missingFrac A F (address g (n+b-j)) (address g (n-j)) (address g (n+b-j) x)
  have hrow i (hi : i ∈ E) : missingLevel A F g x b i = v (f i) := by
    obtain ⟨hu,hv⟩ := hE i hi
    have h₁ : n+b-f i = i := by dsimp [f]; omega
    have h₂ : n-f i = i-b := by dsimp [f]; omega
    simp only [v,h₁,h₂,missingLevel]
  calc
    _ = ∑ i ∈ E, v (f i) := Finset.sum_congr rfl hrow
    _ = ∑ j ∈ E.image f, v j := (Finset.sum_image (by
      intro a ha b' hb' he
      have := hE a ha
      have := hE b' hb'
      dsimp only [f] at he
      omega)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      have := hE i hi
      apply Finset.mem_range.mpr
      dsimp only [f]
      omega) (fun j _ _ => by dsimp [v,missingFrac,cellPop]; positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dense_at_cell {A F : Finset Plane} {g : Shift} {x : Plane} {w i : ℕ} {l : ℝ}
    (ha : (0:ℝ) < A.card) (hw : (0:ℝ) < w) (hcharge : 4*(A.card:ℝ) ≤ l*(w:ℝ)^2*F.card)
    (hlo : l*(2:ℝ)^i ≤ (cell A g i (address g i x)).card)
    (hrel : (F.card:ℝ)/(4*A.card)*(cell A g i (address g i x)).card ≤
      (F ∩ cell A g i (address g i x)).card) : Dense F w ((2:ℝ)^i) := by
  have hratio : 1/(w:ℝ)^2 ≤ F.card/(4*(A.card:ℝ))*l := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hcharge]
  let S := cell A g i (address g i x)
  refine ⟨center g i (address g i x), F ∩ S,Finset.inter_subset_left, ?_, ?_⟩
  · calc
      _ = (1/(w:ℝ)^2)*(2:ℝ)^i := by ring
      _ ≤ (F.card/(4*(A.card:ℝ))*l)*(2:ℝ)^i := mul_le_mul_of_nonneg_right hratio (by positivity)
      _ ≤ F.card/(4*(A.card:ℝ))*S.card := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlo (by positivity)
      _ ≤ _ := hrel
  · intro y hy
    have haddr := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
    rw [← haddr]
    exact in_disk g i y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem populated_point_of_dyadic_count (A F : Finset Plane) (g : Shift) {w : ℕ} {l : ℝ}
    (hFA : F ⊆ A) (hne : F.Nonempty) (hw : 1000 ≤ w) (hc : ∀ E : Finset ℕ, (∀ i ∈ E, Dense F w (2^i)) → (E.card:ℝ) ≤ scaleLimit w)
    (hcharge : 4*(A.card:ℝ) ≤ l*(w:ℝ)^2*F.card) (n : ℕ) :
    ∃ x ∈ F, ∀ E : Finset ℕ, (∀ i ∈ E, i ≤ n ∧ l*(2:ℝ)^i ≤ (cell A g i (address g i x)).card) →
      (E.card:ℝ) ≤ scaleLimit w := by
  obtain ⟨x,hx,_,hh⟩ := entropy_point A F hFA hne g 0 n
  refine ⟨x,hx,fun E hE => hc E (fun i hi => ?_)⟩
  apply dense_at_cell (Nat.cast_pos.mpr (hne.mono hFA).card_pos)
    (Nat.cast_pos.mpr (show 0<w by omega)) hcharge (hE i hi).2
  exact (hh i (by simpa using (hE i hi).1) _ (mem_cells.mpr ⟨x,hFA hx,rfl⟩) (self_cell (hFA hx) g i)).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem large_scale_angular_point {d W w : ℕ} (T : (Fin d → ℝ) →ₗ[ℝ] ℂ) (N : Fin d → ℕ)
    (A F : Finset Plane) (g : Shift) {c : Plane} (hFA : F ⊆ A) (hne : F.Nonempty)
    (hW : 2048 ≤ W) (hWw : W ≤ w) (hd : 4+2*d ≤ W) (hrank : (d:ℝ) ≤ Real.log w)
    (hF : F ⊆ {c}+prog (coord T) N 2)
    (hP : ((prog (coord T) N 1).card:ℝ) ≤ w*F.card)
    (hc : ∀ s, 1 ≤ s → DiskCap F s (w*s)) (hs : ((F+(F+F)).card:ℝ) ≤ w*F.card)
    {l u B : ℝ} (hu : 0 ≤ u) (hB : 0 ≤ B)
    (hcharge : 4*(A.card:ℝ) ≤ l*(w:ℝ)^2*F.card) (n : ℕ) :
    ∃ x ∈ F, ∀ E : Finset ℕ, (∀ i ∈ E, depthStride W < i ∧ i ≤ n+depthStride W ∧
      l*(2:ℝ)^i ≤ (cell A g i (address g i x)).card ∧
      ((cell A g i (address g i x)).card:ℝ) ≤ u*(2:ℝ)^i) →
      angularCost A g x E B ≤ 50*u*(2*(depthStride W:ℝ)*Real.log (A.card/(F.card:ℝ))+
        scaleLimit (w^2)+(depthStride W:ℝ)*(d+1))+60*B*(d+1)/W := by
  classical
  let b := depthStride W
  obtain ⟨x,hx,he,hprop⟩ := entropy_point A F hFA hne g b n
  refine ⟨x,hx,fun E hE => ?_⟩
  have ha : (0:ℝ) < A.card := Nat.cast_pos.mpr (hne.mono hFA).card_pos
  have hw : (0:ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have hD i (hi : i ∈ E) : Dense F w ((2:ℝ)^i) := by
    apply dense_at_cell ha hw hcharge (hE i hi).2.2.1
    exact (hprop i (hE i hi).2.1 _ (mem_cells.mpr ⟨x,hFA hx,rfl⟩) (self_cell (hFA hx) g i)).le
  have hh := capped_angular_levels T N A F g hFA hx hW hWw hd hrank hF hP E
    (fun i hi => (hE i hi).1.le) hD hc hs hu hB (fun i hi => (hE i hi).2.2.2)
  apply hh.trans
  have hsum := (missing_over_levels A F g x b n E (fun i hi => ⟨(hE i hi).1,(hE i hi).2.1⟩)).trans he
  gcongr
end Diameter100.Directions

