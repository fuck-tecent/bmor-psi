import Conjectures.Erdos.P100.Part007

namespace Diameter100.Directions
open scoped Classical Pointwise
open Scales Diameter100.Dyadic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem large_translate (F V P : Finset Plane) (hn : F.Nonempty) (hcov : F ⊆ V+P) :
    ∃ c ∈ V, ∃ U : Finset Plane, U.Nonempty ∧ U ⊆ F ∧ U ⊆ {c}+P ∧ F.card ≤ V.card*U.card := by
  classical
  let S := fun c : Plane => F ∩ ({c}+P)
  obtain ⟨x,hx⟩ := hn
  obtain ⟨c,hc,_,_,_⟩ := Finset.mem_add.mp (hcov hx)
  obtain ⟨c₀,h₀,hm⟩ := V.exists_max_image (fun c => (S c).card) ⟨c,hc⟩
  have hall : F ⊆ V.biUnion S := by
    intro x hx
    obtain ⟨v,hv,p,hp,he⟩ := Finset.mem_add.mp (hcov hx)
    exact Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_inter.mpr ⟨hx,Finset.mem_add.mpr ⟨v,by simp,p,hp,he⟩⟩⟩
  have hcard : F.card ≤ V.card*(S c₀).card := calc
    F.card ≤ (V.biUnion S).card := Finset.card_le_card hall
    _ ≤ ∑ v ∈ V, (S v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ V, (S c₀).card := Finset.sum_le_sum hm
    _ = _ := by simp
  refine ⟨c₀,h₀,S c₀,Finset.card_pos.mp ?_,Finset.inter_subset_left,Finset.inter_subset_right,hcard⟩
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz,Nat.mul_zero] at hcard
  exact (Finset.card_pos.mpr ⟨x,hx⟩).not_ge hcard
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem large_scale_angular_cover {d W w : ℕ} (T : (Fin d → ℝ) →ₗ[ℝ] ℂ) (N : Fin d → ℕ)
    (A F V : Finset Plane) (g : Shift) (hFA : F ⊆ A) (hne : F.Nonempty)
    (hW : 2048 ≤ W) (hWw : W ≤ w) (hd : 4+2*d ≤ W) (hrank : (d:ℝ) ≤ Real.log w)
    (hF : F ⊆ V+prog (coord T) N 2)
    (hP : ((prog (coord T) N 1).card:ℝ)*V.card ≤ w*F.card)
    (hc : ∀ s, 1 ≤ s → DiskCap F s (w*s)) (hs : ((F+(F+F)).card:ℝ)*V.card ≤ w*F.card)
    {l u B : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u) (hB : 0 ≤ B)
    (hcharge : 4*(A.card:ℝ)*V.card ≤ l*(w:ℝ)^2*F.card) (n : ℕ) :
    ∃ x ∈ F, ∀ E : Finset ℕ, (∀ i ∈ E, depthStride W < i ∧ i ≤ n+depthStride W ∧
      l*(2:ℝ)^i ≤ (cell A g i (address g i x)).card ∧
      ((cell A g i (address g i x)).card:ℝ) ≤ u*(2:ℝ)^i) →
      angularCost A g x E B ≤ 50*u*(2*(depthStride W:ℝ)*Real.log (A.card*V.card/(F.card:ℝ))+
        scaleLimit (w^2)+(depthStride W:ℝ)*(d+1))+60*B*(d+1)/W := by
  classical
  obtain ⟨c,hcV,U,hU,hUF,hUc,hcard⟩ := large_translate F V (prog (coord T) N 2) hne hF
  have hv : (0:ℝ) < V.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨c,hcV⟩)
  have hf : (0:ℝ) < F.card := Nat.cast_pos.mpr hne.card_pos
  have huc : (0:ℝ) < U.card := Nat.cast_pos.mpr hU.card_pos
  have hbig : (F.card:ℝ) ≤ V.card*(U.card:ℝ) := by exact_mod_cast hcard
  have htransfer (a t : ℝ) (ht : 0 ≤ t) (hh : a*V.card ≤ t*F.card) : a ≤ t*U.card := by
    apply le_of_mul_le_mul_right (a:=(V.card:ℝ)) _ hv
    exact (hh.trans (mul_le_mul_of_nonneg_left hbig ht)).trans_eq (by ring)
  have htr : ((U+(U+U)).card:ℝ) ≤ ((F+(F+F)).card:ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.add_subset_add hUF (Finset.add_subset_add hUF hUF)))
  obtain ⟨x,hx,hxE⟩ := large_scale_angular_point T N A U g (hUF.trans hFA) hU hW hWw hd hrank hUc
    (htransfer _ _ (Nat.cast_nonneg _) hP)
    (fun s h c' C hC hball => hc s h c' C (hC.trans hUF) hball)
    (htr.trans (htransfer _ _ (Nat.cast_nonneg _) hs)) hu hB (htransfer _ _ (by positivity) hcharge) n
  refine ⟨x,hUF hx,fun E hE => (hxE E hE).trans ?_⟩
  have hratio : (A.card:ℝ)/U.card ≤ A.card*V.card/(F.card:ℝ) := by
    rw [div_le_div_iff₀ huc hf]
    exact (mul_le_mul_of_nonneg_left hbig (Nat.cast_nonneg A.card)).trans_eq (by ring)
  have ha : (0:ℝ) < A.card := Nat.cast_pos.mpr (hne.mono hFA).card_pos
  have hlog := Real.log_le_log (div_pos ha huc) hratio
  gcongr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def realExtension {d : ℕ} (L : (Fin d → ℤ) →+ Plane) : (Fin d → ℝ) →ₗ[ℝ] ℂ where
  toFun x := ∑ i, x i • planeIso.symm (L (Pi.single i 1))
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum,mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coord_realExtension {d : ℕ} (L : (Fin d → ℤ) →+ Plane) : coord (realExtension L) = L := by
  classical
  apply AddMonoidHom.ext
  intro z
  have hz : (∑ i : Fin d, z i • (Pi.single i (1:ℤ) : Fin d → ℤ)) = z := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  change planeIso (∑ i, (z i:ℝ) • planeIso.symm (L (Pi.single i 1))) = L z
  conv_rhs => rw [← hz,map_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Int.cast_smul_eq_zsmul ℝ,map_zsmul,map_zsmul,planeIso.apply_symm_apply]
end Diameter100.Directions
namespace Diameter100.Directions
open scoped Classical Pointwise
open Scales Diameter100.Dyadic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem angular_log_bound {q d : ℕ} (hq : 2048 ≤ q) (hd : (d:ℝ) ≤ Real.log q)
    {ρ u B : ℝ} (hρ : ρ ≤ 2*Real.log q) (hu : 0 ≤ u) (hB : B ≤ u*q) :
    50*u*(2*(depthStride q:ℝ)*ρ+scaleLimit ((q^2)^2)+(depthStride q:ℝ)*(d+1))+
      60*B*(d+1)/q ≤ 6000000*u*(1+Real.log q)^2 := by
  let t := 1+Real.log q
  have hq' : (0:ℝ) < q := by exact_mod_cast (show 0<q by omega)
  have hlog := Real.log_natCast_nonneg q
  have ht : 1 ≤ t := by dsimp only [t]; linarith
  have hstr := stride_bound q
  dsimp only [stride] at hstr
  push_cast at hstr
  have hb : (depthStride q:ℝ) ≤ 6*t := by dsimp only [depthStride,t]; push_cast; linarith only [hstr]
  have hd' : (d:ℝ)+1 ≤ t := by dsimp only [t]; linarith only [hd]
  have hρ' : ρ ≤ 2*t := by dsimp only [t]; linarith only [hρ]
  have hΦ : scaleLimit ((q^2)^2) ≤ 102400*t^2 := by
    unfold scaleLimit
    push_cast
    rw [Real.log_pow,Real.log_pow]
    have h₁ : 2*((2:ℝ)*(2*Real.log q))+1 ≤ 8*t := by dsimp only [t]; linarith
    have h₂ : 13+50*((2:ℝ)*(2*Real.log q)) ≤ 200*t := by dsimp only [t]; linarith
    calc
      _ ≤ 64*(8*t)*(200*t) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 64)) ?_ (by positivity) (by positivity)
        · exact_mod_cast h₁
        · exact_mod_cast h₂
      _ = _ := by ring
  have hcost : 2*(depthStride q:ℝ)*ρ ≤ 24*t^2 := calc
    _ ≤ 2*(depthStride q:ℝ)*(2*t) := mul_le_mul_of_nonneg_left hρ' (by positivity)
    _ ≤ 2*(6*t)*(2*t) := by gcongr
    _ = _ := by ring
  have hdim : (depthStride q:ℝ)*(d+1) ≤ 6*t^2 := calc
    _ ≤ (6*t)*t := by gcongr
    _ = _ := by ring
  have hcap : 60*B*((d:ℝ)+1)/q ≤ 60*u*t^2 := by
    apply (div_le_iff₀ hq').mpr
    calc
      _ ≤ 60*(u*q)*t := by
        apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ) ≤ 60)) (by positivity : 0 ≤ (d:ℝ)+1)).trans
        gcongr
      _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg hu hq'.le) (show 0 ≤ t^2-t by nlinarith only [ht,sq_nonneg (t-1)])]
  change _ ≤ 6000000*u*t^2
  nlinarith only [hcap,mul_le_mul_of_nonneg_left (add_le_add (add_le_add hcost hΦ) hdim) (mul_nonneg (by norm_num : (0:ℝ) ≤ 50) hu),mul_nonneg hu (sq_nonneg t)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem angular_point_of_gap_cover (A F : Finset Plane) (g : Shift) {q d : ℕ} (hq : 2048 ≤ q)
    (hFA : F ⊆ A) (hne : F.Nonempty) (N : Fin d → ℕ) (L : (Fin d → ℤ) →+ Plane) (V : Finset Plane)
    (hrank : (d:ℝ) ≤ Real.log q) (hP : ((prog L N 1).card:ℝ) ≤ q*F.card)
    (hV : (V.card:ℝ) ≤ q) (hsource : F ⊆ V+prog L N 2)
    (hsize : (A.card:ℝ) ≤ q*F.card) (hc : ∀ s, 1 ≤ s → DiskCap F s (q*s))
    (hs : ((F+(F+F)).card:ℝ) ≤ q*F.card) {l u B : ℝ}
    (hl : 1 ≤ l*q) (hu : 0 ≤ u) (hB : 0 ≤ B) (hBu : B ≤ u*q) (n : ℕ) :
    ∃ x ∈ F, ∀ E : Finset ℕ, (∀ i ∈ E, depthStride q < i ∧ i ≤ n+depthStride q ∧
      l*(2:ℝ)^i ≤ (cell A g i (address g i x)).card ∧
      ((cell A g i (address g i x)).card:ℝ) ≤ u*(2:ℝ)^i) →
      angularCost A g x E B ≤ 6000000*u*(1+Real.log q)^2 := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0<q by omega)
  have hq4 : (4:ℝ) ≤ q := by exact_mod_cast (show 4 ≤ q by omega)
  have hf : (0:ℝ) < F.card := Nat.cast_pos.mpr hne.card_pos
  have ha : (0:ℝ) < A.card := Nat.cast_pos.mpr (hne.mono hFA).card_pos
  have hqs : q ≤ q^2 := Nat.le_self_pow (by decide : 2 ≠ 0) q
  have hqr : (q:ℝ) ≤ ((q^2:ℕ):ℝ) := by exact_mod_cast hqs
  have hl0 : 0 ≤ l := by by_contra! hh; linarith only [hl,mul_neg_of_neg_of_pos hh hq0]
  have hlq := Real.log_le_sub_one_of_pos (show (0:ℝ)<q/4 by positivity)
  rw [Real.log_div hq0.ne' (by norm_num)] at hlq
  have hl4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  have hq16 : (16:ℝ) ≤ q := by exact_mod_cast (show 16 ≤ q by omega)
  have hr : 4+2*d ≤ q := by
    have hh : (4:ℝ)+2*d ≤ q := by linarith only [hlq,hl4,hrank,hq16]
    exact_mod_cast hh
  have htwo (a : ℝ) (h : a ≤ q*F.card) : a*V.card ≤ ((q^2:ℕ):ℝ)*F.card := by
    calc
      _ ≤ (q*F.card)*(q:ℝ) := mul_le_mul h hV (Nat.cast_nonneg _) (by positivity)
      _ = _ := by push_cast; ring
  have hcharge : 4*(A.card:ℝ)*V.card ≤ l*((q^2:ℕ):ℝ)^2*F.card := calc
    _ ≤ 4*(((q^2:ℕ):ℝ)*F.card) := by linarith only [htwo _ hsize]
    _ ≤ (l*q)*(q^3*F.card) := by
      have hq3 : ((q^2:ℕ):ℝ)*4 ≤ (q:ℝ)^3 := by push_cast; nlinarith only [mul_le_mul_of_nonneg_right hq4 (sq_nonneg (q:ℝ))]
      calc
        _ ≤ 1*((q:ℝ)^3*F.card) := by nlinarith only [mul_le_mul_of_nonneg_right hq3 hf.le]
        _ ≤ _ := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = _ := by push_cast; ring
  have hsourceT := hsource
  rw [← coord_realExtension L] at hsourceT hP
  obtain ⟨x,hx,hcost⟩ := large_scale_angular_cover (realExtension L) N A F V g hFA hne hq hqs hr
    (hrank.trans (Real.log_le_log hq0 hqr)) hsourceT (htwo _ hP)
    (fun s hh c U hU hball => (hc s hh c U hU hball).trans (mul_le_mul_of_nonneg_right hqr (by linarith)))
    (htwo _ hs) hl0 hu hB hcharge n
  refine ⟨x,hx,fun E hE => (hcost E hE).trans (angular_log_bound hq hrank ?_ hu hBu)⟩
  obtain ⟨y,hy⟩ := hne
  obtain ⟨v,hv,_,_,_⟩ := Finset.mem_add.mp (hsource hy)
  have hv' : (0:ℝ) < V.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v,hv⟩)
  have hh : A.card*V.card/(F.card:ℝ) ≤ (q:ℝ)^2 :=
    (div_le_iff₀ hf).mpr (by simpa only [Nat.cast_pow] using htwo _ hsize)
  exact (Real.log_le_log (div_pos (mul_pos ha hv') hf) hh).trans_eq (by rw [Real.log_pow]; norm_num)
end Diameter100.Directions
namespace Diameter100.Directions
open scoped Classical Pointwise
open Scales Diameter100.Dyadic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem angular_point_of_progression (A F : Finset Plane) (g : Shift) {q d : ℕ} {K : ℝ}
    (hq : 2048 ≤ q) (hFA : F ⊆ A) (hne : F.Nonempty) (hK : 1 ≤ K)
    (hdiff : ((F-F).card:ℝ) ≤ K*F.card) (hKq : K^4 ≤ (q:ℝ))
    (N : Fin d → ℕ) (L : (Fin d → ℤ) →+ Plane) (hrank : (d:ℝ) ≤ Real.log q)
    (hP : prog L N 1 ⊆ 2 • F - 2 • F)
    (hlarge : K^5*F.card ≤ q*(prog L N 1).card)
    (hsize : (A.card:ℝ) ≤ q*F.card) (hc : ∀ s, 1 ≤ s → DiskCap F s (q*s))
    {l u B : ℝ} (hl : 1 ≤ l*q) (hu : 0 ≤ u) (hB : 0 ≤ B) (hBu : B ≤ u*q) (n : ℕ) :
    ∃ x ∈ F, ∀ E : Finset ℕ, (∀ i ∈ E, depthStride q < i ∧ i ≤ n+depthStride q ∧
      l*(2:ℝ)^i ≤ (cell A g i (address g i x)).card ∧
      ((cell A g i (address g i x)).card:ℝ) ≤ u*(2:ℝ)^i) →
      angularCost A g x E B ≤ 6000000*u*(1+Real.log q)^2 := by
  obtain ⟨V,hV,hcover⟩ := progression_shifts F hne hdiff N L hP hlarge
  have hp : ((prog L N 1).card:ℝ) ≤ q*F.card :=
    (Nat.cast_le.mpr (Finset.card_le_card hP)).trans ((difference_growth F hne hdiff 2 2).trans
      (mul_le_mul_of_nonneg_right hKq (Nat.cast_nonneg _)))
  have h3 := (pow_le_pow_right₀ hK (by decide : 3 ≤ 4)).trans hKq
  exact angular_point_of_gap_cover A F g hq hFA hne N L V hrank hp hV hcover hsize hc
    ((triple_bound F F (Finset.Subset.refl _) hne hdiff).trans
      (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _))) hl hu hB hBu n
end Diameter100.Directions
namespace Diameter100.LocalList
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weighted_excess {ι : Type*} (B : Finset ι) (f w : ι → ℝ) {a e M : ℝ}
    (hM : 0 ≤ M) (hw : ∀ b ∈ B, 0 ≤ w b ∧ w b ≤ M)
    (h : ∀ T ⊆ B, (∑ b ∈ T, f b) ≤ a*T.card+e) :
    (∑ b ∈ B, w b*f b) ≤ a*(∑ b ∈ B, w b)+M*e := by
  classical
  let T := B.filter fun b => a < f b
  have hs : T ⊆ B := Finset.filter_subset ..
  have ht : (∑ b ∈ T, (f b-a)) ≤ e := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    linarith only [h T hs]
  have he : ∑ b ∈ B, (if b ∈ T then f b-a else 0) = ∑ b ∈ T, (f b-a) := by
    rw [← Finset.sum_filter]
    congr 1
    exact Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hs)
  calc
    _ ≤ ∑ b ∈ B, (a*w b+M*(if b ∈ T then f b-a else 0)) := by
      apply Finset.sum_le_sum
      intro b hb
      by_cases hh : b ∈ T
      · rw [ite_eq_left hh]
        have hf := (Finset.mem_filter.mp hh).2
        nlinarith only [mul_le_mul_of_nonneg_right (hw b hb).2 (sub_nonneg.mpr hf.le)]
      rw [ite_eq_right hh,mul_zero,add_zero,mul_comm a]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt (fun h' => hh (Finset.mem_filter.mpr ⟨hb,h'⟩))) (hw b hb).1
    _ = a*(∑ b ∈ B, w b)+M*∑ b ∈ T, (f b-a) := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,he]
    _ ≤ _ := by gcongr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def slope (C m : ℕ) := 2*(max 1 m+1)+(C+6)*m
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def remainder (C m K k N : ℕ) :=
  (2*(94*k+1))^121*(2*(K+1)*N+(C*m^3+2*K*(N/k)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Joined (E : Finset Link) (r b : Label) : Prop := (r,b) ∈ E ∨ (b,r) ∈ E
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem joined_match {A : Finset Plane} (hs : Separated A) {z : Circle} {E : Finset Link}
    (he : Ready (A ×ˢ A) z E) {r b : Label} (h : Joined E r b) : Match b r := by
  rcases h with h | h
  · exact (he.matches hs h).symm
  exact he.matches hs h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem joined_close {A : Finset Plane} {z : Circle} {E : Finset Link}
    (he : Ready (A ×ˢ A) z E) {r b : Label} (h : Joined E r b) :
    dist (mark (rot z) b) (mark (rot z) r) ≤ 1/4 := by
  rcases h with h | h
  · exact (dist_comm (mark (rot z) b) (mark (rot z) r)).le.trans (he.2 (r,b) h)
  exact he.2 (b,r) h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem joined_regular {A : Finset Plane} {z : Circle} {E : Finset Link} {H : ℝ}
    (he : Network (A ×ˢ A) z H E) {r b : Label} (h : Joined E r b) :
    Regular (A ×ˢ A) (mark (rot z)) H b := by
  rcases h with h | h
  · exact he.2 _ h _ (Or.inr rfl)
  exact he.2 _ h _ (Or.inl rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem joined_phase_inj {A : Finset Plane} (hs : Separated A) {z : Circle} {E : Finset Link}
    (he : Ready (A ×ˢ A) z E) {r b c : Label} (hb : Joined E r b) (hc : Joined E r c)
    (hh : proper b r = proper c r) : b = c := by
  rcases hb with hb | hb <;> rcases hc with hc | hc
  · have hh' := (he.matches hs hb).proper_swap.symm.trans (hh.trans (he.matches hs hc).proper_swap)
    exact congrArg Prod.snd (he.1.inj _ hb _ hc r (Or.inl rfl) (Or.inl rfl) hh')
  · have hh' := (he.matches hs hb).proper_swap.symm.trans hh
    have hp := he.1.inj _ hb _ hc r (Or.inl rfl) (Or.inr rfl) hh'
    exact ((he.matches hs hb).ne (congrArg Prod.snd hp).symm).elim
  · have hh' := hh.trans (he.matches hs hc).proper_swap
    have hp := he.1.inj _ hb _ hc r (Or.inr rfl) (Or.inl rfl) hh'
    exact ((he.matches hs hb).ne (congrArg Prod.fst hp)).elim
  exact congrArg Prod.fst (he.1.inj _ hb _ hc r (Or.inr rfl) (Or.inr rfl) hh)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def row (A : Finset Plane) (E : Circle → Finset Link) (I : Finset Motion)
    (D : ℝ) (r : Label) (z : Circle) : Finset Label :=
  (A ×ˢ A).filter fun b => Joined (E z) r b ∧ D ≤ dist b.1 r.1 ∧ motion true b r ∉ I
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def partners (A : Finset Plane) (R : Finset Label) (E : Circle → Finset Link)
    (I : Finset Motion) (D : ℝ) : Finset Label :=
  (A ×ˢ A).filter fun b => ∃ r ∈ R, ∃ z, b ∈ row A E I D r z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mark_bound (z : Circle) (a r : Label) :
    dist (mark (rot z) r) (mark (rot z) a) ≤ dist r.1 a.1+dist r.2 a.2 := by
  simpa [mark,(rot_isometry z).dist_eq,add_comm] using
    (dist_sub_sub_le (r.2) (rot z r.1) (a.2) (rot z a.1))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem partner_range {a b r : Label} {s D : ℝ} (hD : 2*s ≤ D)
    (hr : dist r.1 a.1 ≤ s) (hb : D ≤ dist b.1 r.1) :
    D/2 ≤ dist b.1 a.1 ∧ dist b.1 a.1 ≤ 2*dist b.1 r.1 := by
  constructor <;> linarith only [dist_triangle b.1 r.1 a.1,dist_triangle b.1 a.1 r.1,dist_comm a.1 r.1,hD,hr,hb]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal_partners (A : Finset Plane) (R : Finset Label) (E : Circle → Finset Link)
    (I : Finset Motion) (a : Label) {D s H : ℝ} (hs : 1 ≤ s) (hD : 2*s ≤ D) (hH : 0 ≤ H)
    (hR : ∀ r ∈ R, dist r.1 a.1 ≤ s ∧ dist r.2 a.2 ≤ s)
    (hE : ∀ z, Network (A ×ˢ A) z H (E z)) :
    (∑ b ∈ partners A R E I D, 1/dist b.1 a.1) ≤ 900*H*s := by
  apply far_partners (A ×ˢ A) _ (Finset.filter_subset ..) a s H hs hH
  · intro b hb
    obtain ⟨r,hr,z,hb⟩ := (Finset.mem_filter.mp hb).2
    have hh := (Finset.mem_filter.mp hb).2
    have hp := (partner_range hD (hR r hr).1 hh.2.1).1
    linarith
  intro b hb
  obtain ⟨r,hr,z,hb⟩ := (Finset.mem_filter.mp hb).2
  have hh := (Finset.mem_filter.mp hb).2
  refine ⟨z,joined_regular (hE z) hh.1,?_⟩
  have h₁ := joined_close (hE z).1 hh.1
  have h₂ := mark_bound z a r
  linarith only [dist_triangle (mark (rot z) b) (mark (rot z) r) (mark (rot z) a),h₁,h₂,(hR r hr).1,(hR r hr).2,hs]
end Diameter100.LocalList
namespace Diameter100.LocalList
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_columns {α β : Type*} [DecidableEq α] (R : Finset α) (B : Finset β)
    (V : β → Finset α) (w : β → ℝ) (hV : ∀ b ∈ B, V b ⊆ R) :
    (∑ r ∈ R, ∑ b ∈ B.filter (fun b => r ∈ V b), w b) = ∑ b ∈ B, w b*(V b).card := by
  classical
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm (w b)]
  rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (hV b hb)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def poor (A : Finset Plane) (R : Finset Label) (E : Circle → Finset Link)
    (I : Finset Motion) (D : ℝ) (b : Label) :=
  R.filter fun r => (∃ z, b ∈ row A E I D r z) ∧ (carried R false (motion false b r)).card ≤ 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem poor_selected (A : Finset Plane) (R : Finset Label) (E : Circle → Finset Link)
    (m : ℕ) (hm : 0 < m) (D : ℝ) (hs : Separated A) (hE : ∀ z, Ready (A ×ˢ A) z (E z))
    (B : Finset Label) :
    Cutting.Selected R B (poor A R E (motionList R true (m+1)) D) m := by
  let I := motionList R true ((m:ℝ)+1)
  have hget (b r : Label) (hr : r ∈ poor A R E I D b) :
      Match b r ∧ motion true b r ∉ I := by
    obtain ⟨⟨z,hz⟩,_⟩ := (Finset.mem_filter.mp hr).2
    have hz' := (Finset.mem_filter.mp hz).2
    exact ⟨joined_match hs (hE z) hz'.1,hz'.2.2⟩
  refine ⟨fun _ _ => Finset.filter_subset ..,fun b _ r hr => (Contacts.contact_iff ..).mpr (hget b r hr).1.2,
    fun b _ r hr => (hget b r hr).1.ne,fun _ _ _ hr => (Finset.mem_filter.mp hr).2.2,?_⟩
  intro b _ r hr
  have hn := (hget b r hr).2
  have hm' : 2 ≤ (m:ℝ)+1 := by exact_mod_cast (show 2 ≤ m+1 by omega)
  have hh : ¬ ((m:ℝ)+1 ≤ (carried R true (motion true b r)).card) := fun h =>
    hn ((mem_motionList hm').mpr h)
  exact Nat.le_of_lt_succ (by exact_mod_cast lt_of_not_ge hh)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem row_envelope (A : Finset Plane) (R : Finset Label) (E : Circle → Finset Link)
    (I : Finset Motion) (a r : Label) (hrR : r ∈ R) {D s : ℝ}
    (hs : 1 ≤ s) (hD : 2*s ≤ D) (hr : dist r.1 a.1 ≤ s)
    (hcell : ∀ t ∈ R, dist t.1 a.1 ≤ s)
    (hsep : Separated A) (hE : ∀ z, Ready (A ×ˢ A) z (E z)) :
    weight (row A E I D r) ≤
      (∑ _g ∈ (motionList R false 2).filter (fun g => r ∈ carried R false g), 5*(1/(4*D)))+
      ∑ b ∈ (partners A R E I D).filter (fun b => r ∈ poor A R E I D b), 5*(1/dist b.1 a.1) := by
  classical
  let B := partners A R E I D
  let G := (motionList R false 2).filter (fun g => r ∈ carried R false g)
  let T := B.filter (fun b => r ∈ poor A R E I D b)
  let center := Sum.elim (fun g : Motion => g.1) (fun b : Label => proper b r)
  let rad := Sum.elim (fun _ : Motion => 1/(4*D)) (fun b : Label => 1/dist b.1 a.1)
  let large := fun b => 2 ≤ (carried R false (motion false b r)).card
  let f : Label → Motion ⊕ Label := fun b => if large b then Sum.inl (motion false b r) else Sum.inr b
  have hD0 : 0 < D := by linarith
  have hbpos (b : Label) (hb : b ∈ B) : 0 < dist b.1 a.1 := by
    obtain ⟨t,ht,z,hb⟩ := (Finset.mem_filter.mp hb).2
    have hp := (partner_range hD (hcell t ht) (Finset.mem_filter.mp hb).2.2.1).1
    linarith
  have hfst (b : Label) : (motion false b r).1 = proper b r := rfl
  have hh := arc_envelope (row A E I D r) (G.disjSum T) center rad (by
    intro i hi
    cases i with
    | inl g => dsimp only [rad,Sum.elim]; positivity
    | inr b => exact one_div_pos.mpr (hbpos b (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hi)).1)) (by
    intro z
    refine ⟨f,?_,?_⟩
    · intro b hb c hc he
      by_cases h₁ : large b <;> by_cases h₂ : large c <;> simp [f,h₁,h₂] at he
      · exact joined_phase_inj hsep (hE z) (Finset.mem_filter.mp hb).2.1 (Finset.mem_filter.mp hc).2.1 (congrArg Prod.fst he)
      exact he
    intro b hb
    have hh := (Finset.mem_filter.mp hb).2
    have hmatch := joined_match hsep (hE z) hh.1
    have hclose := joined_close (hE z) hh.1
    rw [hmatch.displacement] at hclose
    have hbp : b ∈ B := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1,r,hrR,z,hb⟩
    by_cases h : large b
    · simp only [f,ite_eq_left h,Finset.inl_mem_disjSum,center,rad,Sum.elim_inl,hfst]
      refine ⟨Finset.mem_filter.mpr ⟨(mem_motionList (by norm_num : (2:ℝ) ≤ 2)).mpr (by exact_mod_cast h),
        mem_carried.mpr ⟨hrR,(hmatch.carried_by false).2⟩⟩,?_⟩
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [hclose,mul_le_mul_of_nonneg_left hh.2.1 (dist_nonneg (x:=z) (y:=proper b r))]
    simp only [f,ite_eq_right h,Finset.inr_mem_disjSum,center,rad,Sum.elim_inr]
    refine ⟨Finset.mem_filter.mpr ⟨hbp,Finset.mem_filter.mpr ⟨hrR,⟨z,hb⟩,?_⟩⟩,?_⟩
    · dsimp only [large] at h; omega
    apply (le_div_iff₀ (hbpos b hbp)).mpr
    have hlen := (partner_range hD hr hh.2.1).2
    nlinarith only [hclose,mul_le_mul_of_nonneg_left hlen (dist_nonneg (x:=z) (y:=proper b r))])
  simpa only [Finset.sum_disjSum,rad,Sum.elim_inl,Sum.elim_inr,G,T,B] using hh
end Diameter100.LocalList
namespace Diameter100.LocalList
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem far_weight_of_counts : ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ), 0 < m →
    ∀ (A X Y : Finset Plane) (R : Finset Label) (E : Circle → Finset Link) (a : Label) {D s H : ℝ}
      (p q : ℕ),
    (∀ B ⊆ A ×ˢ A, ∀ V : Label → Finset Label, Cutting.Selected R B V m →
      (∑ b ∈ B, (V b).card) ≤ p*B.card+q) →
    Separated A → R ⊆ X ×ˢ Y → 1 ≤ s → 2*s ≤ D → 0 ≤ H →
    (∀ r ∈ R, dist r.1 a.1 ≤ s ∧ dist r.2 a.2 ≤ s) → (∀ z, Network (A ×ˢ A) z H (E z)) →
    (∑ r ∈ R, weight (row A E (motionList R true (m+1)) D r)) ≤
      4500*(p:ℝ)*H*s+(c*(X.card+Y.card)*R.card+10*(q:ℝ))/D := by
  classical
  obtain ⟨c,hc,hmass⟩ := MotionIncidence.incidence_mass
  refine ⟨5*c/4,by positivity,?_⟩
  intro m hm A X Y R E a D s H p q hcount hsep hXY hs hD hH hcell hE
  let I := motionList R true ((m:ℝ)+1)
  let B := partners A R E I D
  let G := motionList R false 2
  let V := poor A R E I D
  let w := fun b : Label => 1/dist b.1 a.1
  have hD0 : 0 < D := by linarith
  have hp (b : Label) (hb : b ∈ B) : 0 ≤ w b ∧ w b ≤ 2/D := by
    obtain ⟨r,hr,z,hb⟩ := (Finset.mem_filter.mp hb).2
    have hh := (partner_range hD (hcell r hr).1 (Finset.mem_filter.mp hb).2.2.1).1
    have hpos : 0 < dist b.1 a.1 := by linarith
    refine ⟨by dsimp only [w]; positivity,(div_le_div_iff₀ hpos hD0).mpr (by linarith only [hh])⟩
  have hnet := fun z => (hE z).1
  have hsel : Cutting.Selected R B V m := poor_selected A R E m hm D hsep hnet B
  have hiso := weighted_excess B (fun b => ((V b).card:ℝ)) w (a:=(p:ℝ)) (e:=(q:ℝ)) (by positivity : 0 ≤ 2/D) hp (by
    intro T hT
    have hh := hcount T (hT.trans (Finset.filter_subset ..)) V
      (hsel.restrict (Finset.Subset.refl _) hT (fun _ _ => Finset.Subset.refl _) (fun b hb => hsel.sub b (hT hb)))
    exact_mod_cast hh)
  have hrec : (∑ b ∈ B, w b) ≤ 900*H*s := reciprocal_partners A R E I a hs hD hH hcell hE
  have hsmall := hiso.trans (add_le_add (mul_le_mul_of_nonneg_left hrec (Nat.cast_nonneg p)) (le_refl _))
  have hrich := hmass X Y R hXY false G (fun g hg => by
    exact_mod_cast (mem_motionList (by norm_num : (2:ℝ) ≤ 2)).mp hg)
  have hsum := Finset.sum_le_sum (fun r (hr : r ∈ R) => row_envelope A R E I a r hr hs hD (hcell r hr).1
    (fun t ht => (hcell t ht).1) hsep hnet)
  rw [Finset.sum_add_distrib] at hsum
  have h₁ := sum_columns R G (carried R false) (fun _ => 5*(1/(4*D))) (fun _ _ _ hr => (mem_carried.mp hr).1)
  have h₂ := sum_columns R B V (fun b => 5*w b) (fun b hb => hsel.sub b hb)
  rw [h₁,h₂,← Finset.mul_sum] at hsum
  apply hsum.trans
  have hsm : (∑ b ∈ B, 5*w b*(V b).card) = 5*∑ b ∈ B, w b*(V b).card := by
    simp only [Finset.mul_sum,mul_assoc]
  rw [hsm]
  calc
    _ ≤ 5*(1/(4*D))*(c*(X.card+Y.card)*R.card)+
        5*((p:ℝ)*(900*H*s)+(2/D)*(q:ℝ)) :=
      (add_le_add) (mul_le_mul_of_nonneg_left hrich (by positivity)) (mul_le_mul_of_nonneg_left hsmall (by norm_num))
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem far_weight : ∃ c : ℝ, 0 < c ∧ ∀ {C m K k : ℕ}, Klein.Balanced C → 0 < m → 0 < k →
    ∀ (A X Y : Finset Plane) (R : Finset Label) (E : Circle → Finset Link) (a : Label) {D s H : ℝ},
    Separated A → R ⊆ X ×ˢ Y → R.card/k ≤ m^2 → Contacts.ConicCap A K →
    1 ≤ s → 2*s ≤ D → 0 ≤ H → (∀ r ∈ R, dist r.1 a.1 ≤ s ∧ dist r.2 a.2 ≤ s) →
    (∀ z, Network (A ×ˢ A) z H (E z)) →
    (∑ r ∈ R, weight (row A E (motionList R true (m+1)) D r)) ≤
      4500*(slope C m:ℝ)*H*s+
        (c*(X.card+Y.card)*R.card+10*(remainder C m K k R.card:ℝ))/D := by
  obtain ⟨c,hc,hh⟩ := far_weight_of_counts
  refine ⟨c,hc,?_⟩
  intro C m K k hbal hm hk A X Y R E a D s H hsep hXY hsize hK
  apply hh m hm A X Y R E a (slope C m) (remainder C m K k R.card) _ hsep hXY
  intro B hB V hv
  exact Klein.isolation_of_balanced hbal hm hk A R B V hB hsize hv hK
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem heavy_labels {α : Type*} (R : Finset α) (w : α → ℝ) {δ e : ℝ}
    (hδ : 0 < δ) (hw : ∀ r ∈ R, 0 ≤ w r) (hsum : ∑ r ∈ R, w r ≤ δ*e) :
    ((R.filter fun r => δ < w r).card:ℝ) ≤ e := by
  let T := R.filter fun r => δ < w r
  apply le_of_mul_le_mul_left (a:=δ) _ hδ
  calc
    _ = ∑ _r ∈ T, δ := by simp [T,mul_comm]
    _ ≤ ∑ r ∈ T, w r := Finset.sum_le_sum fun r hr => (Finset.mem_filter.mp hr).2.le
    _ ≤ ∑ r ∈ R, w r := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun r hr _ => hw r hr)
    _ ≤ _ := hsum
end Diameter100.LocalList
namespace Diameter100.LocalList
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem list_budget {P m C K N U s : ℕ} (hP : 65536 ≤ P) (hm : 0 < m) (hs : s = P^12*m)
    (hC : C ≤ P) (hK : K ≤ P*s) (hN : N ≤ P^2*s^2) (hU : U ≤ P*s) :
    N/P^26 ≤ m^2 ∧ 2*P^4*(9000*slope C m*P*s) ≤ s^2 ∧
    16*P^4*(P*U*N+10*remainder C m K (P^26) N) ≤ s^3*P^4096 := by
  have hp : 1 ≤ P := by omega
  have hmp : m ≤ s := by rw [hs]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hs1 : 1 ≤ s := by omega
  have hslope : slope C m ≤ 2*P*m := by
    dsimp only [slope]
    rw [max_eq_right hm]
    have hc : C+10 ≤ 2*P := by omega
    nlinarith only [Nat.mul_le_mul_right m hc,hm]
  have hfirst : N/P^26 ≤ m^2 := by
    apply (Nat.div_le_div_right (c:=P^26) hN).trans
    rw [hs,show P^2*(P^12*m)^2 = m^2*P^26 by ring,Nat.mul_div_cancel _ (by positivity)]
  have hsecond : 2*P^4*(9000*slope C m*P*s) ≤ s^2 := calc
    _ ≤ 2*P^4*(9000*(2*P*m)*P*s) := by gcongr
    _ = (36000*P^6*m)*s := by ring
    _ ≤ (P^6*P^6*m)*s := by gcongr; exact (show 36000 ≤ P by omega).trans (Nat.le_self_pow (by decide) _)
    _ = s^2 := by rw [hs]; ring
  refine ⟨hfirst,hsecond,?_⟩
  have hbase : 2*(94*P^26+1) ≤ P^27 := calc
    _ ≤ 190*P^26 := by have h : 1 ≤ P^26 := Nat.one_le_pow _ _ hp; omega
    _ ≤ P*P^26 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  have hsK : K+1 ≤ 2*(P*s) := by have := Nat.mul_pos hp hs1; omega
  have hterm : 2*(K+1)*N+(C*m^3+2*K*(N/P^26)) ≤ P^4*s^3 := calc
    _ ≤ 2*(2*(P*s))*(P^2*s^2)+((P^3)*s^3+2*(P*s)*(P^2*s^2)) := by
      gcongr
      · exact hC.trans (Nat.le_self_pow (by decide) P)
      · exact (Nat.div_le_self ..).trans hN
    _ = 7*P^3*s^3 := by ring
    _ ≤ P*P^3*s^3 := by gcongr; omega
    _ = _ := by ring
  have hrem : remainder C m K (P^26) N ≤ P^3271*s^3 := calc
    _ ≤ (P^27)^121*(P^4*s^3) := Nat.mul_le_mul (Nat.pow_le_pow_left hbase _) hterm
    _ = _ := by ring
  have hprod : P*U*N ≤ P^3271*s^3 := calc
    _ ≤ P*(P*s)*(P^2*s^2) := by gcongr
    _ = P^4*s^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by decide : 4 ≤ 3271))
  calc
    _ ≤ 16*P^4*(P^3271*s^3+10*(P^3271*s^3)) := by gcongr
    _ = 176*P^3275*s^3 := by ring
    _ ≤ P*P^3275*s^3 := by gcongr; omega
    _ = s^3*P^3276 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide : 3276 ≤ 4096))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem row_antitone (A : Finset Plane) (E : Circle → Finset Link) {I J : Finset Motion}
    (hh : I ⊆ J) (D : ℝ) (r : Label) : weight (row A E J D r) ≤ weight (row A E I D r) := by
  apply angleMean.mono (Bnd.count (S:=A ×ˢ A) (fun _ => Finset.filter_subset ..))
    (Bnd.count (S:=A ×ˢ A) (fun _ => Finset.filter_subset ..))
  intro z
  apply Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro b hb
  obtain ⟨hA,hE,hD,hg⟩ := Finset.mem_filter.mp hb
  exact Finset.mem_filter.mpr ⟨hA,hE,hD,fun h => hg (hh h)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem row_nonneg (A : Finset Plane) (E : Circle → Finset Link) (I : Finset Motion)
    (D : ℝ) (r : Label) : 0 ≤ weight (row A E I D r) :=
  angleMean.lower (Bnd.count (S:=A ×ˢ A) (fun _ => Finset.filter_subset ..)) (fun _ => Nat.cast_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem list_mono {S T : Finset Label} (h : S ⊆ T) (q : Bool) {v : ℝ} (hv : 2 ≤ v) :
    motionList S q v ⊆ motionList T q v := fun g hg => (mem_motionList hv).mpr
      (((mem_motionList hv).mp hg).trans (Nat.cast_le.mpr (Finset.card_le_card (carried_mono h q g))))
end Diameter100.LocalList
namespace Diameter100.LocalList
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem list_size {P m s : ℕ} (hP : 65536 ≤ P) (hm : 0 < m) (hs : s = P^12*m)
    (S : Finset Label) (Z : Finset Plane) (hSZ : S ⊆ Z ×ˢ Z) (hZ : Z.card ≤ P^4097*s) :
    (motionList S true (m+1)).card ≤ P^16500*s := by
  let I := motionList S true ((m:ℝ)+1)
  have hv : 2 ≤ (m:ℝ)+1 := by exact_mod_cast (show 2 ≤ m+1 by omega)
  have hb : I.card*(m+1)^3 ≤ 21632*Z.card^4 := by
    have hh : (I.card:ℝ)*((m:ℝ)+1)^3 ≤ 21632*(Z.card:ℝ)^4 := motionList_bound hSZ true hv
    exact_mod_cast hh
  apply Nat.le_of_mul_le_mul_right (c:=m^3) _ (by positivity)
  calc
    _ ≤ I.card*(m+1)^3 := by gcongr; omega
    _ ≤ 21632*Z.card^4 := hb
    _ ≤ P*(P^4097*s)^4 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hZ 4)
    _ = (P^16425*s)*m^3 := by rw [hs]; ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_right
      exact Nat.pow_le_pow_right (by omega) (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def farDistance (P s : ℕ) : ℝ := (s:ℝ)*(P:ℝ)^4096/8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem polynomial_list {C : ℕ} (hbal : Klein.Balanced C) :
    ∃ P₀ : ℕ, ∀ {P m K s : ℕ}, P₀ ≤ P → 0 < m → s = P^12*m →
    ∀ (A X Y Z : Finset Plane) (R S : Finset Label) (E : Circle → Finset Link) (a : Label) {H : ℝ},
    Separated A → R ⊆ X ×ˢ Y → R ⊆ S → S ⊆ Z ×ˢ Z → Z.card ≤ P^4097*s →
    X.card+Y.card ≤ P*s → s^2 ≤ P^2*R.card → Contacts.ConicCap A K → K ≤ P*s →
    0 ≤ H → H ≤ P → (∀ r ∈ R, dist r.1 a.1 ≤ 2*s ∧ dist r.2 a.2 ≤ 2*s) →
    (∀ z, Network (A ×ˢ A) z H (E z)) →
    ∃ I : Finset Motion, I.card ≤ P^16500*s ∧
      (∀ T ⊆ S, ∀ g, m < (carried T true g).card → g ∈ I) ∧
      ∃ W ⊆ R, (W.card:ℝ) ≤ R.card/(P:ℝ) ∧
        ∀ r ∈ R, r ∉ W → weight (row A E I (farDistance P s) r) ≤ 1/(P:ℝ) := by
  classical
  obtain ⟨c,hc,hfar⟩ := far_weight
  obtain ⟨p,hp⟩ := exists_nat_gt c
  refine ⟨65536+C+p,?_⟩
  intro P m K s hP hm hs A X Y Z R S E a H hsep hXY hRS hSZ hZ hU hN hK hKs hH hHP hcell hE
  have hp' : 65536 ≤ P := by omega
  have hp0 : (0:ℝ) < P := by exact_mod_cast (show 0<P by omega)
  have hs1 : 1 ≤ s := by rw [hs]; exact Nat.mul_pos (pow_pos (by omega) _) hm
  have hs0 : (0:ℝ)<s := Nat.cast_pos.mpr hs1
  have hcp : c ≤ (P:ℝ) := hp.le.trans (by exact_mod_cast (show p ≤ P by omega))
  have hN' : R.card ≤ P^2*s^2 := calc
    _ ≤ X.card*Y.card := (Finset.card_le_card hXY).trans_eq (Finset.card_product ..)
    _ ≤ (P*s)*(P*s) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring
  obtain ⟨hk,hb₁,hb₂⟩ := list_budget hp' hm hs (by omega : C ≤ P) hKs hN' hU
  let D := farDistance P s
  have hD : 2*(2*(s:ℝ)) ≤ D := by
    have hh : (32:ℝ) ≤ (P:ℝ)^4096 := by exact_mod_cast (show 32 ≤ P by omega).trans (Nat.le_self_pow (by decide : 4096≠0) P)
    dsimp only [D,farDistance]
    nlinarith only [mul_le_mul_of_nonneg_left hh hs0.le]
  have hD0 : 0 < D := by linarith
  let I := motionList S true ((m:ℝ)+1)
  have hv : 2 ≤ (m:ℝ)+1 := by exact_mod_cast (show 2 ≤ m+1 by omega)
  have hcover := list_mono hRS true hv
  refine ⟨I,list_size hp' hm hs S Z hSZ hZ,fun T hT g hg => ?_,?_⟩
  · apply list_mono hT true hv
    exact (mem_motionList hv).mpr (by exact_mod_cast (show m+1 ≤ _ from hg))
  let f := fun r => weight (row A E I D r)
  let W := R.filter fun r => 1/(P:ℝ) < f r
  refine ⟨W,Finset.filter_subset ..,?_,fun r hr hn => le_of_not_gt (fun hh => hn (Finset.mem_filter.mpr ⟨hr,hh⟩))⟩
  apply heavy_labels R f (by positivity) (fun r _ => row_nonneg ..)
  have hmain := hfar hbal hm (show 0<P^26 by positivity) A X Y R E a hsep hXY hk hK (by
    exact_mod_cast (show 1 ≤ 2*s by omega)) hD hH hcell hE
  apply (Finset.sum_le_sum (fun r (_ : r ∈ R) => row_antitone A E hcover D r)).trans (hmain.trans ?_)
  have h₁ : 4500*(slope C m:ℝ)*H*(2*s) ≤ (s:ℝ)^2/(2*(P:ℝ)^4) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hh : 2*(P:ℝ)^4*(9000*(slope C m:ℝ)*P*s) ≤ (s:ℝ)^2 := by exact_mod_cast hb₁
    calc
      _ ≤ 4500*(slope C m:ℝ)*P*(2*s)*(2*(P:ℝ)^4) := by gcongr
      _ ≤ _ := (by nlinarith only [hh])
  let q := remainder C m K (P^26) R.card
  have h₂ : (c*(X.card+Y.card)*R.card+10*(q:ℝ))/D ≤ (s:ℝ)^2/(2*(P:ℝ)^4) := by
    apply (div_le_div_iff₀ hD0 (by positivity)).mpr
    have hh : 16*(P:ℝ)^4*(P*(X.card+Y.card)*R.card+10*(q:ℝ)) ≤ (s:ℝ)^3*(P:ℝ)^4096 := by exact_mod_cast hb₂
    calc
      _ ≤ ((P:ℝ)*(X.card+Y.card)*R.card+10*q)*(2*(P:ℝ)^4) := by gcongr
      _ = (16*(P:ℝ)^4*(P*(X.card+Y.card)*R.card+10*q))/8 := by ring
      _ ≤ ((s:ℝ)^3*(P:ℝ)^4096)/8 := by gcongr
      _ = _ := by dsimp only [D,farDistance]; ring
  apply (add_le_add h₁ h₂).trans
  calc
    _ = (s:ℝ)^2/(P:ℝ)^4 := by ring
    _ ≤ ((P:ℝ)^2*R.card)/(P:ℝ)^4 := by gcongr; exact_mod_cast hN
    _ = _ := by field_simp
end Diameter100.LocalList
namespace Diameter100.LocalList
open scoped Classical
open Diameter100.Dyadic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def incidentFar (E : Circle → Finset Link) (I : Finset Motion)
    (D : ℝ) (r : Label) (z : Circle) : Finset Link :=
  (E z).filter fun e => Touch e r ∧ D ≤ span e ∧ motion true (other e r) r ∉ I
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem incident_weight (A : Finset Plane) (E : Circle → Finset Link) (I : Finset Motion) (D : ℝ)
    (r : Label) (hsep : Separated A) (hE : ∀ z, Ready (A ×ˢ A) z (E z)) :
    weight (incidentFar E I D r) = weight (row A E I D r) := by
  classical
  unfold weight
  congr 1
  funext z
  have hinj : Set.InjOn (fun e => other e r) (incidentFar E I D r z : Set Link) := by
    intro e he f hf hh
    obtain ⟨he,ht,_,_⟩ := Finset.mem_filter.mp he
    obtain ⟨hf,hu,_,_⟩ := Finset.mem_filter.mp hf
    apply (hE z).1.inj e he f hf r ht hu
    change other e r = other f r at hh
    rw [((hE z).matches hsep he).proper_other ht,((hE z).matches hsep hf).proper_other hu,hh]
  have him : (incidentFar E I D r z).image (fun e => other e r) = row A E I D r z := by
    ext b
    constructor
    · intro hb
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨he,ht,hd,hn⟩ := Finset.mem_filter.mp he
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp ((hE z).1.sub he)
      rcases other_spec ht with ee | ee
      · refine Finset.mem_filter.mpr ⟨?_,Or.inl (ee ▸ he),?_,hn⟩
        · have eq : e.2 = other e r := congrArg Prod.snd ee
          exact eq ▸ hb
        · rw [span,ee] at hd
          exact hd.trans_eq (dist_comm r.1 (other e r).1)
      refine Finset.mem_filter.mpr ⟨?_,Or.inr (ee ▸ he),?_,hn⟩
      · have eq : e.1 = other e r := congrArg Prod.fst ee
        exact eq ▸ ha
      rw [span,ee] at hd; exact hd
    intro hb
    obtain ⟨_,hj,hd,hg⟩ := Finset.mem_filter.mp hb
    rcases hj with hj | hj
    · refine Finset.mem_image.mpr ⟨(r,b),Finset.mem_filter.mpr ⟨hj,Or.inl rfl,?_,?_⟩,?_⟩
      · exact hd.trans_eq (dist_comm b.1 r.1)
      · simpa only [other,ite_true] using hg
      simp [other]
    have hn := (hE z).1.ne (b,r) hj
    have he : other (b,r) r = b := by simp [other,Ne.symm hn]
    exact Finset.mem_image.mpr ⟨(b,r),Finset.mem_filter.mpr ⟨hj,Or.inr rfl,hd,by rwa [he]⟩,he⟩
  rw [← him,Finset.card_image_of_injOn hinj]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def block (A : Finset Plane) (g h : Shift) (a : Label) (i : ℕ) :=
  cell A g i (address g i a.1) ×ˢ cell A h i (address h i a.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_mono (A : Finset Plane) (g h : Shift) (a : Label) {i j : ℕ} (hij : i ≤ j) :
    block A g h a i ⊆ block A g h a j := by
  intro b hb
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hb
  obtain ⟨hx,had⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,hbd⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hx,ancestors hij had⟩,
    Finset.mem_filter.mpr ⟨hy,ancestors hij hbd⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_list {C : ℕ} (hbal : Klein.Balanced C) :
    ∃ P₀ : ℕ, ∀ (p i K : ℕ), P₀ ≤ 2^p → 12*p ≤ i →
    ∀ (A : Finset Plane) (g h : Shift) (a : Label), a ∈ A ×ˢ A → Separated A → Maximal A →
    4*density A ≤ (2:ℝ)^p → (2^i:ℕ)^2 ≤ (2^p:ℕ)^2*(block A g h a i).card →
    Contacts.ConicCap A K → K ≤ (2^p:ℕ)*2^i →
    ∀ (E : Circle → Finset Link) (H : ℝ), 0 ≤ H → H ≤ (2:ℝ)^p → (∀ z, Network (A ×ˢ A) z H (E z)) →
    ∃ I : Finset Motion, I.card ≤ (2^p:ℕ)^16500*2^i ∧
      (∀ j ≤ i+4096*p, ∀ f, 2^(i-12*p) < (carried (block A g h a j) true f).card → f ∈ I) ∧
      ∃ W ⊆ block A g h a i, (W.card:ℝ) ≤ (block A g h a i).card/(2:ℝ)^p ∧
        ∀ r ∈ block A g h a i, r ∉ W →
          weight (incidentFar E I ((2:ℝ)^(i+4096*p)/8) r) ≤ 1/(2:ℝ)^p := by
  classical
  obtain ⟨P₀,hpoly⟩ := polynomial_list hbal
  refine ⟨P₀,?_⟩
  intro p i K hp hi A g h a ha hsep hmax hM hN hK hKs E H hH hHP hE
  let n := i+4096*p
  let P := (2:ℕ)^p
  let s := (2:ℕ)^i
  let m := (2:ℕ)^(i-12*p)
  have hs : s = P^12*m := by
    dsimp only [s,P,m]
    rw [← pow_mul,← pow_add]; congr 1; omega
  have hbig : (2:ℕ)^n = P^4096*s := by
    dsimp only [n,s,P]
    rw [← pow_mul,← pow_add]; congr 1; omega
  let X := fun j => cell A g j (address g j a.1)
  let Y := fun j => cell A h j (address h j a.2)
  have hsum (j : ℕ) : (X j).card+(Y j).card ≤ P*2^j := by
    have hx := cell_density hmax g j (X j) (mem_cells.mpr ⟨a.1,(Finset.mem_product.mp ha).1,rfl⟩)
    have hy := cell_density hmax h j (Y j) (mem_cells.mpr ⟨a.2,(Finset.mem_product.mp ha).2,rfl⟩)
    have hX := (div_le_iff₀ (by positivity)).mp hx
    have hY := (div_le_iff₀ (by positivity)).mp hy
    dsimp only [P]
    have h' : ((X j).card:ℝ)+(Y j).card ≤ (2:ℝ)^p*(2:ℝ)^j := by
      nlinarith only [hX,hY,mul_le_mul_of_nonneg_right hM (show 0 ≤ (2:ℝ)^j by positivity)]
    exact_mod_cast h'
  let Z := X n ∪ Y n
  have hZ : Z.card ≤ P^4097*s := calc
    _ ≤ _ := Finset.card_union_le ..
    _ ≤ P*2^n := hsum n
    _ = _ := by rw [hbig]; ring
  have hB : block A g h a n ⊆ Z ×ˢ Z := Finset.product_subset_product Finset.subset_union_left Finset.subset_union_right
  have hHP' : H ≤ (P:ℝ) := by simpa only [P,Nat.cast_pow,Nat.cast_ofNat] using hHP
  obtain ⟨I,hI,hrich,W,hW,hcard,hlight⟩ := hpoly hp (show 0 < m by dsimp only [m]; positivity) hs
    A (X i) (Y i) Z (block A g h a i) (block A g h a n) E a hsep (Finset.Subset.refl _)
    (block_mono A g h a (by dsimp [n]; omega)) hB hZ (hsum i) hN hK hKs hH hHP' (by
      intro r hr
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hr
      simpa only [s,Nat.cast_pow,Nat.cast_ofNat] using And.intro
        (Directions.same_address_close (Finset.mem_filter.mp hx).2) (Directions.same_address_close (Finset.mem_filter.mp hy).2)) hE
  refine ⟨I,hI,fun j hj => hrich _ (block_mono A g h a hj),W,hW,?_,?_⟩
  · simpa only [P,Nat.cast_pow,Nat.cast_ofNat] using hcard
  intro r hr hn
  have he : farDistance P s = (2:ℝ)^n/8 := by
    have h' : (2:ℝ)^n = (P:ℝ)^4096*s := by exact_mod_cast hbig
    rw [farDistance,h',mul_comm]
  rw [← he,incident_weight A E I _ r hsep (fun z => (hE z).1)]
  simpa only [P,Nat.cast_pow,Nat.cast_ofNat] using hlight r hr hn
end Diameter100.LocalList
namespace Diameter100.LocalList
open scoped Classical Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rich_sublist (T : Finset Label) (I : Finset Motion) (q : Bool) {s P : ℝ}
    (hs : 0 < s) (hP : 1 ≤ P) (hI : (I.card:ℝ) ≤ P*s)
    (hcov : ∀ t ∈ T, ∃ f ∈ I, Carries q f t) (hbig : s^2 ≤ P*T.card)
    (hcap : ∀ f ∈ I, ((carried T q f).card:ℝ) ≤ P*s) :
    ∃ J ⊆ I, s/(2*P^2) ≤ (J.card:ℝ) ∧ ∀ f ∈ J, s/(2*P^2) ≤ (carried T q f).card := by
  classical
  let v := s/(2*P^2)
  have hp : 0 < P := by linarith
  have hv : 0 ≤ v := by dsimp [v]; positivity
  let J := I.filter fun f => v ≤ (carried T q f).card
  refine ⟨J,Finset.filter_subset ..,?_,fun _ hf => (Finset.mem_filter.mp hf).2⟩
  have hall : T ⊆ I.biUnion (carried T q) := by
    intro t ht
    obtain ⟨f,hf,hh⟩ := hcov t ht
    exact Finset.mem_biUnion.mpr ⟨f,hf,mem_carried.mpr ⟨ht,hh⟩⟩
  have hh : (T.card:ℝ) ≤ ∑ f ∈ I, ((carried T q f).card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hall).trans Finset.card_biUnion_le
  have hu : (T.card:ℝ) ≤ (J.card:ℝ)*(P*s)+I.card*v := by
    apply hh.trans
    calc
      _ ≤ ∑ f ∈ I, ((if f ∈ J then P*s else 0)+v) := by
        apply Finset.sum_le_sum
        intro f hf
        by_cases h : f ∈ J
        · rw [ite_eq_left h]; linarith only [hcap f hf,hv]
        rw [ite_eq_right h,zero_add]
        exact (lt_of_not_ge fun h' => h (Finset.mem_filter.mpr ⟨hf,h'⟩)).le
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (Finset.filter_subset ..)]
        simp [J]
  have hsml : (P*s)*v = s^2/(2*P) := by dsimp [v]; field_simp
  have hhalf : s^2/(2*P) ≤ (J.card:ℝ)*(P*s) := by
    have h₁ := hu.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hI hv))
    rw [hsml] at h₁
    have h₂ := (div_le_iff₀ hp).mpr (hbig.trans_eq (mul_comm ..))
    linarith only [h₁,h₂,show s^2/P=2*(s^2/(2*P)) by ring]
  apply le_of_mul_le_mul_right (a:=P*s) _ (mul_pos hp hs)
  exact ((mul_comm v _).trans hsml).le.trans hhalf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem covered_projection (T : Finset Label) (I : Finset Motion) (q : Bool) {s P : ℝ}
    (hP : 1 ≤ P) (hs : 512*(2*P^2)^7 ≤ s)
    (hI : (I.card:ℝ) ≤ P*s) (hX : ((T.image Prod.fst).card:ℝ) ≤ P*s)
    (hY : ((T.image Prod.snd).card:ℝ) ≤ P*s) (hbig : s^2 ≤ P*T.card)
    (hcov : ∀ t ∈ T, ∃ f ∈ I, Carries q f t) :
    let K := 2*P^2
    (∃ c : Plane, ∃ r : ℝ, 0 < r ∧ s/(4*Direct.captureLoss K*K^2) <
      (((T.image Prod.snd).filter fun y => dist y c = r).card:ℝ)) ∨
    ∃ F ⊆ T.image Prod.fst, s/(8*Direct.angleLoss K^3) ≤ (F.card:ℝ) ∧
      ((F-F).card:ℝ) ≤ (64*256^2*Direct.angleLoss K^24)*F.card := by
  classical
  let X := T.image Prod.fst
  let Y := T.image Prod.snd
  let K := 2*P^2
  have hp : 0 < P := by linarith
  have hK : P ≤ K := by dsimp only [K]; nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr hP),hp]
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hT : T ⊆ X ×ˢ Y := fun t ht => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ht,Finset.mem_image_of_mem _ ht⟩
  obtain ⟨J,hJ,hbigJ,hd⟩ := rich_sublist T I q hs0 hP hI hcov hbig (fun f _ =>
    (Nat.cast_le.mpr ((carried_card hT q f).trans (min_le_left ..))).trans hX)
  have hsK : P*s ≤ K*s := mul_le_mul_of_nonneg_right hK hs0.le
  have hh := Direct.rich_parity_structure q X Y J (hP.trans hK) hs hbigJ
    ((Nat.cast_le.mpr (Finset.card_le_card hJ)).trans (hI.trans hsK)) (hX.trans hsK) (hY.trans hsK)
    (fun f hf => (hd f hf).trans (Nat.cast_le.mpr (Finset.card_le_card (carried_mono hT q f))))
  rcases hh with hc | ⟨F,hF,hpop,hdiff⟩
  · exact Or.inl hc
  have hK0 : 0 < K := hp.trans_le hK
  have ha : 0 < Direct.angleLoss K := by dsimp [Direct.angleLoss,Direct.captureLoss,Direct.quotientLoss,Direct.dirLoss]; positivity
  refine Or.inr ⟨F,hF,hpop,hdiff.trans ?_⟩
  have hb := (div_le_iff₀ (by positivity)).mp hpop
  calc
    _ ≤ 8*256^2*Direct.angleLoss K^21*(F.card*(8*Direct.angleLoss K^3)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring
end Diameter100.LocalList
namespace Diameter100.LocalList
open scoped Classical Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pack_coordinates {α : Type*} [DecidableEq α] (Good : Finset α → Prop) {h : ℕ}
    (hh : 0 < h) (hpop : ∀ F, Good F → h ≤ F.card) (X : Finset α) :
    ∃ U : Finset (Finset α), (∀ F ∈ U, Good F ∧ F ⊆ X) ∧ U.card*h ≤ X.card ∧
      ∀ F ⊆ X, Good F → ∃ x ∈ F, x ∈ U.biUnion id := by
  classical
  by_cases he : ∃ F ⊆ X, Good F
  · obtain ⟨F,hF,hg⟩ := he
    let Y := X \ F
    have hsum : Y.card+F.card = X.card := Finset.card_sdiff_add_card_eq_card hF
    have hf := hpop F hg
    have hlt : Y.card < X.card := by omega
    obtain ⟨U,hU,hn,hmax⟩ := pack_coordinates Good hh hpop Y
    refine ⟨insert F U,?_,?_,?_⟩
    · intro T hT
      rcases Finset.mem_insert.mp hT with rfl | hT
      · exact ⟨hg,hF⟩
      exact ⟨(hU T hT).1,(hU T hT).2.trans Finset.sdiff_subset⟩
    · have h₀ := Nat.mul_le_mul_right h (Finset.card_insert_le F U)
      rw [Nat.add_mul,one_mul] at h₀
      omega
    intro T hT ht
    by_cases hi : ∃ x ∈ T, x ∈ F
    · obtain ⟨x,hx,hf⟩ := hi
      exact ⟨x,hx,Finset.mem_biUnion.mpr ⟨F,Finset.mem_insert_self ..,hf⟩⟩
    have htY : T ⊆ Y := fun x hx => Finset.mem_sdiff.mpr ⟨hT hx,fun h => hi ⟨x,hx,h⟩⟩
    obtain ⟨x,hx,hU⟩ := hmax T htY ht
    obtain ⟨S,hS,hy⟩ := Finset.mem_biUnion.mp hU
    exact ⟨x,hx,Finset.mem_biUnion.mpr ⟨S,Finset.mem_insert_of_mem hS,hy⟩⟩
  refine ⟨∅,by simp,by simp,fun F hF hg => (he ⟨F,hF,hg⟩).elim⟩
termination_by X.card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem structured_rectangle {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : Finset α) (Y : Finset β) (T : Finset (α × β)) (ht : T.Nonempty) (hT : T ⊆ X ×ˢ Y)
    (GoodX : Finset α → Prop) (GoodY : Finset β → Prop) {h k : ℕ}
    (hh : 0 < h) (hk : 0 < k) (hx : ∀ F, GoodX F → h ≤ F.card) (hy : ∀ F, GoodY F → k ≤ F.card)
    (hs : ∀ U ⊆ T, T.card ≤ 4*U.card → ∃ F ⊆ U.image Prod.fst, GoodX F)
    (hu : ∀ U ⊆ T, T.card ≤ 4*U.card → ∃ G ⊆ U.image Prod.snd, GoodY G) :
    ∃ F ⊆ X, ∃ G ⊆ Y, GoodX F ∧ GoodY G ∧
      T.card*h*k ≤ 2*X.card*Y.card*(T ∩ (F ×ˢ G)).card := by
  classical
  obtain ⟨P,hP,hp,hmeet⟩ := pack_coordinates GoodX hh hx X
  obtain ⟨Q,hQ,hq,hmeet'⟩ := pack_coordinates GoodY hk hy Y
  let V := P.biUnion id
  let W := Q.biUnion id
  let M := T.filter fun t => t.1 ∉ V
  let N := T.filter fun t => t.2 ∉ W
  have hM : 4*M.card < T.card := by
    by_contra! hn
    obtain ⟨F,hF,hg⟩ := hs M (Finset.filter_subset ..) hn
    have hfX : F ⊆ X := by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp (hF hx)
      exact (Finset.mem_product.mp (hT (Finset.mem_filter.mp ht).1)).1
    obtain ⟨x,hx,hm⟩ := hmeet F hfX hg
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp (hF hx)
    exact (Finset.mem_filter.mp ht).2 hm
  have hN : 4*N.card < T.card := by
    by_contra! hn
    obtain ⟨G,hG,hg⟩ := hu N (Finset.filter_subset ..) hn
    have hgY : G ⊆ Y := by
      intro y hy
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp (hG hy)
      exact (Finset.mem_product.mp (hT (Finset.mem_filter.mp ht).1)).2
    obtain ⟨y,hy,hm⟩ := hmeet' G hgY hg
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp (hG hy)
    exact (Finset.mem_filter.mp ht).2 hm
  let D := T \ (M ∪ N)
  have hsplit := Finset.card_sdiff_add_card_eq_card (Finset.union_subset
    (Finset.filter_subset (fun t => t.1 ∉ V) T) (Finset.filter_subset (fun t => t.2 ∉ W) T))
  have hhalf : T.card ≤ 2*D.card := by
    change D.card+(M∪N).card = T.card at hsplit
    have := Finset.card_union_le M N
    omega
  let piece := fun j : Finset α × Finset β => T ∩ (j.1 ×ˢ j.2)
  have hcover : D ⊆ (P ×ˢ Q).biUnion piece := by
    intro t ht
    obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp ht
    have hf : t.1 ∈ V := by by_contra hn'; exact hn (Finset.mem_union_left N (Finset.mem_filter.mpr ⟨ht,hn'⟩))
    have hg : t.2 ∈ W := by by_contra hn'; exact hn (Finset.mem_union_right M (Finset.mem_filter.mpr ⟨ht,hn'⟩))
    obtain ⟨F,hF,hx⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨G,hG,hy⟩ := Finset.mem_biUnion.mp hg
    exact Finset.mem_biUnion.mpr ⟨(F,G),Finset.mem_product.mpr ⟨hF,hG⟩,Finset.mem_inter.mpr ⟨ht,Finset.mem_product.mpr ⟨hx,hy⟩⟩⟩
  have hd : D.Nonempty := Finset.card_pos.mp (by have := ht.card_pos; omega)
  obtain ⟨t,hdt⟩ := hd
  obtain ⟨j,hj,_⟩ := Finset.mem_biUnion.mp (hcover hdt)
  obtain ⟨j,hj,hmax⟩ := (P ×ˢ Q).exists_max_image (fun j => (piece j).card) ⟨j,hj⟩
  obtain ⟨hF,hG⟩ := Finset.mem_product.mp hj
  refine ⟨j.1,(hP _ hF).2,j.2,(hQ _ hG).2,(hP _ hF).1,(hQ _ hG).1,?_⟩
  have hm : D.card ≤ (P.card*Q.card)*(piece j).card := calc
    _ ≤ _ := Finset.card_le_card hcover
    _ ≤ ∑ u ∈ (P ×ˢ Q), (piece u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ (P ×ˢ Q), (piece j).card := Finset.sum_le_sum hmax
    _ = _ := by simp
  calc
    _ ≤ (2*((P.card*Q.card)*(piece j).card))*h*k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hhalf.trans (Nat.mul_le_mul_left _ hm)))
    _ = 2*(P.card*h)*(Q.card*k)*(piece j).card := by ring
    _ ≤ _ := by gcongr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem two_rich_on_rectangle (I : Finset Motion) (T : Finset Label) (q : Bool) {L : ℕ}
    (hsize : I.card*L < T.card)
    (hcov : ∀ t ∈ T, ∃ f ∈ I, ∃ g ∈ I, Carries q f t ∧ Carries q g t ∧
      f.1 ≠ g.1 ∧ (f.1:ℂ) ≠ -(g.1:ℂ)) :
    ∃ f ∈ I, ∃ g ∈ I, L < (carried T q f).card ∧ L < (carried T q g).card ∧
      f.1 ≠ g.1 ∧ (f.1:ℂ) ≠ -(g.1:ℂ) := by
  classical
  let J := I.filter fun f => (carried T q f).card ≤ L
  let D := J.biUnion (carried T q)
  have hd : D.card ≤ I.card*L := calc
    _ ≤ ∑ f ∈ J, (carried T q f).card := Finset.card_biUnion_le
    _ ≤ ∑ _f ∈ J, L := Finset.sum_le_sum (fun _ hf => (Finset.mem_filter.mp hf).2)
    _ = J.card*L := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset ..))
  have hn : ¬ T ⊆ D := fun hh => (hsize.trans_le (Finset.card_le_card hh)).not_ge hd
  obtain ⟨t,ht,ht'⟩ := Finset.not_subset.mp hn
  obtain ⟨f,hf,g,hg,hm,hg',h₁,h₂⟩ := hcov t ht
  have hh (u : Motion) (hu : u ∈ I) (hc : Carries q u t) : L < (carried T q u).card := by
    by_contra! hn
    exact ht' (Finset.mem_biUnion.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,hn⟩,mem_carried.mpr ⟨ht,hc⟩⟩)
  exact ⟨f,hf,g,hg,hh f hf hm,hh g hg hg',h₁,h₂⟩
end Diameter100.LocalList
namespace Diameter100.LocalList
open scoped Classical Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem transverse_rectangle (X Y : Finset Plane) (T : Finset Label) (I : Finset Motion)
    (q : Bool) {h k L D : ℕ} (ht : T.Nonempty) (hT : T ⊆ X ×ˢ Y) (hh : 0 < h) (hk : 0 < k)
    (hs : ∀ U ⊆ T, T.card ≤ 4*U.card →
      ∃ F ⊆ U.image Prod.fst, h ≤ F.card ∧ (F-F).card ≤ D*F.card)
    (hu : ∀ U ⊆ T, T.card ≤ 4*U.card →
      ∃ G ⊆ U.image Prod.snd, k ≤ G.card ∧ (G-G).card ≤ D*G.card)
    (hlarge : 2*X.card*Y.card*(I.card*L) < T.card*h*k)
    (hcov : ∀ t ∈ T, ∃ f ∈ I, ∃ g ∈ I, Carries q f t ∧ Carries q g t ∧
      f.1 ≠ g.1 ∧ (f.1:ℂ) ≠ -(g.1:ℂ)) :
    ∃ F ⊆ X, ∃ G ⊆ Y, ∃ u : Circle, h ≤ F.card ∧ k ≤ G.card ∧
      1-(u:ℂ) ≠ 0 ∧ 1+(u:ℂ) ≠ 0 ∧ (F-F).card ≤ D*F.card ∧ (G-G).card ≤ D*G.card ∧
      (F-F.image (AdditivePacking.scale (u:ℂ))).card*G.card*(L+1)^2 ≤
        (F-F).card^2*(G-G).card^2 := by
  obtain ⟨F,hF,G,hG,⟨hf,hdF⟩,⟨hg,hdG⟩,hcount⟩ :=
    structured_rectangle X Y T ht hT (fun F => h ≤ F.card ∧ (F-F).card ≤ D*F.card)
      (fun G => k ≤ G.card ∧ (G-G).card ≤ D*G.card) hh hk (fun _ z => z.1) (fun _ z => z.1) hs hu
  let R := T ∩ (F ×ˢ G)
  have hb : I.card*L < R.card := by
    by_contra! hn
    exact (hlarge.trans_le hcount).not_ge (Nat.mul_le_mul_left _ hn)
  obtain ⟨a,_,b,_,ha,hb,hd,he⟩ := two_rich_on_rectangle I R q hb
    (fun t ht => hcov t (Finset.mem_inter.mp ht).1)
  obtain ⟨hm,hp⟩ := Annular.relative_transverse (q:=q) hd he
  let u := Annular.relative q a.1 b.1
  refine ⟨F,hF,G,hG,u,hf,hg,hm,hp,hdF,hdG,?_⟩
  have ha' := ha.trans_le (Finset.card_le_card (carried_mono (T:=F ×ˢ G) Finset.inter_subset_right q a))
  have hb' := hb.trans_le (Finset.card_le_card (carried_mono (T:=F ×ˢ G) Finset.inter_subset_right q b))
  have h := Annular.rotation_bridge_between F G q a b
  change _ ≤ (F-F).card^2*(G-G).card^2 at h
  refine le_trans ?_ h
  rw [pow_two,← Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha') hb'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rectangle_union (F G : Finset Plane) (u : Circle) {L D Q : ℕ}
    (hg : 0 < G.card) (hf : F.card ≤ Q*(L+1)) (hk : G.card ≤ Q*(L+1))
    (hdF : (F-F).card ≤ D*F.card) (hdG : (G-G).card ≤ D*G.card)
    (hm : (F-F.image (AdditivePacking.scale (u:ℂ))).card*G.card*(L+1)^2 ≤
        (F-F).card^2*(G-G).card^2) :
    let Z := F ∪ F.image (AdditivePacking.scale (u:ℂ))
    (Z-Z).card ≤ (2*D+2*D^4*Q^2)*F.card := by
  let Z := F.image (AdditivePacking.scale (u:ℂ))
  have hb : (F-Z).card*(G.card*(L+1)^2) ≤ (D^4*Q^2*F.card)*(G.card*(L+1)^2) := calc
    _ = (F-Z).card*G.card*(L+1)^2 := by ring
    _ ≤ _ := hm
    _ ≤ (D*F.card)^2*(D*G.card)^2 := by gcongr
    _ = (D^4*F.card*G.card)*(F.card*G.card) := by ring
    _ ≤ (D^4*F.card*G.card)*((Q*(L+1))*(Q*(L+1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hf hk)
    _ = _ := by ring
  have hx := Nat.le_of_mul_le_mul_right hb (by positivity : 0 < G.card*(L+1)^2)
  calc
    _ ≤ 2*(F-F).card+2*(F-Z).card := Annular.rotated_union F u
    _ ≤ 2*(D*F.card)+2*(D^4*Q^2*F.card) := by gcongr
    _ = _ := by ring
end Diameter100.LocalList
namespace Diameter100.LocalList
open scoped Classical Pointwise ComplexConjugate
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def reverseMotion (f : Motion) : Motion :=
  (f.1,-((f.1:ℂ)*conj f.2))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carries_reverse {f : Motion} {t : Label} (ht : Carries true f t) :
    Carries true (reverseMotion f) t.swap := by
  change (f.1:ℂ)*conj (src t)+f.2 = tgt t at ht
  change (f.1:ℂ)*conj (tgt t) + -((f.1:ℂ)*conj f.2) = src t
  rw [← ht,map_add,map_mul,Complex.conj_conj,mul_add,← mul_assoc,← Circle.coe_inv_eq_conj]
  simp [Circle.coe_ne_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem quarter_projection (X Y : Finset Plane) (T : Finset Label) (I : Finset Motion)
    (q : Bool) {s P : ℝ} {h D : ℕ} (hP : 1 ≤ P) (hs : 512*(2*(4*P)^2)^7 ≤ s)
    (hI : (I.card:ℝ) ≤ P*s) (hX : (X.card:ℝ) ≤ P*s) (hY : (Y.card:ℝ) ≤ P*s)
    (hT : T ⊆ X ×ˢ Y) (hbig : s^2 ≤ P*T.card)
    (hcov : ∀ t ∈ T, ∃ f ∈ I, Carries q f t)
    (hcircle : ∀ c : Plane, ∀ r : ℝ, 0 < r →
      ((Y.filter fun y => dist y c = r).card:ℝ) ≤ s/(4*Direct.captureLoss (2*(4*P)^2)*(2*(4*P)^2)^2))
    (hh : (h:ℝ) ≤ s/(8*Direct.angleLoss (2*(4*P)^2)^3))
    (hD : 64*256^2*Direct.angleLoss (2*(4*P)^2)^24 ≤ (D:ℝ)) :
    ∀ U ⊆ T, T.card ≤ 4*U.card →
      ∃ F ⊆ U.image Prod.fst, h ≤ F.card ∧ (F-F).card ≤ D*F.card := by
  intro U hU hcount
  have hp : ∀ t ∈ U, t.1 ∈ X ∧ t.2 ∈ Y := fun t ht => Finset.mem_product.mp (hT (hU ht))
  have hx : U.image Prod.fst ⊆ X := Finset.image_subset_iff.mpr fun t ht => (hp t ht).1
  have hy : U.image Prod.snd ⊆ Y := Finset.image_subset_iff.mpr fun t ht => (hp t ht).2
  have hs' : 0 ≤ s := le_trans (by positivity) hs
  have hz : P*s ≤ (4*P)*s := mul_le_mul_of_nonneg_right (by linarith) hs'
  have hn : (T.card:ℝ) ≤ 4*U.card := by exact_mod_cast hcount
  have hb : s^2 ≤ (4*P)*U.card := hbig.trans ((mul_le_mul_of_nonneg_left hn (by linarith : 0 ≤ P)).trans_eq (by ring))
  rcases covered_projection U I q (P:=4*P) (by linarith) hs (hI.trans hz)
      ((Nat.cast_le.mpr (Finset.card_le_card hx)).trans (hX.trans hz))
      ((Nat.cast_le.mpr (Finset.card_le_card hy)).trans (hY.trans hz)) hb
      (fun t ht => hcov t (hU ht)) with ⟨c,r,hr,hm⟩ | ⟨F,hF,hn,hd⟩
  · have hle := Finset.card_le_card (Finset.filter_subset_filter (fun y => dist y c = r) hy)
    exact (hm.not_ge ((Nat.cast_le.mpr hle).trans (hcircle c r hr))).elim
  refine ⟨F,hF,Nat.cast_le.mp (hh.trans hn),?_⟩
  exact_mod_cast hd.trans (mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem covered_rotation (X Y : Finset Plane) (T : Finset Label) (I : Finset Motion)
    {s P : ℝ} {h L D Q : ℕ} (hP : 1 ≤ P) (hs : 512*(2*(4*P)^2)^7 ≤ s)
    (hI : (I.card:ℝ) ≤ P*s) (hX : (X.card:ℝ) ≤ P*s) (hY : (Y.card:ℝ) ≤ P*s)
    (hT : T ⊆ X ×ˢ Y) (hbig : s^2 ≤ P*T.card) (ht : T.Nonempty)
    (hcov : ∀ t ∈ T, ∃ f ∈ I, ∃ g ∈ I, Carries true f t ∧ Carries true g t ∧
      f.1 ≠ g.1 ∧ (f.1:ℂ) ≠ -(g.1:ℂ))
    (hcircle : ∀ S ∈ ({X,Y} : Finset (Finset Plane)), ∀ c : Plane, ∀ r : ℝ, 0 < r →
      ((S.filter fun y => dist y c = r).card:ℝ) ≤ s/(4*Direct.captureLoss (2*(4*P)^2)*(2*(4*P)^2)^2))
    (hh : (h:ℝ) ≤ s/(8*Direct.angleLoss (2*(4*P)^2)^3)) (hh' : 0 < h)
    (hD : 64*256^2*Direct.angleLoss (2*(4*P)^2)^24 ≤ (D:ℝ))
    (hlarge : 2*X.card*Y.card*(I.card*L) < T.card*h*h)
    (hQX : X.card ≤ Q*(L+1)) (hQY : Y.card ≤ Q*(L+1)) :
    ∃ F ⊆ T.image Prod.fst, ∃ u : Circle, h ≤ F.card ∧ 1-(u:ℂ) ≠ 0 ∧ 1+(u:ℂ) ≠ 0 ∧
      let Z := F ∪ F.image (AdditivePacking.scale (u:ℂ))
      (Z-Z).card ≤ (2*D+2*D^4*Q^2)*F.card := by
  classical
  have hcov' : ∀ t ∈ T, ∃ f ∈ I, Carries true f t := by
    intro t ht
    obtain ⟨f,hf,_,_,hc,_⟩ := hcov t ht
    exact ⟨f,hf,hc⟩
  have hsource := quarter_projection X Y T I true hP hs hI hX hY hT hbig hcov'
    (hcircle Y (by simp)) hh hD
  let S := T.image Prod.swap
  let J := I.image reverseMotion
  have hJ : (J.card:ℝ) ≤ P*s := (Nat.cast_le.mpr Finset.card_image_le).trans hI
  have hS : S ⊆ Y ×ˢ X := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_product.mpr (Finset.mem_product.mp (hT ha)).symm
  have hcS : S.card = T.card := Finset.card_image_of_injective T Prod.swap_injective
  have hrev : ∀ t ∈ S, ∃ f ∈ J, Carries true f t := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨f,hf,hc⟩ := hcov' a ha
    exact ⟨_,Finset.mem_image_of_mem _ hf,carries_reverse hc⟩
  have htarget := quarter_projection Y X S J true hP hs hJ hY hX hS (hcS ▸ hbig) hrev
    (hcircle X (by simp)) hh hD
  have hsnd (U : Finset Label) (hU : U ⊆ T) (hu : T.card ≤ 4*U.card) :
      ∃ G ⊆ U.image Prod.snd, h ≤ G.card ∧ (G-G).card ≤ D*G.card := by
    obtain ⟨G,hG,hg⟩ := htarget (U.image Prod.swap) (Finset.image_subset_image hU)
      (by rw [hcS,Finset.card_image_of_injective U Prod.swap_injective]; exact hu)
    exact ⟨G,by simpa only [Finset.image_image,Function.comp_def,Prod.fst_swap] using hG,hg⟩
  have hx : T.image Prod.fst ⊆ X := Finset.image_subset_iff.mpr fun t ht => (Finset.mem_product.mp (hT ht)).1
  have hy : T.image Prod.snd ⊆ Y := Finset.image_subset_iff.mpr fun t ht => (Finset.mem_product.mp (hT ht)).2
  have hxy : T ⊆ T.image Prod.fst ×ˢ T.image Prod.snd := fun t ht =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ht, Finset.mem_image_of_mem _ ht⟩
  have hl : 2*(T.image Prod.fst).card*(T.image Prod.snd).card*(I.card*L) < T.card*h*h :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Finset.card_le_card hx)) (Finset.card_le_card hy))) hlarge
  obtain ⟨F,hF,G,hG,u,hf,hg,hm,hp,hdF,hdG,hb⟩ := transverse_rectangle
    (T.image Prod.fst) (T.image Prod.snd) T I true ht hxy hh' hh' hsource hsnd hl hcov
  exact ⟨F,hF,u,hf,hm,hp,rectangle_union F G u (hh'.trans_le hg)
    ((Finset.card_le_card (hF.trans hx)).trans hQX) ((Finset.card_le_card (hG.trans hy)).trans hQY) hdF hdG hb⟩
end Diameter100.LocalList
namespace Diameter100.Scales
open scoped Classical Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Progressions (K : ℝ) (w : ℕ) : Prop :=
  ∀ Z : Finset Plane, Z.Nonempty → ((Z-Z).card:ℝ) ≤ K*Z.card →
    ∃ (d : ℕ) (N : Fin d → ℕ) (L : (Fin d → ℤ) →+ Plane), (d:ℝ) ≤ Real.log w ∧
      Set.InjOn L (box N 1 : Set (Fin d → ℤ)) ∧ prog L N 1 ⊆ 2 • Z - 2 • Z ∧
      K^5*Z.card ≤ w*(prog L N 1).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Progressions.rotated_cover {K : ℝ} {w : ℕ} (h : Progressions K w)
    (F : Finset Plane) (hne : F.Nonempty) (u : Circle) (hw : 2*K^4 ≤ w)
    (hd : let Z := F ∪ F.image (AdditivePacking.scale (u:ℂ)); ((Z-Z).card:ℝ) ≤ K*Z.card) :
    Nonempty (Cover F u w) := by
  let V := F.image (AdditivePacking.scale (u:ℂ))
  let Z := F ∪ V
  have hF : F ⊆ Z := Finset.subset_union_left
  have hV : V ⊆ Z := Finset.subset_union_right
  have hz := hne.mono hF
  obtain ⟨d,N,L,hr,hi,hP,hm⟩ := h Z hz hd
  apply cover_of_progression F Z u hz hF (fun _ hx => hV (Finset.mem_image_of_mem _ hx)) hd N L
    hr hi hP hm
  have hcard : (Z.card:ℝ) ≤ 2*F.card := by
    exact_mod_cast (Finset.card_union_le F V).trans (show F.card+V.card ≤ 2*F.card by
      have hh : V.card ≤ F.card := Finset.card_image_le
      omega)
  calc
    _ ≤ K^4*(2*F.card) := mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = (2*K^4)*F.card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)
end Diameter100.Scales
namespace Diameter100.LocalList
open scoped Classical Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem covered_level_point_of_method (X Y : Finset Plane) (T : Finset Label) (I : Finset Motion)
    {s P : ℝ} {h L D Q : ℕ} (hP : 1 ≤ P) (hs : 512*(2*(4*P)^2)^7 ≤ s)
    (hI : (I.card:ℝ) ≤ P*s) (hX : (X.card:ℝ) ≤ P*s) (hY : (Y.card:ℝ) ≤ P*s)
    (hT : T ⊆ X ×ˢ Y) (hbig : s^2 ≤ P*T.card) (ht : T.Nonempty)
    (hcov : ∀ t ∈ T, ∃ f ∈ I, ∃ g ∈ I, Carries true f t ∧ Carries true g t ∧
      f.1 ≠ g.1 ∧ (f.1:ℂ) ≠ -(g.1:ℂ))
    (hcircle : ∀ S ∈ ({X,Y} : Finset (Finset Plane)), ∀ c : Plane, ∀ r : ℝ, 0 < r →
      ((S.filter fun y => dist y c = r).card:ℝ) ≤ s/(4*Direct.captureLoss (2*(4*P)^2)*(2*(4*P)^2)^2))
    (hh : (h:ℝ) ≤ s/(8*Direct.angleLoss (2*(4*P)^2)^3)) (hh' : 0 < h)
    (hD : 64*256^2*Direct.angleLoss (2*(4*P)^2)^24 ≤ (D:ℝ))
    (hlarge : 2*X.card*Y.card*(I.card*L) < T.card*h*h)
    (hQX : X.card ≤ Q*(L+1)) (hQY : Y.card ≤ Q*(L+1))
    {A : Finset Plane} (hA : Maximal A) (hXA : X ⊆ A) {c : Plane} (hin : ∀ x ∈ X, dist x c ≤ s)
    {K M V l : ℝ} (hK : 0 < K) (hM : 0 < M) (hV : 0 < V) (hl : 0 ≤ l)
    (hd : ((2*D+2*D^4*Q^2 : ℕ):ℝ) ≤ K) (hden : density A ≤ M) (hpop : s/V ≤ h)
    (hsmall : 2*(2*K^3)*M*V < s) (w : ℕ) (hw : 1000 ≤ w) (hmethod : K^5 ≤ Real.log w ∨ (Scales.Progressions K w ∧ 2*K^4 ≤ w))
    (hW : 2*K^3 ≤ w) (hWM : 2*M ≤ w) (hang : 2*(2*(2*K^3)*M*V)^2 ≤ w)
    (hcharge : 4*(X.card:ℝ) ≤ l*(w:ℝ)^2*h) (g : Dyadic.Shift) (n : ℕ) :
    ∃ x ∈ T.image Prod.fst, ∀ E : Finset ℕ, (∀ i ∈ E, i ≤ n ∧
      l*(2:ℝ)^i ≤ (Dyadic.cell X g i (Dyadic.address g i x)).card) →
      (E.card:ℝ) ≤ Scales.scaleLimit w := by
  obtain ⟨F,hF,u,hf,hm,hp,hZ⟩ := covered_rotation X Y T I hP hs hI hX hY hT hbig ht
    hcov hcircle hh hh' hD hlarge hQX hQY
  have hfX : F ⊆ X := hF.trans (Finset.image_subset_iff.mpr fun t ht => (Finset.mem_product.mp (hT ht)).1)
  have hne := Finset.card_pos.mp (hh'.trans_le hf)
  have hfr : (h:ℝ) ≤ F.card := by exact_mod_cast hf
  let Z := F ∪ F.image (AdditivePacking.scale (u:ℂ))
  have hdZ : ((Z-Z).card:ℝ) ≤ K*Z.card := by
    have h₁ : ((Z-Z).card:ℝ) ≤ ((2*D+2*D^4*Q^2:ℕ):ℝ)*F.card := by exact_mod_cast hZ
    exact h₁.trans (mul_le_mul hd (Nat.cast_le.mpr (Finset.card_le_card (show F ⊆ Z from Finset.subset_union_left))) (Nat.cast_nonneg _) hK.le)
  have hchoice : Nonempty (Scales.Cover F u w) ∨ K^5 ≤ Real.log w := by
    rcases hmethod with hd | ⟨hprog,hw'⟩
    · exact Or.inr hd
    exact Or.inl (hprog.rotated_cover F hne u hw' hdZ)
  obtain ⟨x,hx,hb⟩ := Directions.populated_point_of_dyadic_count X F g hfX hne hw
    (fun E he => Scales.rotated_count_of_cover_or_doubling hA (hfX.trans hXA) hne u hp hm hK hM hV hden
      hsmall (hpop.trans hfr) (fun x hx => hin x (hfX hx)) hdZ w hw hchoice hW hWM hang E he)
    (hcharge.trans (mul_le_mul_of_nonneg_left hfr (mul_nonneg hl (sq_nonneg _)))) n
  exact ⟨x,hF hx,hb⟩
end Diameter100.LocalList
namespace Diameter100.LocalList
open scoped Classical Pointwise
open Scales Diameter100.Dyadic Diameter100.Directions
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem covered_angular_point (X Y : Finset Plane) (T : Finset Label) (I : Finset Motion)
    (q : Bool) {s P K : ℝ} (hP : 1 ≤ P) (hs : 512*(2*P^2)^7 ≤ s)
    (hI : (I.card:ℝ) ≤ P*s) (hX : (X.card:ℝ) ≤ P*s) (hY : (Y.card:ℝ) ≤ P*s)
    (hT : T ⊆ X ×ˢ Y) (hbig : s^2 ≤ P*T.card)
    (hcov : ∀ t ∈ T, ∃ f ∈ I, Carries q f t)
    (hcircle : ∀ c : Plane, ∀ r : ℝ, 0 < r →
      ((Y.filter fun y => dist y c = r).card:ℝ) ≤ s/(4*Direct.captureLoss (2*P^2)*(2*P^2)^2))
    (hK : 1 ≤ K) (hd : 64*256^2*Direct.angleLoss (2*P^2)^24 ≤ K)
    {w : ℕ} (hw : 2048 ≤ w) (hprog : Progressions K w) (hKw : K^4 ≤ w)
    (hpop : 8*P*Direct.angleLoss (2*P^2)^3 ≤ w) {A : Finset Plane}
    (hA : Maximal A) (hXA : X ⊆ A) (hM : 2*density A ≤ w)
    (g : Shift) {l u B : ℝ} (hl : 1 ≤ l*w) (hu : 0 ≤ u) (hB : 0 ≤ B) (hBu : B ≤ u*w) (n : ℕ) :
    ∃ x ∈ T.image Prod.fst, ∀ E : Finset ℕ, (∀ i ∈ E, depthStride w < i ∧ i ≤ n+depthStride w ∧
      l*(2:ℝ)^i ≤ (cell X g i (address g i x)).card ∧
      ((cell X g i (address g i x)).card:ℝ) ≤ u*(2:ℝ)^i) →
      angularCost X g x E B ≤ 6000000*u*(1+Real.log w)^2 := by
  have hx : T.image Prod.fst ⊆ X := Finset.image_subset_iff.mpr fun t ht => (Finset.mem_product.mp (hT ht)).1
  have hy : T.image Prod.snd ⊆ Y := Finset.image_subset_iff.mpr fun t ht => (Finset.mem_product.mp (hT ht)).2
  have hs' : 0 < s := lt_of_lt_of_le (by positivity) hs
  rcases covered_projection T I q hP hs hI ((Nat.cast_le.mpr (Finset.card_le_card hx)).trans hX)
    ((Nat.cast_le.mpr (Finset.card_le_card hy)).trans hY) hbig hcov with hcir | ⟨F,hF,hf,hsmall⟩
  · obtain ⟨c,r,hr,hm⟩ := hcir
    have hle := Finset.card_le_card (Finset.filter_subset_filter (fun y => dist y c = r) hy)
    exact (hm.not_ge ((Nat.cast_le.mpr hle).trans (hcircle c r hr))).elim
  have ha : 0 < 8*Direct.angleLoss (2*P^2)^3 := by
    dsimp [Direct.angleLoss,Direct.dirLoss,Direct.captureLoss,Direct.quotientLoss]
    positivity
  have hf' := (div_le_iff₀ ha).mp hf
  have hne : F.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (div_pos hs' ha) hf))
  have hdiff := hsmall.trans (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))
  obtain ⟨d,N,L,hr,_,hZ,hlarge⟩ := hprog F hne hdiff
  have hsize : (X.card:ℝ) ≤ w*F.card := calc
    _ ≤ P*s := hX
    _ ≤ P*(F.card*(8*Direct.angleLoss (2*P^2)^3)) := mul_le_mul_of_nonneg_left hf' (by linarith)
    _ = (8*P*Direct.angleLoss (2*P^2)^3)*F.card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpop (Nat.cast_nonneg _)
  obtain ⟨x,hx',hb⟩ := angular_point_of_progression X F g hw (hF.trans hx) hne hK hdiff hKw N L
    hr hZ hlarge hsize (fun r hr c B hB hh => (maximal_diskCap hA ((hF.trans hx).trans hXA) hr c B hB hh).trans
      (mul_le_mul_of_nonneg_right hM (by linarith))) hl hu hB hBu n
  exact ⟨x,hF hx',hb⟩
end Diameter100.LocalList
namespace Diameter100.LocalList
open scoped Classical Pointwise
end Diameter100.LocalList
namespace Diameter100.Contacts
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ConicCap.circle {A : Finset Plane} {K : ℕ} (hK : ConicCap A K)
    {X : Finset Plane} (hX : X ⊆ A) (c : Plane) {r : ℝ} (hr : 0 < r) :
    (X.filter fun x => dist x c = r).card ≤ K := by
  let z := planeIso.symm c
  let f := fun w : ℂ => Complex.normSq (w-z)-r^2
  have hq : Quadratic f := by
    refine ⟨1,0,1,-2*z.re,-2*z.im,z.re^2+z.im^2-r^2,fun w => ?_⟩
    dsimp [f,Complex.normSq_apply]
    ring
  apply hK f hq ⟨z,by simp [f,hr.ne']⟩ _ ((Finset.filter_subset ..).trans hX)
  intro x hx
  have hh := (norm_vec x c).trans (Finset.mem_filter.mp hx).2
  change Complex.normSq (vec x c)-r^2 = 0
  rw [← Complex.sq_norm,hh,sub_self]
end Diameter100.Contacts
namespace Diameter100.LocalList
open scoped Classical Pointwise
end Diameter100.LocalList
namespace Diameter100.Propagation
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def outside {α : Type*} [DecidableEq α] (C : Finset α)
    (w : ℕ → α → ℝ) (t : ℕ) (c : α) : ℝ := ∑ d ∈ C.erase c, w t d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def total {α : Type*} (C : Finset α) (w : ℕ → α → ℝ) (t : ℕ) : ℝ :=
  ∑ c ∈ C, w t c
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Coherent {α : Type*} [DecidableEq α] (C : Finset α) (w : ℕ → α → ℝ)
    (δ : ℝ) (t : ℕ) (c : α) : Prop := c ∈ C ∧ 3*δ ≤ total C w t ∧ outside C w t c < δ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def state {α : Type*} [DecidableEq α] (C : Finset α)
    (w : ℕ → α → ℝ) (δ : ℝ) (t : ℕ) : ℕ := by
  classical exact if total C w t < 3*δ then 0 else if ∃ c, Coherent C w δ t c then 1 else 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem total_mono {α : Type*} (C : Finset α) (w : ℕ → α → ℝ)
    (hw : ∀ c ∈ C, Monotone fun t => w t c) : Monotone (total C w) :=
  fun _ _ h => Finset.sum_le_sum fun c hc => hw c hc h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem outside_mono {α : Type*} [DecidableEq α] (C : Finset α) (w : ℕ → α → ℝ)
    (hw : ∀ c ∈ C, Monotone fun t => w t c) (c : α) : Monotone (fun t => outside C w t c) :=
  fun _ _ h => Finset.sum_le_sum fun d hd => hw d (Finset.mem_of_mem_erase hd) h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coherent_class {α : Type*} [DecidableEq α] {C : Finset α} {w : ℕ → α → ℝ}
    {δ : ℝ} (hd : 0 ≤ δ) (hw : ∀ c ∈ C, Monotone fun t => w t c)
    (hn : ∀ t c, c ∈ C → 0 ≤ w t c) {s t : ℕ} {c d : α}
    (hs : Coherent C w δ s c) (ht : Coherent C w δ t d) : c = d := by
  have aux {i j : ℕ} {a b : α} (hij : i ≤ j) (ha : Coherent C w δ i a) (hb : Coherent C w δ j b) :
      a = b := by
    by_contra hne
    have hsum : total C w i = outside C w i a+w i a := (Finset.sum_erase_add _ _ ha.1).symm
    have hdom : δ < w i a := by linarith only [ha.2.1,ha.2.2,hsum,hd]
    have hin : a ∈ C.erase b := Finset.mem_erase.mpr ⟨hne,ha.1⟩
    have hle : w j a ≤ outside C w j b := Finset.single_le_sum
      (fun d h => hn j d (Finset.mem_of_mem_erase h)) hin
    exact (hdom.trans_le ((hw a ha.1 hij).trans hle)).not_ge hb.2.2.le
  rcases le_total s t with hij | hji
  · exact aux hij hs ht
  exact (aux hji ht hs).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem state_mono {α : Type*} [DecidableEq α] (C : Finset α) (w : ℕ → α → ℝ)
    (δ : ℝ) (hw : ∀ c ∈ C, Monotone fun t => w t c) : Monotone (state C w δ) := by
  classical
  intro i j hij
  have h := total_mono C w hw hij
  by_cases hi : total C w i < 3*δ
  · simp [state,hi]
  have hj : ¬ total C w j < 3*δ := by linarith
  simp only [state,ite_eq_right hi,ite_eq_right hj]
  by_cases he : ∃ c, Coherent C w δ j c
  · obtain ⟨c,hc⟩ := id he
    have he' : ∃ c, Coherent C w δ i c :=
      ⟨c,hc.1,le_of_not_gt hi,lt_of_le_of_lt (outside_mono C w hw c hij) hc.2.2⟩
    simp [he,he']
  simp only [ite_eq_right he]
  split_ifs <;> decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_changes (f : ℕ → ℕ) (hf : Monotone f) (k : ℕ) (hk : ∀ t, f t ≤ k)
    (n b : ℕ) : ((Finset.range n).filter fun i => f i ≠ f (i+b)).card ≤ k*b := by
  classical
  let T := (Finset.range n).filter fun i => f i ≠ f (i+b)
  have hl : T.card ≤ ∑ i ∈ Finset.range n, (f (i+b)-f i) := calc
    _ = ∑ _i ∈ T, 1 := by simp
    _ ≤ ∑ i ∈ T, (f (i+b)-f i) := Finset.sum_le_sum (fun i hi => by
      have hh := (Finset.mem_filter.mp hi).2
      have hm := hf (show i ≤ i+b by omega)
      omega)
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
  have hs : (∑ i ∈ Finset.range n, (f (i+b)-f i))+(∑ i ∈ Finset.range n, f i) =
      ∑ i ∈ Finset.range n, f (i+b) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact Nat.sub_add_cancel (hf (by omega))
  have ha := Finset.sum_range_add f b n
  have hb := Finset.sum_range_add f n b
  have hu : (∑ i ∈ Finset.range b, f (n+i)) ≤ k*b := calc
    _ ≤ ∑ _i ∈ Finset.range b, k := Finset.sum_le_sum (fun _ _ => hk _)
    _ = _ := by simp [Nat.mul_comm]
  rw [Nat.add_comm b n] at ha
  simp only [Nat.add_comm b] at ha
  change T.card ≤ k*b
  omega
end Diameter100.Propagation
namespace Diameter100.Propagation
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cumulative {α : Type*} (a : ℕ → α → ℝ) (t : ℕ) (c : α) :=
  ∑ i ∈ Finset.range t, a i c
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cumulative_mono {α : Type*} (a : ℕ → α → ℝ) (c : α) (ha : ∀ i, 0 ≤ a i c) :
    Monotone fun t => cumulative a t c := fun _ _ hij =>
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) (fun i _ _ => ha i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem total_cumulative {α : Type*} (C : Finset α) (a : ℕ → α → ℝ) (t : ℕ) :
    total C (cumulative a) t = ∑ i ∈ Finset.range t, total C a i := Finset.sum_comm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem outside_cumulative {α : Type*} [DecidableEq α] (C : Finset α)
    (a : ℕ → α → ℝ) (t : ℕ) (c : α) :
    outside C (cumulative a) t c = ∑ i ∈ Finset.range t, outside C a i c := Finset.sum_comm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem subthreshold_sum (I : Finset ℕ) (a : ℕ → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (ha : ∀ i, 0 ≤ a i) (h : ∀ i ∈ I, (∑ t ∈ Finset.range (i+1), a t) < b) :
    (∑ t ∈ I, a t) ≤ b := by
  rcases I.eq_empty_or_nonempty with rfl | hi
  · simpa using hb
  have hin : I ⊆ Finset.range (I.max' hi+1) := fun i hi' =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' I i hi'))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hin (fun i _ _ => ha i)).trans (h _ (I.max'_mem hi)).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deletion_budget {α : Type*} [DecidableEq α] (C : Finset α) (a : ℕ → α → ℝ)
    {δ : ℝ} (hd : 0 ≤ δ) (ha : ∀ t c, c ∈ C → 0 ≤ a t c)
    (I J : Finset ℕ) (cl : ℕ → α)
    (hi : ∀ t ∈ I, total C (cumulative a) (t+1) < 3*δ)
    (hj : ∀ t ∈ J, Coherent C (cumulative a) δ (t+1) (cl t)) :
    (∑ t ∈ I, total C a t)+(∑ t ∈ J, outside C a t (cl t)) ≤ 4*δ := by
  have hb := subthreshold_sum I (total C a) (by positivity : 0 ≤ 3*δ)
    (fun t => Finset.sum_nonneg (fun c hc => ha t c hc))
    (fun t ht => (total_cumulative C a (t+1)) ▸ hi t ht)
  have hc : (∑ t ∈ J, outside C a t (cl t)) ≤ δ := by
    rcases J.eq_empty_or_nonempty with rfl | ⟨t₀,ht₀⟩
    · simpa using hd
    let c := cl t₀
    have he (i : ℕ) (hi : i ∈ J) : cl i = c := coherent_class hd
      (fun z hz => cumulative_mono a z (fun j => ha j z hz))
      (fun t z hz => Finset.sum_nonneg (fun j _ => ha j z hz)) (hj i hi) (hj t₀ ht₀)
    have heq : (∑ t ∈ J, outside C a t (cl t)) = ∑ t ∈ J, outside C a t c :=
      Finset.sum_congr rfl (fun t ht => by rw [he t ht])
    rw [heq]
    apply subthreshold_sum J (fun j => outside C a j c) hd
      (fun t => Finset.sum_nonneg (fun z hz => ha t z (Finset.mem_of_mem_erase hz)))
    intro t ht
    rw [← outside_cumulative,← he t ht]
    exact (hj t ht).2.2
  linarith
end Diameter100.Propagation
namespace Diameter100.Propagation
open scoped Classical
end Diameter100.Propagation
namespace Diameter100.Propagation
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem assign_coordinates {α β : Type*} [DecidableEq α] [DecidableEq β] (T : Finset (α × β))
    {p q : ℝ} (hp : 0 < p) (ht : (T.card:ℝ) ≤ p*q) :
    ∃ U ⊆ T, (∀ x, ((U.filter fun t => t.1=x).card:ℝ) ≤ p) ∧
      ∀ y, (((T\U).filter fun t => t.2=y).card:ℝ) ≤ q := by
  classical
  let row := fun x : α => T.filter fun t => t.1=x
  let B := (T.image Prod.fst).filter fun x => p < (row x).card
  let U := T.filter fun t => t.1 ∉ B
  have hb : (B.card:ℝ)*p ≤ T.card := calc
    _ = ∑ _x ∈ B, p := by simp
    _ ≤ ∑ x ∈ B, ((row x).card:ℝ) := Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2.le)
    _ = ((T.filter fun t => t.1 ∈ B).card:ℝ) := by
      exact_mod_cast Finset.sum_card_fiberwise_eq_card_filter T B Prod.fst
    _ ≤ _ := Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset ..))
  have hB : (B.card:ℝ) ≤ q := le_of_mul_le_mul_right (hb.trans (by simpa only [mul_comm p q] using ht)) hp
  refine ⟨U,Finset.filter_subset ..,?_,?_⟩
  · intro x
    by_cases hx : p < (row x).card
    · have he : (U.filter fun t => t.1=x) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro t ht
        obtain ⟨hu,he⟩ := Finset.mem_filter.mp ht
        obtain ⟨ht,hn⟩ := Finset.mem_filter.mp hu
        exact hn (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ht,he ▸ hx⟩)
      simpa only [he,Finset.card_empty,Nat.cast_zero] using hp.le
    exact (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _
      (show U ⊆ T from Finset.filter_subset ..)))).trans (le_of_not_gt hx)
  intro y
  let V := (T\U).filter fun t => t.2=y
  have hV : V.image Prod.fst ⊆ B := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hT,hU⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp ht).1
    by_contra hn
    exact hU (Finset.mem_filter.mpr ⟨hT,hn⟩)
  have hinj : Set.InjOn Prod.fst (V : Set (α × β)) := by
    intro a ha b hb h
    exact Prod.ext h ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have hn : V.card ≤ B.card := (Finset.card_image_of_injOn hinj).symm.le.trans (Finset.card_le_card hV)
  exact (Nat.cast_le.mpr hn).trans hB
end Diameter100.Propagation
namespace Diameter100.Propagation
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem other_match {e : Link} {r : Label} (hm : Match e.1 e.2) (ht : Touch e r) :
    Match (other e r) r := by
  rcases other_spec ht with h | h
  · exact (show Match r (other e r) from (congrArg (fun u : Link => Match u.1 u.2) h).mp hm).symm
  exact (congrArg (fun u : Link => Match u.1 u.2) h).mp hm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem listed_edge {α : Type*} (Q : Finset α) (U V : Circle → Finset α)
    (I : Finset Motion) (f : α → Motion) {δ : ℝ} (hQ : ∀ z, U z ⊆ Q)
    (hV : ∀ z, V z ⊆ U z) (hweight : δ ≤ weight V)
    (hoff : weight (fun z => (U z).filter fun e => f e ∉ I) < δ) :
    ∃ z, ∃ e ∈ V z, f e ∈ I := by
  classical
  by_contra! hn
  have hle : weight V ≤ weight (fun z => (U z).filter fun e => f e ∉ I) := by
    apply angleMean.mono (Bnd.count (fun z => (hV z).trans (hQ z)))
      (Bnd.count (fun z => (Finset.filter_subset ..).trans (hQ z)))
    intro z
    exact Nat.cast_le.mpr (Finset.card_le_card (fun e he => Finset.mem_filter.mpr ⟨hV z he,hn z e he⟩))
  exact hoff.not_ge (hweight.trans hle)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def incidentAbove (E : Circle → Finset Link) (D : ℝ) (r : Label) (z : Circle) :=
  (E z).filter fun e => Touch e r ∧ D ≤ span e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def reflection (r : Label) (e : Link) := motion true (other e r) r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graph_detection (A : Finset Plane) (hsep : Separated A) (E : Circle → Finset Link)
    (hE : ∀ z, Ready (A ×ˢ A) z (E z)) (I : Finset Motion) (r : Label) (D δ : ℝ)
    (hoff : weight (LocalList.incidentFar E I D r) < δ)
    (hactive : δ ≤ weight (incidentAbove E D r)) :
    (∃ f ∈ I, Carries true f r) ∧
    ((∀ c : Circle, δ ≤ weight (fun z => (incidentAbove E D r z).filter fun e =>
        (reflection r e).1 ≠ c ∧ ((reflection r e).1:ℂ) ≠ -(c:ℂ))) →
      ∃ f ∈ I, ∃ g ∈ I, Carries true f r ∧ Carries true g r ∧
        f.1 ≠ g.1 ∧ (f.1:ℂ) ≠ -(g.1:ℂ)) := by
  classical
  let U := incidentAbove E D r
  let Q := (A ×ˢ A) ×ˢ (A ×ˢ A)
  have hu : ∀ z, U z ⊆ Q := fun z => (Finset.filter_subset ..).trans (hE z).1.sub
  have ho : weight (fun z => (U z).filter fun e => reflection r e ∉ I) < δ := by
    convert hoff using 2
    funext z
    ext e
    simp [U,incidentAbove,LocalList.incidentFar,reflection,and_assoc]
  have hc (z : Circle) (e : Link) (he : e ∈ U z) : Carries true (reflection r e) r := by
    obtain ⟨h,ht,_⟩ := Finset.mem_filter.mp he
    exact ((other_match ((hE z).matches hsep h) ht).carried_by true).2
  obtain ⟨z,e,he,hf⟩ := listed_edge Q U U I (reflection r) hu (fun _ => Finset.Subset.refl _) hactive ho
  refine ⟨⟨_,hf,hc z e he⟩,?_⟩
  intro hvar
  let c := (reflection r e).1
  let V := fun z => (U z).filter fun j => (reflection r j).1 ≠ c ∧ ((reflection r j).1:ℂ) ≠ -(c:ℂ)
  obtain ⟨z',j,hj,hg⟩ := listed_edge Q U V I (reflection r) hu (fun _ => Finset.filter_subset ..) (hvar c) ho
  obtain ⟨hj,hd,hop⟩ := Finset.mem_filter.mp hj
  exact ⟨_,hg,_,hf,hc z' j hj,hc z e he,hd,hop⟩
end Diameter100.Propagation
namespace Diameter100.Propagation
open scoped Classical
open Diameter100.Dyadic LocalList
end Diameter100.Propagation
namespace Diameter100.LocalList
open scoped Classical Pointwise
open Scales Diameter100.Dyadic Diameter100.Directions
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem source_exceptions (R : Finset Label) {s P : ℝ} (Cov : Label → Prop) (Good : Plane → Prop)
    (h : ∀ T ⊆ R, s^2 ≤ P*T.card → (∀ t ∈ T, Cov t) → ∃ x ∈ T.image Prod.fst, Good x) :
    ∃ W ⊆ R, P*W.card < s^2 ∧ ∀ t ∈ R, t ∉ W → Cov t → Good t.1 := by
  classical
  let W := R.filter fun t => Cov t ∧ ¬ Good t.1
  have hw : W ⊆ R := Finset.filter_subset ..
  refine ⟨W,hw,?_,?_⟩
  · by_contra! hn
    obtain ⟨x,hx,hgood⟩ := h W hw hn (fun t ht => (Finset.mem_filter.mp ht).2.1)
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp ht).2.2 hgood
  intro t ht hn hc
  by_contra hbad
  exact hn (Finset.mem_filter.mpr ⟨ht,hc,hbad⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def AngularGood (X : Finset Plane) (g : Shift) (w n : ℕ) (l u B : ℝ) (x : Plane) : Prop :=
  ∀ E : Finset ℕ, (∀ i ∈ E, depthStride w < i ∧ i ≤ n+depthStride w ∧
    l*(2:ℝ)^i ≤ (cell X g i (address g i x)).card ∧
    ((cell X g i (address g i x)).card:ℝ) ≤ u*(2:ℝ)^i) →
    angularCost X g x E B ≤ 6000000*u*(1+Real.log w)^2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def LevelsGood (X : Finset Plane) (g : Shift) (w n : ℕ) (l : ℝ) (x : Plane) : Prop :=
  ∀ E : Finset ℕ, (∀ i ∈ E, i ≤ n ∧ l*(2:ℝ)^i ≤ (cell X g i (address g i x)).card) →
    (E.card:ℝ) ≤ scaleLimit w
end Diameter100.LocalList
namespace Diameter100.LocalList
open scoped Classical Pointwise
open Scales Diameter100.Dyadic Diameter100.Directions
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem angular_exceptions (X Y : Finset Plane) (T : Finset Label) (I : Finset Motion)
    (q : Bool) {s P K : ℝ} (hP : 1 ≤ P) (hs : 512*(2*P^2)^7 ≤ s)
    (hI : (I.card:ℝ) ≤ P*s) (hX : (X.card:ℝ) ≤ P*s) (hY : (Y.card:ℝ) ≤ P*s)
    (hT : T ⊆ X ×ˢ Y)
    (hcircle : ∀ c : Plane, ∀ r : ℝ, 0 < r →
      ((Y.filter fun y => dist y c = r).card:ℝ) ≤ s/(4*Direct.captureLoss (2*P^2)*(2*P^2)^2))
    (hK : 1 ≤ K) (hd : 64*256^2*Direct.angleLoss (2*P^2)^24 ≤ K)
    {w : ℕ} (hw : 2048 ≤ w) (hprog : Progressions K w) (hKw : K^4 ≤ w)
    (hpop : 8*P*Direct.angleLoss (2*P^2)^3 ≤ w) {A : Finset Plane}
    (hA : Maximal A) (hXA : X ⊆ A) (hM : 2*density A ≤ w)
    (g : Shift) {l u B : ℝ} (hl : 1 ≤ l*w) (hu : 0 ≤ u) (hB : 0 ≤ B) (hBu : B ≤ u*w) (n : ℕ) :
    ∃ W ⊆ T, P*W.card < s^2 ∧ ∀ t ∈ T, t ∉ W → (∃ f ∈ I, Carries q f t) →
      AngularGood X g w n l u B t.1 := by
  apply source_exceptions T _ _
  intro S hS hbig hc
  exact covered_angular_point X Y S I q hP hs hI hX hY (hS.trans hT) hbig hc hcircle hK hd hw
    hprog hKw hpop hA hXA hM g hl hu hB hBu n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem level_exceptions (X Y : Finset Plane) (T : Finset Label) (I : Finset Motion)
    {s P : ℝ} {h L D Q : ℕ} (hP : 1 ≤ P) (hs : 512*(2*(4*P)^2)^7 ≤ s)
    (hI : (I.card:ℝ) ≤ P*s) (hX : (X.card:ℝ) ≤ P*s) (hY : (Y.card:ℝ) ≤ P*s)
    (hT : T ⊆ X ×ˢ Y)
    (hcircle : ∀ S ∈ ({X,Y} : Finset (Finset Plane)), ∀ c : Plane, ∀ r : ℝ, 0 < r →
      ((S.filter fun y => dist y c = r).card:ℝ) ≤ s/(4*Direct.captureLoss (2*(4*P)^2)*(2*(4*P)^2)^2))
    (hh : (h:ℝ) ≤ s/(8*Direct.angleLoss (2*(4*P)^2)^3)) (hh' : 0 < h)
    (hD : 64*256^2*Direct.angleLoss (2*(4*P)^2)^24 ≤ (D:ℝ))
    (hlarge : (2*(X.card:ℝ)*Y.card*(I.card*L))*P < s^2*h*h)
    (hQX : X.card ≤ Q*(L+1)) (hQY : Y.card ≤ Q*(L+1))
    {A : Finset Plane} (hA : Maximal A) (hXA : X ⊆ A) {c : Plane} (hin : ∀ x ∈ X, dist x c ≤ s)
    {K M V l : ℝ} (hK : 0 < K) (hM : 0 < M) (hV : 0 < V) (hl : 0 ≤ l)
    (hd : ((2*D+2*D^4*Q^2 : ℕ):ℝ) ≤ K) (hden : density A ≤ M) (hpop : s/V ≤ h)
    (hsmall : 2*(2*K^3)*M*V < s) (w : ℕ) (hw : 1000 ≤ w) (hmethod : K^5 ≤ Real.log w ∨ (Scales.Progressions K w ∧ 2*K^4 ≤ w))
    (hW : 2*K^3 ≤ w) (hWM : 2*M ≤ w) (hang : 2*(2*(2*K^3)*M*V)^2 ≤ w)
    (hcharge : 4*(X.card:ℝ) ≤ l*(w:ℝ)^2*h) (g : Dyadic.Shift) (n : ℕ) :
    ∃ W ⊆ T, P*W.card < s^2 ∧ ∀ t ∈ T, t ∉ W →
      (∃ f ∈ I, ∃ g ∈ I, Carries true f t ∧ Carries true g t ∧ f.1 ≠ g.1 ∧ (f.1:ℂ) ≠ -(g.1:ℂ)) →
      LevelsGood X g w n l t.1 := by
  apply source_exceptions T _ _
  intro S hS hbig hc
  have hp : 0 < P := by linarith
  have hsz : 0 < s := lt_of_lt_of_le (by positivity) hs
  have ht : S.Nonempty := by
    by_contra! hh
    simp only [hh,Finset.card_empty,Nat.cast_zero,mul_zero] at hbig
    exact (sq_pos_of_pos hsz).not_ge hbig
  have hcmp : (2*(X.card:ℝ)*Y.card*(I.card*L))*P < ((S.card:ℝ)*h*h)*P := calc
    _ < s^2*h*h := hlarge
    _ ≤ (P*S.card)*h*h := by gcongr
    _ = _ := by ring
  have h₁ := lt_of_mul_lt_mul_right hcmp hp.le
  have h₂ : 2*X.card*Y.card*(I.card*L) < S.card*h*h := by exact_mod_cast h₁
  exact covered_level_point_of_method X Y S I hP hs hI hX hY (hS.trans hT) hbig ht hc hcircle hh hh'
    hD h₂ hQX hQY hA hXA hin hK hM hV hl hd hden hpop hsmall w hw hmethod hW hWM hang hcharge g n
end Diameter100.LocalList
namespace Diameter100.Propagation
open scoped Classical ComplexConjugate
open Diameter100.Dyadic Directions
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def frame (srcSide : Bool) (β ψ : Circle) : Circle :=
  if srcSide then β*ψ⁻¹ else β⁻¹*ψ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def coordinate (srcSide : Bool) (r : Label) : Plane := if srcSide then r.1 else r.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem frame_mean (side : Bool) (β : Circle) (f : Circle → ℝ) (hf : Bnd f) :
    angleMean.val (fun ψ => f (frame side β ψ)) = angleMean.val f := by
  cases side
  · exact angleMean_rotate β⁻¹ f hf
  exact (angleMean_invert (fun ψ => f (β*ψ))).trans (angleMean_rotate β f hf)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem frame_distance {b r : Label} (hm : Match b r) (side : Bool) (ψ : Circle) :
    dist ψ (doubled (vec (coordinate side b) (coordinate side r))) =
      dist (frame side (improper b r) ψ) (proper b r) := by
  cases side
  · change dist ψ (doubled (vec b.2 r.2)) = dist ((improper b r)⁻¹*ψ) (proper b r)
    rw [hm.phase_tgt,← circle_mul_dist (improper b r) ((improper b r)⁻¹*ψ)]
    simp
  change dist ψ (doubled (vec b.1 r.1)) = dist (improper b r*ψ⁻¹) (proper b r)
  rw [← circle_mul_dist ψ (improper b r*ψ⁻¹)]
  rw [show ψ*(improper b r*ψ⁻¹) = improper b r by simp,hm.phase_src,mul_comm ψ (proper b r),
    circle_mul_dist,dist_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem other_close {e : Link} {r : Label} (ht : Touch e r) {θ : Circle}
    (h : dist (mark (rot θ) e.1) (mark (rot θ) e.2) ≤ 1/4) :
    dist (mark (rot θ) (other e r)) (mark (rot θ) r) ≤ 1/4 := by
  rcases other_spec ht with h₁ | h₂
  · have hh := (congrArg (fun u : Link => dist (mark (rot θ) u.1) (mark (rot θ) u.2) ≤ 1/4) h₁).mp h
    exact (dist_comm (mark (rot θ) r) (mark (rot θ) (other e r))) ▸ hh
  exact (congrArg (fun u : Link => dist (mark (rot θ) u.1) (mark (rot θ) u.2) ≤ 1/4) h₂).mp h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem arc_of_lift {A X : Finset Plane} {P : Finset Link} (hsep : Separated A) (side : Bool)
    (β ψ : Circle) (r : Label) (g : Shift) (i : ℕ) (he : Ready (A ×ˢ A) (frame side β ψ) P)
    {e : Link} (hp : e ∈ P) (ht : Touch e r) (hf : (reflection r e).1 = β)
    (ha : coordinate side (other e r) ∈ annularRow X g (coordinate side r) i) :
    dist ψ (doubled (vec (coordinate side (other e r)) (coordinate side r))) ≤ 10/(2:ℝ)^i := by
  let b := other e r
  have hm : Match b r := other_match (he.matches hsep hp) ht
  have hb : improper b r = β := hf
  have hclose := other_close ht (he.2 e hp)
  rw [hm.displacement] at hclose
  rw [frame_distance hm, hb]
  apply (le_div_iff₀ (by positivity)).mpr
  have hlo : (2:ℝ)^i/8 ≤ dist b.1 r.1 := by
    have hh := (Finset.mem_filter.mp ha).2.1
    cases side
    · exact hh.trans_eq hm.2.symm
    exact hh
  have hmul := mul_le_mul_of_nonneg_left hlo (dist_nonneg (x:=frame side β ψ) (y:=proper b r))
  linarith only [hmul,hclose]
end Diameter100.Propagation
namespace Diameter100.Propagation
open scoped Classical
open Diameter100.Dyadic Directions
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lift_card {A X : Finset Plane} (hsep : Separated A) (side : Bool) (β ψ : Circle)
    (r : Label) (g : Shift) (i : ℕ) {E P : Finset Link} (he : Ready (A ×ˢ A) (frame side β ψ) E)
    (hP : P ⊆ E) (hp : ∀ e ∈ P, Touch e r ∧ (reflection r e).1 = β ∧
      coordinate side (other e r) ∈ annularRow X g (coordinate side r) i) :
    (P.card:ℝ) ≤ ∑ y ∈ annularRow X g (coordinate side r) i,
      arc (doubled (vec y (coordinate side r))) (10/(2:ℝ)^i) ψ := by
  classical
  let f := fun e : Link => coordinate side (other e r)
  let S := (annularRow X g (coordinate side r) i).filter
    (fun y => dist ψ (doubled (vec y (coordinate side r))) ≤ 10/(2:ℝ)^i)
  have hcar (e : Link) (h : e ∈ P) : Carries true (atLabel true β r) (other e r) := by
    have hm := (other_match (he.matches hsep (hP h)) (hp e h).1).carried_by true
    have hEq : atLabel true β r = reflection r e := (hp e h).2.1 ▸ hm.2.atLabel
    exact hEq ▸ hm.1
  have hinj : Set.InjOn f (P : Set Link) := by
    intro e h₁ j h₂ heq
    have hh : other e r = other j r := by
      by_contra hne
      have hm := (hcar e h₁).matches (hcar j h₂) hne
      cases side
      · exact hm.target_ne heq
      exact hm.1 heq
    apply he.1.inj e (hP h₁) j (hP h₂) r (hp e h₁).1 (hp j h₂).1
    rw [(he.matches hsep (hP h₁)).proper_other (hp e h₁).1,
      (he.matches hsep (hP h₂)).proper_other (hp j h₂).1,hh]
  have hsub : P.image f ⊆ S := by
    intro y hy
    obtain ⟨e,h,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨ht,hf,ha⟩ := hp e h
    exact Finset.mem_filter.mpr ⟨ha,arc_of_lift hsep side β ψ r g i he (hP h) ht hf ha⟩
  have hc := (Finset.card_image_of_injOn hinj).symm.le.trans (Finset.card_le_card hsub)
  calc
    _ ≤ (S.card:ℝ) := by exact_mod_cast hc
    _ = _ := by simp [S,arc,ind,Finset.sum_boole]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pivot_charge (A X : Finset Plane) (hsep : Separated A) (side : Bool) (β : Circle)
    (r : Label) (g : Shift) (J : Finset ℕ) (E : Circle → Finset Link) (P : ℕ → Circle → Finset Link)
    {H B : ℝ} (hH : 0 ≤ H) (hB : H ≤ B) (he : ∀ z, Network (A ×ˢ A) z H (E z))
    (hp : ∀ i ∈ J, ∀ z, ∀ e ∈ P i z, e ∈ E z ∧ Touch e r ∧ (reflection r e).1 = β ∧
      coordinate side (other e r) ∈ annularRow X g (coordinate side r) i)
    (hdis : ∀ z, (J : Set ℕ).PairwiseDisjoint fun i => P i z) :
    (∑ i ∈ J, weight (P i)) ≤ angularCost X g (coordinate side r) J B := by
  classical
  let x := coordinate side r
  let Q := (A ×ˢ A) ×ˢ (A ×ˢ A)
  let count := fun i z => ((P i z).card:ℝ)
  have hb : ∀ i ∈ J, Bnd (count i) := fun i hi => Bnd.count (fun z e h => (he z).1.1.sub (hp i hi z e h).1)
  have hbc : ∀ i ∈ J, Bnd (fun ψ => count i (frame side β ψ)) := fun i hi =>
    Bnd.count (S:=Q) (fun ψ e h => (he _).1.1.sub (hp i hi (frame side β ψ) e h).1)
  have hchange : (∑ i ∈ J, weight (P i)) =
      angleMean.val (fun ψ => ∑ i ∈ J, count i (frame side β ψ)) := by
    rw [angleMean.sum J _ hbc]
    exact Finset.sum_congr rfl (fun i hi => (frame_mean side β (count i) (hb i hi)).symm)
  rw [hchange]
  apply angleMean.mono (Bnd.sum J _ hbc) ⟨B,fun ψ => by
    rw [abs_of_nonneg (le_min (hH.trans hB) (arcCount_nonneg ..))]
    exact min_le_left ..⟩
  intro ψ
  let θ := frame side β ψ
  apply le_min
  · have hs : J.biUnion (fun i => P i θ) ⊆ incident (E θ) r := by
      intro e h
      obtain ⟨i,hi,hh⟩ := Finset.mem_biUnion.mp h
      exact mem_incident.mpr ⟨(hp i hi θ e hh).1,(hp i hi θ e hh).2.1⟩
    have hcap := (Nat.cast_le.mpr (Finset.card_le_card hs)).trans (((he θ).degree hsep hH r).trans hB)
    rw [Finset.card_biUnion (hdis θ),Nat.cast_sum] at hcap
    exact hcap
  apply Finset.sum_le_sum
  intro i hi
  apply lift_card hsep side β ψ r g i (he θ).1 (fun e h => (hp i hi θ e h).1)
  exact fun e h => (hp i hi θ e h).2
end Diameter100.Propagation
namespace Diameter100.Propagation
open scoped Classical
open Diameter100.Dyadic Directions
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem assigned_mean {α : Type*} [DecidableEq α] (Y : Finset α) (J : Finset ℕ)
    (S : ℕ → Finset α) (v : α → ℕ → Circle → ℝ) (b : ℕ → Circle → ℝ)
    (hv : ∀ y ∈ Y, ∀ i ∈ J, Bnd (v y i)) {m H B : ℝ} (hm : 0 ≤ m) (hB : 0 ≤ B)
    (hcap : Y.card*H ≤ m*B) (hs : ∀ i ∈ J, (S i).card ≤ m)
    (hdeg : ∀ y ∈ Y, ∀ ψ, (∑ i ∈ J, v y i ψ) ≤ H)
    (hzero : ∀ y ∈ Y, ∀ i ∈ J, y ∉ S i → ∀ ψ, v y i ψ = 0)
    (hb : ∀ i ∈ J, ∀ ψ, 0 ≤ b i ψ)
    (hrow : ∀ y ∈ Y, ∀ i ∈ J, ∀ ψ, v y i ψ ≤ b i ψ) :
    (∑ y ∈ Y, ∑ i ∈ J, angleMean.val (v y i)) ≤
      m*angleMean.val (fun ψ => min B (∑ i ∈ J, b i ψ)) := by
  classical
  let cost := fun ψ => min B (∑ i ∈ J, b i ψ)
  have hc : Bnd cost := ⟨B,fun ψ => by
    change |min B _| ≤ B
    rw [abs_of_nonneg (le_min hB (Finset.sum_nonneg (fun i hi => hb i hi ψ)))]
    exact min_le_left ..⟩
  have hv' := fun y hy => Bnd.sum J (v y) (hv y hy)
  calc
    _ = angleMean.val (fun ψ => ∑ y ∈ Y, ∑ i ∈ J, v y i ψ) := by
      rw [angleMean.sum Y _ hv']
      exact Finset.sum_congr rfl (fun y hy => (angleMean.sum J (v y) (hv y hy)).symm)
    _ ≤ angleMean.val (fun ψ => m*cost ψ) := by
      apply angleMean.mono (Bnd.sum Y _ hv') (hc.scale m)
      intro ψ
      dsimp only [cost]
      rw [mul_min_of_nonneg _ _ hm]
      apply le_min
      · exact (Finset.sum_le_sum (fun y hy => hdeg y hy ψ)).trans (by simpa using hcap)
      rw [Finset.sum_comm,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      calc
        _ = ∑ y ∈ Y, (if y ∈ S i then v y i ψ else 0) := Finset.sum_congr rfl (fun y hy => by
          by_cases hh : y ∈ S i <;> simp [hh, hzero y hy i hi])
        _ = ∑ y ∈ Y.filter (fun y => y ∈ S i), v y i ψ := (Finset.sum_filter ..).symm
        _ ≤ ∑ _y ∈ Y.filter (fun y => y ∈ S i), b i ψ := Finset.sum_le_sum (fun y hy =>
          hrow y (Finset.mem_filter.mp hy).1 i hi ψ)
        _ = ((Y.filter (fun y => y ∈ S i)).card:ℝ)*b i ψ := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((Nat.cast_le.mpr (Finset.card_le_card (fun y hy => (Finset.mem_filter.mp hy).2))).trans (hs i hi)) (hb i hi ψ)
    _ = _ := angleMean.scale m hc
end Diameter100.Propagation
namespace Diameter100.Propagation
open scoped Classical
open Diameter100.Dyadic Directions
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem partner_charge {α : Type*} [DecidableEq α] (Y : Finset α) (J : Finset ℕ) (S : ℕ → Finset α)
    (A X : Finset Plane) (hsep : Separated A) (side : Bool) (β : α → Circle)
    (r : α → Label) (x : Plane) (hx : ∀ y ∈ Y, coordinate side (r y) = x) (g : Shift)
    (E : Circle → Finset Link) (P : α → ℕ → Circle → Finset Link)
    {H B m : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B) (hm : 0 ≤ m) (hcap : Y.card*H ≤ m*B)
    (he : ∀ z, Network (A ×ˢ A) z H (E z))
    (hs : ∀ i ∈ J, (S i).card ≤ m)
    (hp : ∀ y ∈ Y, ∀ i ∈ J, ∀ z, ∀ e ∈ P y i z, e ∈ E z ∧ Touch e (r y) ∧
      (reflection (r y) e).1 = β y ∧ y ∈ S i ∧ coordinate side (other e (r y)) ∈ annularRow X g x i)
    (hdis : ∀ y ∈ Y, ∀ z, (J : Set ℕ).PairwiseDisjoint fun i => P y i z) :
    (∑ y ∈ Y, ∑ i ∈ J, weight (P y i)) ≤ m*angularCost X g x J B := by
  classical
  let v := fun y i ψ => ((P y i (frame side (β y) ψ)).card:ℝ)
  let b := fun i ψ => ∑ z ∈ annularRow X g x i, arc (doubled (vec z x)) (10/(2:ℝ)^i) ψ
  let Q := (A ×ˢ A) ×ˢ (A ×ˢ A)
  have hsub (y) (hy : y ∈ Y) (i) (hi : i ∈ J) (z) : P y i z ⊆ Q := fun e h =>
    (he z).1.1.sub (hp y hy i hi z e h).1
  have hv : ∀ y ∈ Y, ∀ i ∈ J, Bnd (v y i) := fun y hy i hi =>
    Bnd.count (fun _ => hsub y hy i hi _)
  have heq : (∑ y ∈ Y, ∑ i ∈ J, weight (P y i)) = ∑ y ∈ Y, ∑ i ∈ J, angleMean.val (v y i) :=
    Finset.sum_congr rfl (fun y hy => Finset.sum_congr rfl (fun i hi =>
      (frame_mean side (β y) (fun θ => ((P y i θ).card:ℝ)) (Bnd.count (hsub y hy i hi))).symm))
  rw [heq]
  apply assigned_mean Y J S v b hv hm hB hcap hs
  · intro y hy ψ
    let θ := frame side (β y) ψ
    have hU : J.biUnion (fun i => P y i θ) ⊆ incident (E θ) (r y) := by
      intro e he'
      obtain ⟨i,hi,hj⟩ := Finset.mem_biUnion.mp he'
      exact mem_incident.mpr ⟨(hp y hy i hi θ e hj).1,(hp y hy i hi θ e hj).2.1⟩
    have hh := (Nat.cast_le.mpr (Finset.card_le_card hU)).trans ((he θ).degree hsep hH (r y))
    rw [Finset.card_biUnion (hdis y hy θ),Nat.cast_sum] at hh
    exact hh
  · intro y hy i hi hn ψ
    have hh : P y i (frame side (β y) ψ) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun e he => hn (hp y hy i hi _ e he).2.2.2.1)
    simp [v,hh]
  · intro i _ ψ
    exact Finset.sum_nonneg (fun _ _ => (ind_bounds _ _).1)
  intro y hy i hi ψ
  have hl := lift_card (X:=X) hsep side (β y) ψ (r y) g i (he _).1
    (P:=P y i (frame side (β y) ψ)) (fun e h => (hp y hy i hi _ e h).1) (fun e h => by
      obtain ⟨_,ht,hf,_,hr⟩ := hp y hy i hi _ e h
      exact ⟨ht,hf,(hx y hy) ▸ hr⟩)
  simpa only [hx y hy] using hl
end Diameter100.Propagation
namespace Diameter100.Propagation
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coherent_saving {a u v d σ W : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hd : 0 ≤ d) (hw : 0 ≤ W) (hprod : u*v ≤ 4*d^2)
    (h₁ : W ≤ a*min u v) (h₂ : W ≤ a*Real.sqrt σ*(u+v)) :
    W ≤ 3*a*d*Real.sqrt (Real.sqrt σ) := by
  have hmin : min u v*(u+v) ≤ 2*(u*v) := by
    rcases le_total u v with hh | hh
    · rw [min_eq_left hh]
      nlinarith only [mul_le_mul_of_nonneg_left hh hu]
    rw [min_eq_right hh]
    nlinarith only [mul_le_mul_of_nonneg_left hh hv]
  have hx := mul_le_mul h₁ h₂ hw (mul_nonneg ha (le_min hu hv))
  have hy : W^2 ≤ (3*a*d*Real.sqrt (Real.sqrt σ))^2 := calc
    _ ≤ (a*min u v)*(a*Real.sqrt σ*(u+v)) := by simpa only [pow_two] using hx
    _ = (a^2*Real.sqrt σ)*(min u v*(u+v)) := by ring
    _ ≤ (a^2*Real.sqrt σ)*(2*(4*d^2)) := mul_le_mul_of_nonneg_left
      (hmin.trans (mul_le_mul_of_nonneg_left hprod (by norm_num))) (by positivity)
    _ ≤ _ := by
      rw [mul_pow,Real.sq_sqrt (Real.sqrt_nonneg σ)]
      nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg a) (sq_nonneg d)) (Real.sqrt_nonneg σ)]
  exact le_of_sq_le_sq hy (by positivity)
end Diameter100.Propagation
namespace Diameter100.Iteration
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem geometric_budget {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 1 ≤ a → ∀ J : Finset ℕ,
      (∑ j ∈ J, r^j*(a+j)^k) ≤ C*a^k := by
  let v := fun j : ℕ => r^j+(j:ℝ)^k*r^j
  have hv : Summable v := (summable_geometric_of_lt_one hr hr').add
    (summable_pow_mul_geometric_of_norm_lt_one k (by simpa only [Real.norm_eq_abs,abs_of_nonneg hr] using hr'))
  have hpos (j : ℕ) : 0 ≤ v j := by dsimp [v]; positivity
  refine ⟨(2:ℝ)^k*∑' j, v j,mul_nonneg (by positivity) (tsum_nonneg hpos),?_⟩
  intro a ha J
  have ha' : 0 ≤ a := by linarith
  have hsub (j : ℕ) : r^j*(a+j)^k ≤ ((2:ℝ)^k*a^k)*v j := by
    rcases j with _ | j
    · have hp := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=k)
      simp only [Nat.cast_zero,add_zero,pow_zero,one_mul,mul_one,v]
      calc
        a^k ≤ 2^k*a^k := le_mul_of_one_le_left (by positivity) hp
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
    have hj : (1:ℝ) ≤ (j+1:ℕ) := by exact_mod_cast (Nat.succ_pos j)
    have hh : a+(j+1:ℕ) ≤ (2*a)*(j+1:ℕ) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hj),ha,hj]
    calc
      _ ≤ r^(j+1)*((2*a)*(j+1:ℕ))^k := by gcongr
      _ = (2^k*a^k)*((j+1:ℕ)^k*r^(j+1):ℝ) := by simp only [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg hr _)) (by positivity)
  calc
    _ ≤ ∑ j ∈ J, (2^k*a^k)*v j := Finset.sum_le_sum (fun j _ => hsub j)
    _ = (2^k*a^k)*∑ j ∈ J, v j := (Finset.mul_sum ..).symm
    _ ≤ (2^k*a^k)*∑' j, v j := mul_le_mul_of_nonneg_left (hv.sum_le_tsum J (fun j _ => hpos j)) (by positivity)
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem density_bins {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 1 ≤ a → ∀ (I : Finset ℕ) (J : ℕ → Finset ℕ),
      (∑ i ∈ I, ∑ j ∈ J i, r^i*r^j*(a+i+j)^k) ≤ C*a^k := by
  obtain ⟨C,hC,h⟩ := geometric_budget hr hr' k
  refine ⟨C^2,by positivity,?_⟩
  intro a ha I J
  calc
    _ = ∑ i ∈ I, r^i*∑ j ∈ J i, r^j*(a+i+j)^k := Finset.sum_congr rfl (fun _ _ => by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring)
    _ ≤ ∑ i ∈ I, r^i*(C*(a+i)^k) := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
      (h _ (by have := Nat.cast_nonneg (α:=ℝ) i; linarith) _) (pow_nonneg hr _))
    _ = C*∑ i ∈ I, r^i*(a+i)^k := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    _ ≤ C*(C*a^k) := mul_le_mul_of_nonneg_left (h a ha I) hC
    _ = _ := by ring
end Diameter100.Iteration

