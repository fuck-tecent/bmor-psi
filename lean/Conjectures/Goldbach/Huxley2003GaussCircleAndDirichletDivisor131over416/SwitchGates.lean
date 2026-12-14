import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.SwitchCells

/-!
Uniform det-one spacing with an explicit, possibly enlarged repeat factor.
The estimate retains the actual number of riders, not merely the full scale.
Both the original shortened cells and the switched triangular cells have
exact polygon, residue and endpoint gates. Error is summed over the entire
carriage before returning a bound for each class.
-/

/- RotateCrate -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider
open scoped Classical
variable {Q σ : ℤ} {L j i W r k M C Z : ℕ} {X Y : Rider} {p x y : Ray} {P S : Finset Ray}
  {D H R T t a E F B : ℝ} {J : Finset Rider}


theorem fleet_crate (g : Fleet D R J) (hr : 2≤ R) (hW : R≤ W)
    (hD : D≤ W) (hQ : Q≤ W) (hq : ∀ X ∈ J,Ready Q σ X)
    (hm : (M:ℝ) ≤ 2*W) :
    Crate Q σ W J (carriage M L) := by
  have hQW := hQ
  have hg : (M:ℤ) ≤ 2*(W:ℤ) := by exact_mod_cast hm
  have hbody (x : Ray) (hx : x ∈ carriage M L) :
      0≤ x.1 ∧ x.1≤ 2*(W:ℤ) ∧ 0≤ x.2 ∧ x.2≤ 2*(W:ℤ) := by
    have h := carriage_mem.mp hx
    obtain ⟨h1,h2,h3,h4⟩ := h.in_square
    exact ⟨h1,h3.trans hg,h2,by exact_mod_cast h4.trans (h.hvu.trans hm)⟩
  refine ⟨by exact_mod_cast g.hD.trans hD,hq,?_,hbody,?_⟩
  · intro X hX
    have h := hq X hX
    have hq : 1≤ X.q := h.pos
    have hh := le_mul_of_one_le_right h.wind.1 hq
    have hu := h.wind.2.1
    unfold neighbor at hu
    linarith [h.right]
  · intro X hX x hx
    have h := hq X hX
    have hm := g.mark X hX
    have hq : 2≤ X.q := by exact_mod_cast hr.trans hm.qlo
    have hd : 0< D := by linarith [g.hD]
    have hb : 0< X.b := by exact_mod_cast hm.bpos (by linarith) hd
    have hs := h.lean_box hq hb
    have hq' := h.small.trans hQW
    have hb' : X.b ≤ 32*(W:ℤ)^2 := by
      have hle : (X.b:ℝ) ≤ 32*(W:ℝ)^2 := by
        refine hm.bhi.trans ?_
        rw [sq,←mul_assoc]
        have hr' := hW
        have hr0 : 0< R := by linarith
        gcongr
      exact_mod_cast hle
    obtain ⟨h1,h2,h3,h4⟩ := hbody x hx
    obtain ⟨ha,hb0⟩ := h.positive hq hb (carriage_mem.mp hx)
    refine ⟨ha,hb0,?_,?_⟩
    · simp only [lift]
      linarith [mul_le_mul hq' h2 h1 (by positivity),
        mul_le_mul (h.inside.trans hq') h4 h3 (by positivity)]
    · simp only [lift]
      linarith [mul_le_mul hb' h2 h1 (by positivity),
        mul_le_mul (hs.2.1.trans hb') h4 h3 (by positivity)]


theorem Crate.next_planes {A : ℤ} (g : Crate A (-σ) W J S) (hL : L≤ 2*W) :
    halfPlane J S (fun _ x => (L:ℤ)< x.1) (border W) ∧
    halfPlane J S (fun _ x => x.2< x.1) (border W) ∧
    halfPlane J S (fun Y x => curb Q σ Y≤ x.2) (border W) := by
  have h1 : (1:ℤ)≤ W := by exact_mod_cast g.one
  have h2 : (L:ℤ)≤ 2*W := by exact_mod_cast hL
  have h3 := (border_bound g.one).2
  have h4 := sq_nonneg (W:ℤ)
  have h5 : 2*W+1≤(border W:ℤ) := by linarith
  refine ⟨⟨fun _ => 1,fun _ => 0,fun _ => -(L:ℤ)-1,?_⟩,
    ⟨fun _ => 1,fun _ => -1,fun _ => -1,?_⟩,
    ⟨fun _ => 0,fun _ => 1,fun Y => -curb Q σ Y,?_⟩⟩
  all_goals
    intro Y hY x hx
    obtain ⟨ha,hb,hc,hd⟩ := g.body x hx
    obtain ⟨he,hf⟩ := curb_bounds Q σ Y
    dsimp only
    rw [←Int.ofNat_le,Int.natCast_natAbs,abs_le]
    simp only [one_mul,zero_mul,neg_mul]
    omega

theorem Crate.next_clip {A : ℤ} (g : Crate A (-σ) W J S) (hp : Polygon P W r k)
    {ξ : Rider → ℕ} {f : Rider → Ray → ℂ} {B : ℝ}
    (hL : L≤ 2*W) (Q : ℤ)
    (h : HorizontalCap J S ξ f B) (hb : 0≤ B) :
    HorizontalCap J S ξ (clipRay (passed Q σ L P) f) (B*(cropRate (border W))^(k+3)) := by
  obtain ⟨hr,a,b,t,hw,he⟩ := hp
  let F := fun i X x => 0≤ a i*(lift (-σ) X x).1+b i*(lift (-σ) X x).2+t i
  have hp (i : Fin k) (_ : i ∈ (univ:Finset (Fin k))) : halfPlane J S (F i) (border W) :=
    g.planes (hw i).1 (hw i).2.1 (hw i).2.2
  have hm (X : Rider) (hX : X ∈ J) (x : Ray) (hx : x ∈ S) :
      (((lift (-σ) X x).2.toNat:ℕ):ℝ)=(X.b:ℝ)*x.1+(-(σ:ℝ))*(X.s:ℝ)*x.2 := by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg (g.dims X hX x hx).2.1]
    simp [lift]
  have hres := h.residue hr hb (fun X x => (lift (-σ) X x).2.toNat)
    (fun X => X.b) (fun X => (-(σ:ℝ))*X.s) hm
  have hcut := hres.cuts univ F hb hp
  have hrate := zero_lt_one.trans_le (cropRate_one (border W))
  have h1 := hcut.half (by positivity) g.cell_planes.2
  have h2 := h1.half (by positivity) g.cell_planes.1
  rw [card_univ,Fintype.card_fin,clip_join,clip_join,clip_join,mul_assoc B,mul_assoc B,
    ←pow_succ,←pow_succ] at h2
  have hh := g.next_planes (Q:=Q) hL
  have h1 := hcut.half (by positivity) hh.2.2
  have h2 := h1.half (by positivity) hh.2.1
  have h3 := h2.half (by positivity) hh.1
  rw [card_univ,Fintype.card_fin,clip_join,clip_join,clip_join,clip_join,mul_assoc B,mul_assoc B,
    mul_assoc B,←pow_succ,←pow_succ,←pow_succ] at h3
  exact h3.congr (fun Y _ x _ => by simp [clipRay,passed,nextCell,F,he,and_assoc])

theorem folded_trace {A : Rider → Ray → Prop} (J : Finset Rider) (S V : Finset Ray)
    (τ : ℤ) (t a : ℝ)
    (he : ∀ f : Ray → ℂ, (∑ p ∈ V, f p) =
       ∑ X ∈ J, ∑ x ∈ S, clipRay A (fun X x => f (lift τ X x)) X x) :
    ‖∑ p ∈ V,tone t a p‖ ≤ traceL J S (clipRay A (Rider.mirror t a τ)) := by
  rw [←norm_star,star_sum,he]
  refine (norm_sum_le _ _).trans_eq ?_
  unfold traceL
  refine sum_congr rfl fun X _ => congrArg norm (sum_congr rfl fun x _ => ?_)
  by_cases h : A X x
  · simp [clipRay,h,tone,Rider.mirror,e_neg]
    congr 1;ring
  · simp [clipRay,h]


end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- RotateWatch -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider
open scoped Classical
variable {Q σ : ℤ} {L j i W r k M C Z : ℕ} {X Y : Rider} {p x y : Ray} {P S : Finset Ray}
  {D H R T t a E F B : ℝ} {J : Finset Rider}


variable {K A : ℝ}
structure Watch (J : Finset Rider) (σ : ℤ) (D R K F A : ℝ) (C Z : ℕ)  : Prop extends Fleet D R J where
  sign : |σ|=1
  depth0 : 0≤ K
  dmin : ∀ X ∈ J,F ≤ X.depth K
  dmax : ∀ X ∈ J,X.depth K ≤ Z
  cbox : ∀ X ∈ J,0 ≤ X.lean σ ∧ X.lean σ ≤ 1
  pos : 0< F
  factor : 1≤ A
  high : D*R^2 ≤ (A*F)^2
  low : F ≤ D*R^2
  wide : D ≤ A*F
  hfc : F ≤ C
  hc : 1≤ C
  hz : 1≤ Z

theorem Watch.grid (h : Watch J σ D R K F A C Z) (X : Rider) (hx : X ∈ J) :
    rowFrequency (hue C σ) (band Z K) X ∈ sampleGrid C Z := by
  have hF := h.pos
  have hc := h.cbox X hx
  exact mem_product.mpr ⟨(hue_ok h.hc hc.1 hc.2).1,
    (band_ok h.hz (hF.le.trans (h.dmin X hx)) (h.dmax X hx)).1⟩

theorem Watch.packing (h : Watch J σ D R K F A C Z) :
    repeats J (sampleGrid C Z) (rowFrequency (hue C σ) (band Z K)) ≤
      147968000000*A^2*D*R^2 := by
  have hD : 0< D := by linarith [h.hD]
  have hR : 0< R := by linarith [h.hR]
  have hF := h.pos
  have hA := h.factor
  have ht : D*(136*R^2/F) ≤ (136*A)*R^2 := by
    rw [←mul_div_assoc,div_le_iff₀ hF]
    exact (mul_le_mul_of_nonneg_right h.wide (by positivity : 0≤ 136*R^2)).trans_eq (by ring)
  have ht' : D*(136*R^2/F)^2 ≤ (136*A)^2*R^2 := by
    rw [div_pow,←mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hF)]
    calc
      _ = 136^2*R^2*(D*R^2) := by ring
      _ ≤ 136^2*R^2*(A*F)^2 := by gcongr;exact h.high
      _ = _ := by ring
  rw [show (147968000000:ℝ)*A^2=8000000*(136*A)^2 by ring]
  refine h.toFleet.repeat_normalized (by positivity) (by linarith) ht ht' _ h.grid ?_
  intro X hx Y hy he
  obtain ⟨h1,h2⟩ := Prod.mk.inj he
  obtain ⟨hx1,hx2⟩ := h.cbox X hx
  obtain ⟨hy1,hy2⟩ := h.cbox Y hy
  exact ⟨(h.mark X hx).depth_spacing (h.mark Y hy) hD hR h.depth0 hF h.hz
      (h.dmin _ hx) (h.dmax _ hx) (h.dmin _ hy) (h.dmax _ hy) h2,
    (h.mark X hx).hue_spacing (h.mark Y hy) hD hR h.sign hF h.low h.hc h.hfc
      hx1 hx2 hy1 hy2 h1⟩

def rent (J : Finset Rider) (A D R : ℝ) (M L C Z : ℕ) :=
  10^21*(J.card:ℝ)^2*A^2*D*R^2*(M:ℝ)^5*L*C*Z*(rayLogs M C)^4

theorem Watch.cost (h : Watch J σ D R K F A C Z) (hm : 1≤ M) (hl : 1≤ L) :
    sampleBound J (hue C σ) (band Z K) M L C Z ≤ rent J A D R M L C Z := by
  have hD : 0< D := by linarith [h.hD]
  have hM : ((2*M+1:ℕ):ℝ) ≤ 3*M := by exact_mod_cast (show 2*M+1 ≤ 3*M by omega)
  have hL : ((2*L+1:ℕ):ℝ) ≤ 3*L := by exact_mod_cast (show 2*L+1 ≤ 3*L by omega)
  have hp := h.packing
  unfold sampleBound
  calc
    _ ≤ (J.card:ℝ)^2 * (147968000000*A^2*D*R^2) *
        ((3*M:ℝ)*(3*L)*(60000000*C*Z*(M:ℝ)^4*(rayLogs M C)^4)) := by
          unfold repeats at hp ⊢
          gcongr
    _ = (147968000000*9*60000000)*(J.card:ℝ)^2*A^2*D*R^2*(M:ℝ)^5*L*C*Z*(rayLogs M C)^4 := by ring
    _ ≤ _ := by unfold rent;gcongr;norm_num

theorem Watch.estimate (h : Watch J σ D R K F A C Z)
    (hl : 1≤ L) (hml : L≤ M) (hmc : M^2 ≤ C) (hmz : M*L^2 ≤ Z)
    (hc : 16≤ C) (hs : Z*L ≤ M*C) (hb : ∀ x ∈ S, RayBox M L x)
    (hB : 0≤ B) (hcost : rent J A D R M L C Z ≤ B^4) :
    HorizontalCap J S (hue C σ) (fun i x => e (depth K i * tilt M L (lean σ i) x))
      (B*Real.exp 160) := by
  have hm := hl.trans hml
  have hF := h.pos
  have p : Panel J S (hue C σ) (band Z K) M L C Z B :=
    ⟨hm,hl,hml,hmc,h.hz,hmz,hb,(fun i hi => (mem_product.mp (h.grid i hi)).1),
      (fun i hi => (mem_product.mp (h.grid i hi)).2),hB,(h.cost hm hl).trans hcost⟩
  refine p.pencil hc hs (fun i hi => (h.cbox i hi).1) ?_ ?_
  · intro i hi
    exact (hue_ok h.hc (h.cbox i hi).1 (h.cbox i hi).2).2.2
  · intro i hi
    obtain ⟨_,h1,h2⟩ := band_ok h.hz (hF.le.trans (h.dmin i hi)) (h.dmax i hi)
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Watch.rephase (h : Watch J σ D R (depthScale t M L) F A C Z)
    (hl : 1≤ L) (hml : L≤ M) (hmc : M^2 ≤ C) (hmz : M*L^2 ≤ Z)
    (hc : 16≤ C) (hs : Z*L ≤ M*C) (hb : ∀ x ∈ S,RayBox M L x)
    (hB : 0≤ B) (hcost : rent J A D R M L C Z ≤ B^4) (a : ℝ) :
    HorizontalCap J S (hue C σ) (reflected t a M L σ) (B*Real.exp 160) := by
  have hh := h.estimate hl hml hmc hmz hc hs hb hB hcost
  let α := fun X : Rider => -a*X.q-t*Real.sqrt X.level
  let β := fun X : Rider => -a*σ*X.r-t*Real.sqrt X.level*X.lean σ
  refine (hh.phase α β).congr ?_
  intro X _ x _
  simp only [hRay,←e_add,reflected,α,β,crest,baseLine,lift]
  push_cast
  congr 1;ring


end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- RotateTariff -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider
open scoped Classical
variable {Q σ : ℤ} {L j i W r k M C Z : ℕ} {X Y : Rider} {p x y : Ray} {P S : Finset Ray}
  {D H R T t a E F B : ℝ} {J : Finset Rider}


variable {A V U G : ℝ}

/-- A numerical certificate before the polygon gates are applied. -/
structure Tariff (D R t F A V U G : ℝ) (J : Finset Rider) (W M L C Z : ℕ) : Prop where
  fleet : Fleet D R J
  radius : 2≤ R
  small : R≤ W
  slim : D≤ W
  mcap : (M:ℝ)≤ 2*W
  ml : L≤ M
  l : 1≤ L
  mc : M^2≤ C
  mz : M*L^2≤ Z
  c : 16≤ C
  z : 1≤ Z
  cz : Z*L≤ M*C
  depthLo : ∀ X ∈ J,F≤ depth (depthScale t M L) X
  depthHi : ∀ X ∈ J,depth (depthScale t M L) X≤ Z
  freq : 0≤ t
  pos : 0< F
  factor : 1≤ A
  high : D*R^2≤(A*F)^2
  low : F≤ D*R^2
  wide : D≤ A*F
  hfc : F≤ C
  g : 1≤ G
  cost : rent J A D R M L C Z ≤ (berth V U G W)^4
  mass : (J.card:ℝ)*(9*(M:ℝ)*L)*(10^15/G) ≤ 10^22*(V^2*U^2/G)
  error : ∀ X ∈ J, 128*t*L^4/((Real.sqrt X.level)^7*M^3) ≤ 10^15/G

theorem Tariff.watch (h : Tariff D R t F A V U G J W M L C Z)
    (hs : |σ|=1) (hq : ∀ X ∈ J,Ready Q σ X) :
    Watch J σ D R (depthScale t M L) F A C Z := by
  have ht := h.freq
  have hd : 0< D := by linarith [h.fleet.hD]
  refine ⟨h.fleet,hs,by unfold depthScale;positivity,h.depthLo,h.depthHi,?_,h.pos,h.factor,
    h.high,h.low,h.wide,h.hfc,by linarith [h.c],h.z⟩
  intro X hx
  have hr := h.fleet.mark X hx
  have hu : 2≤ X.q := by exact_mod_cast h.radius.trans hr.qlo
  have hb : 0< X.b := by exact_mod_cast hr.bpos (by linarith [h.radius]) hd
  exact ((hq X hx).lean_box hu hb).2.2

theorem Tariff.trace (h : Tariff D R t F A V U G J W M L C Z)
    (hs : |σ|=1) (hq : ∀ X ∈ J,Ready Q σ X) (hQ : Q≤ W)
    {Aperture : Rider → Ray → Prop} (a : ℝ)
    (hclip : ∀ {ξ : Rider → ℕ} {f : Rider → Ray → ℂ} {B : ℝ},
      Crate Q σ W J (carriage M L) → HorizontalCap J (carriage M L) ξ f B → 0≤ B →
      HorizontalCap J (carriage M L) ξ (clipRay Aperture f) (B*(cropRate (border W))^(k+2))) :
    traceL J (carriage M L) (clipRay Aperture (Rider.mirror t a σ)) ≤
      dues W k*(V^2*U^2/G) := by
  have hg := h.g
  have hr := h.radius
  have hd : 0< D := by linarith [h.fleet.hD]
  have hl := Real.log_nonneg (h.fleet.hD.trans h.slim)
  have hb : 0≤ berth V U G W := by unfold berth;positivity
  have hf := h.watch hs hq
  have box (x : Ray) (hx : x ∈ carriage M L) := carriage_mem.mp hx
  have hmain := hf.rephase h.l h.ml h.mc h.mz h.c h.cz box hb h.cost a
  have hcrate := fleet_crate h.fleet hr h.small h.slim hQ hq h.mcap (L:=L)
  have htr := (hclip hcrate hmain (by positivity)).take_trace
  have herr (X : Rider) (hx : X ∈ J) (x : Ray) (hy : x ∈ carriage M L) :
      ‖Rider.mirror t a σ X x-reflected t a M L σ X x‖ ≤ 10^15/G := by
    have hy' := h.fleet.mark X hx
    have hq2 : 2≤ X.q := by exact_mod_cast hr.trans hy'.qlo
    have hb' : 0< X.b := by exact_mod_cast hy'.bpos (by linarith) hd
    exact ((hq X hx).pulse hq2 hb' (box x hy) h.freq (-a*(lift σ X x).1)).trans (h.error X hx)
  have hm : (J.card:ℝ)*(carriage M L).card*(10^15/G) ≤ 10^22*(V^2*U^2/G) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (carriage_card h.l (h.l.trans h.ml)) (by positivity)) (by positivity)).trans h.mass
  exact (packet_error herr (by positivity)).trans
    ((add_le_add htr hm).trans_eq (by unfold berth dues;ring))

theorem Trail.short_fee (g : Trail Q D H P) (hi : (σ,j) ∈ P.image (index Q))
    (hp : Polygon P W r k) (hH : H≤ W) (hL : L≤ span H Q)
    (h : Tariff D (shell j) t F A V U G (team Q P σ j) W (span H (shell j)) L C Z)
    (a : ℝ) :
    ‖∑ p ∈ shortPart Q σ P j L,tone t a p‖ ≤ dues W (k+1)*(V^2*U^2/G) := by
  have hm := folded_trace _ _ _ σ t a (g.short_total h.l hL σ j)
  refine hm.trans (h.trace (g.bounds hi).1 (fun _ hx => (g.group hx).1)
    (by exact_mod_cast g.hH.trans hH) a ?_)
  intro ξ f B hc hh hb
  have hr := cropRate_one (border W)
  exact (hc.clip hp hh hb).mono (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by omega)) hb)

theorem Trail.new_fee (g : Trail Q D H P) (hi : (σ,j) ∈ P.image (index Q))
    (hp : Polygon P W r k) (hH : H≤ W) (hL : 1≤ L) (hL' : L≤ 2*W)
    (h : Tariff D (shell i) t F A V U G (newTeam Q σ P j L i) W
      (span H (shell i)) (span H (shell i)) C Z) (a : ℝ) :
    ‖∑ p ∈ classPart Q σ P j L i,tone t a p‖ ≤ dues W (k+1)*(V^2*U^2/G) := by
  have hm := folded_trace _ _ _ (-σ) t a (g.new_total hL σ j i)
  refine hm.trans (h.trace (by rw [abs_neg,(g.bounds hi).1])
    (fun _ hx => (g.new_group hL hx).1) (by exact_mod_cast (Int.floor_le H).trans hH) a ?_)
  intro ξ f B hc hh hb
  exact hc.next_clip hp hL' Q hh hb


end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
