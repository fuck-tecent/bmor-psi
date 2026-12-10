import Conjectures.Goldbach.KcTargetThm113Powers.ShortRectangle

namespace GoldbachRectangle.Slice
open Finset
noncomputable section

abbrev Triple := ℕ×ℕ×ℤ

/-- The integer extraction preceding (C.33), with a chosen point on the line. -/
private structure Param (e : ℕ) (b b' q c : ℤ) (s : ℕ) (ξ : ℤ) where
  D : Slice
  he : D.e=e
  hb : D.b=b
  hb' : D.b'=b'
  hq : D.q=q
  hc : D.c=c
  hs : D.s=s
  hξ : D.ξ=ξ
  hκ : 0<D.κ ∧ D.κ ≤ s
  hpos : 0<D.dq
  param : ∀ E X : ℤ, q*X+c*(b-E*s)=ξ → ∃ n : ℤ, D.E n=E ∧ D.X n=X

private theorem exists_param (e : ℕ) (b b' q c : ℤ) (s : ℕ) (ξ E₀ X₀ : ℤ)
    (hq : 0<q) (hs : 0<s) (hc : IsCoprime q c) (h₀ : q*X₀+c*(b-E₀*s)=ξ) :
    Nonempty (Param e b b' q c s ξ) := by
  have hg : 0<Int.gcd q (c*s) := by simp [Int.gcd_def,hq.ne']
  obtain ⟨g,h,t,hg,ht,hqg,hcg⟩ := Int.exists_gcd_one' hg
  have hgZ : 0<(g:ℤ) := by exact_mod_cast hg
  have hh : 0<h := pos_of_mul_pos_left (hqg ▸ hq) hgZ.le
  have hgd : (g:ℤ)∣q := ⟨h,by rw [hqg,mul_comm]⟩
  have hgs : (g:ℤ)∣(s:ℤ) := (hc.of_isCoprime_of_dvd_left hgd).dvd_of_dvd_mul_left
    (show (g:ℤ)∣c*s from ⟨t,by rw [hcg,mul_comm]⟩)
  let D : Slice := ⟨e,b,b',q,c,s,ξ,g,h,t,E₀,X₀,by simpa [mul_comm] using hqg,
    by simpa [mul_comm] using hcg,by linear_combination h₀⟩
  refine ⟨⟨D,rfl,rfl,rfl,rfl,rfl,rfl,rfl,⟨hgZ,Int.le_of_dvd (by exact_mod_cast hs) hgs⟩,hh,?_⟩⟩
  intro E X hX
  have hdiff : h*(X-X₀)=t*(E-E₀) := by
    apply mul_right_cancel₀ hgZ.ne'
    calc h*(X-X₀)*g = q*(X-X₀) := by rw [hqg]; ring
         _ = (c*s)*(E-E₀) := by linear_combination hX-h₀
         _ = t*(E-E₀)*g := by rw [hcg]; ring
  have hrel := Int.isCoprime_iff_gcd_eq_one.mpr ht
  obtain ⟨n,hn⟩ := hrel.dvd_of_dvd_mul_left (show h∣t*(E-E₀) from ⟨X-X₀,hdiff.symm⟩)
  refine ⟨n,by change E₀+h*n=E; omega,?_⟩
  change X₀+t*n=X
  have hzero : h*((X-X₀)-t*n)=0 := by linear_combination hdiff+t*hn
  have hX' := (mul_eq_zero.mp hzero).resolve_left hh.ne'
  omega

/-- Finite integer points can be enlarged to their entire interval hull while
preserving the two affine interval constraints in (C.33). -/
private theorem real_affine_between (l n h : ℤ) (hln : l≤n) (hnh : n≤h) (u v a b : ℝ)
    (hl : a≤u+v*l ∧ u+v*l≤b) (hh : a≤u+v*h ∧ u+v*h≤b) : a≤u+v*n ∧ u+v*n≤b := by
  have h₁ : (l:ℝ)≤n := by exact_mod_cast hln
  have h₂ : (n:ℝ)≤h := by exact_mod_cast hnh
  rcases le_or_gt 0 v with hv | hv
  · constructor <;> linarith [mul_le_mul_of_nonneg_left h₁ hv,mul_le_mul_of_nonneg_left h₂ hv]
  · constructor <;> linarith [mul_le_mul_of_nonpos_left h₁ hv.le,mul_le_mul_of_nonpos_left h₂ hv.le]

private theorem hull (D : Slice) (A : Finset ℤ) (hA : A.Nonempty) (α : ℝ)
    (hvals : ∀ n∈A, 1≤D.E n ∧ D.E n≤2*(D.e:ℤ) ∧
      (1/16:ℝ)≤D.X n+((D.b:ℝ)-D.E n*D.s)*α ∧ D.X n+((D.b:ℝ)-D.E n*D.s)*α≤16) :
    ∃ a : ℤ, ∃ N : ℕ, (∀ n∈A, a≤n ∧ n<a+N) ∧
      ∀ n∈Ico a (a+N), 1≤D.E n ∧ D.E n≤2*(D.e:ℤ) ∧
      (1/16:ℝ)≤D.X n+((D.b:ℝ)-D.E n*D.s)*α ∧ D.X n+((D.b:ℝ)-D.E n*D.s)*α≤16 := by
  let l := A.min' hA
  let h := A.max' hA
  have hl : l∈A := min'_mem .. 
  have hhi : h∈A := max'_mem .. 
  have hlh : l≤h := min'_le _ _ hhi
  let N := (h-l+1).toNat
  have hN : (N:ℤ)=h-l+1 := Int.toNat_of_nonneg (by omega)
  refine ⟨l,N,fun n hn => ⟨min'_le _ _ hn,by have := (le_max' _ _ hn : n≤h); omega⟩,?_⟩
  intro n hn
  obtain ⟨hln,hnr⟩ := mem_Ico.mp hn
  have hnh : n≤h := by omega
  have hE (i : ℤ) (hi : i∈A) : (1:ℝ)≤D.E₀+D.dq*(i:ℝ) ∧ (D.E₀:ℝ)+D.dq*i≤2*D.e := by
    obtain ⟨h1,h2,_⟩ := hvals i hi
    dsimp [E] at h1 h2; exact_mod_cast And.intro h1 h2
  have hτ (i : ℤ) : (D.X i:ℝ)+((D.b:ℝ)-D.E i*D.s)*α=
      (D.X₀+((D.b:ℝ)-D.E₀*D.s)*α)+(D.ds-D.dq*D.s*α)*(i:ℝ) := by simp [X,E]; ring
  have ha (i : ℤ) (hi : i∈A) := (hvals i hi).2.2
  have hreal := real_affine_between l n h hln hnh _ _ _ _ (hE _ hl) (hE _ hhi)
  have hlτ := ha l hl
  have hhτ := ha h hhi
  rw [hτ] at hlτ hhτ
  have hnτ := real_affine_between l n h hln hnh _ _ _ _ hlτ hhτ
  rw [←hτ] at hnτ
  exact ⟨by dsimp [E]; exact_mod_cast hreal.1,by dsimp [E]; exact_mod_cast hreal.2,hnτ⟩

/-- Integer data attached to the representatives of the actual triples
(e',s,x), prior to any slicing or choice of a rational approximation. -/
structure Frames (e pe p' b b' : ℕ) (Y α : ℝ) (V : Finset Triple) where
  (j u : Triple → ℤ)
  (γ₁ γ₂ : ℤ)
  hγ : (γ₁:ZMod p')≠0 ∨ (γ₂:ZMod p')≠0
  hline : ∀ v∈V, (γ₁:ZMod p')*(j v:ℤ)+(γ₂:ZMod p')*(u v:ℤ)=0
  hdet : ∀ v∈V, j v*e*((b:ℤ)-v.1*v.2.1)-u v*v.2.2=(v.1:ℤ)*((b':ℤ)-e*v.2.1)
  hprim : ∀ v∈V, IsCoprime v.2.2 (e:ℤ)
  hep : ∀ v∈V, 1≤v.1 ∧ v.1≤2*e
  hs : ∀ v∈V, 0<v.2.1 ∧ (v.2.1:ℝ)≤4*Y/e
  hspe : ∀ v∈V, (v.2.1:ZMod pe)≠0
  hsp' : ∀ v∈V, (v.2.1:ZMod p')≠0
  hd : ∀ v∈V, |(b:ℝ)-v.1*v.2.1|≤3*Y
  hu : ∀ v∈V, |(u v:ℝ)|≤144*e*Y
  hτv : ∀ v∈V, (1/16:ℝ)≤v.2.2+((b:ℝ)-v.1*v.2.1)*α ∧ v.2.2+((b:ℝ)-v.1*v.2.1)*α≤16
  hτz : ∀ v∈V, ∃ τz : ℝ, |τz|≤16 ∧ e*τz=(e:ℝ)*j v+u v*α

private def label (b : ℕ) (q c : ℤ) (v : Triple) : ℤ×ℤ :=
  ((v.2.1:ℤ),q*v.2.2+c*((b:ℤ)-v.1*v.2.1))

private structure Built (e pe p' b : ℕ) (q c : ℤ) (Y α : ℝ) (t : ℤ×ℤ) (V : Finset Triple) where
  f : PositionedSlice e pe p' Y
  hfixed : f.D.s=t.1 ∧ f.D.ξ=t.2 ∧ f.D.b=b ∧ f.D.q=q ∧ f.D.c=c
  hparam : 1≤t.1 ∧ (t.1:ℝ)≤4*Y/e ∧ |(t.2:ℝ)|≤44*Y^(51/100:ℝ) ∧ 0<f.D.κ ∧ f.D.κ≤t.1
  hI : ∀ n∈Ico f.a (f.a+f.N), 1≤f.D.E n ∧ f.D.E n≤2*(e:ℤ) ∧
      (1/16:ℝ)≤f.D.X n+((b:ℝ)-f.D.E n*t.1)*α ∧ f.D.X n+((b:ℝ)-f.D.E n*t.1)*α≤16
  hcard : f.S.card=(V.filter fun v => label b q c v=t).card

private theorem build_slice {e pe p' b b' : ℕ} [Fact pe.Prime] [Fact p'.Prime]
    {q c : ℤ} {Y α : ℝ} {V : Finset Triple} (F : Frames e pe p' b b' Y α V)
    (hq : 0<q) (hc : IsCoprime q c) (hY : 0<Y) (hqB : (q:ℝ)≤2*Y^(51/100:ℝ))
    (herr : |(q:ℝ)*α-c|≤2*Y^(-(49/100):ℝ)) (hcp : (c:ZMod pe)≠0)
    (hbp : (b':ZMod pe)≠0) (hqep : (q*e:ZMod p')≠0) (hb' : (b':ZMod p')=0)
    (t : ℤ×ℤ) (ht : t∈V.image (label b q c)) : Nonempty (Built e pe p' b q c Y α t V) := by
  classical
  obtain ⟨v₀,hv₀,rfl⟩ := mem_image.mp ht
  let t := label b q c v₀
  obtain ⟨P⟩ := exists_param e b b' q c v₀.2.1 t.2 v₀.1 v₀.2.2 hq (F.hs _ hv₀).1 hc rfl
  let W := V.filter fun v => label b q c v=t
  have hw₀ : v₀∈W := mem_filter.mpr ⟨hv₀,rfl⟩
  have parameters v (hv : v∈W) : ∃ n, P.D.E n=(v.1:ℤ) ∧ P.D.X n=v.2.2 := by
    obtain ⟨_,heq⟩ := mem_filter.mp hv
    have hs : v.2.1=v₀.2.1 := Int.natCast_inj.mp (congrArg Prod.fst heq)
    apply P.param
    simpa only [label,hs] using congrArg Prod.snd heq
  let k v := if h : v∈W then (parameters v h).choose else 0
  have hcoord v (hv : v∈W) : P.D.E (k v)=(v.1:ℤ) ∧ P.D.X (k v)=v.2.2 := by
    simpa [k,hv] using (parameters v hv).choose_spec
  have hs_eq v (hv : v∈W) : v.2.1=v₀.2.1 := by
    exact Int.natCast_inj.mp (congrArg Prod.fst (mem_filter.mp hv).2)
  have hinj : Set.InjOn k (W:Set _) := by
    intro v hv w hw hkw
    obtain ⟨hE,hX⟩ := hcoord v hv
    rw [hkw] at hE hX
    exact Prod.ext (by exact_mod_cast hE.symm.trans (hcoord w hw).1)
      (Prod.ext ((hs_eq v hv).trans (hs_eq w hw).symm) (hX.symm.trans (hcoord w hw).2))
  let A := W.image k
  have hg (n : ℤ) (hn : n∈A) : ∃ v∈W, k v=n := mem_image.mp hn
  let pick n := if h:n∈A then (hg n h).choose else v₀
  have hPick n (hn : n∈A) : pick n∈W ∧ k (pick n)=n := by simpa [pick,hn] using (hg n hn).choose_spec
  have hLift n (hn : n∈A) : pick n∈V ∧ P.D.E n=((pick n).1:ℤ) ∧ P.D.X n=(pick n).2.2 ∧
      P.D.s=((pick n).2.1:ℤ) := by
    obtain ⟨hw,hkn⟩ := hPick n hn
    obtain ⟨hE,hX⟩ := hcoord _ hw
    rw [hkn] at hE hX
    exact ⟨(mem_filter.mp hw).1,hE,hX,P.hs.trans (by rw [hs_eq _ hw])⟩
  have hgeom n (hn : n∈A) : 1≤P.D.E n ∧ P.D.E n≤2*(P.D.e:ℤ) ∧
      (1/16:ℝ)≤P.D.X n+((P.D.b:ℝ)-P.D.E n*P.D.s)*α ∧ P.D.X n+((P.D.b:ℝ)-P.D.E n*P.D.s)*α≤16 := by
    obtain ⟨hv,hE,hX,hs⟩ := hLift n hn
    rw [hE,hX,hs,P.he,P.hb]
    exact_mod_cast And.intro (F.hep _ hv).1 (And.intro (F.hep _ hv).2 (F.hτv _ hv))
  have hA : A.Nonempty := ⟨_,mem_image_of_mem k hw₀⟩
  obtain ⟨a,N,hI,hall⟩ := hull P.D A hA α hgeom
  have hheight n (hn : n∈A) : |(t.2:ℝ)|≤44*Y^(51/100:ℝ) ∧
      |(P.D.V (F.j (pick n)) (F.u (pick n)):ℝ)| ≤ 370*e*Y^(51/100:ℝ) := by
    obtain ⟨hv,hE,hX,hs⟩ := hLift n hn
    obtain ⟨z,hz,heq⟩ := F.hτz _ hv
    let v := pick n
    let tv := (P.D.X n:ℝ)+((P.D.b:ℝ)-P.D.E n*P.D.s)*α
    have ht : |tv|≤16 := abs_le.mpr ⟨by linarith [(hgeom n hn).2.2.1],(hgeom n hn).2.2.2⟩
    have hh := P.D.integer_heights n (F.j v) (F.u v) Y α tv z hY (by rwa [P.hq]) (by rwa [P.hq])
      (by rw [P.hq,P.hc]; exact herr) ht hz (by simpa [hE,hs,P.hb] using F.hd v hv)
      (P.he.symm ▸ F.hu v hv) rfl (by simpa [P.he] using heq)
    simpa only [P.hξ,P.he] using hh
  let f : PositionedSlice e pe p' Y := {
    D := P.D, he := P.he, γ₁ := F.γ₁, γ₂ := F.γ₂, S := A, j := fun n => F.j (pick n), u := fun n => F.u (pick n)
    a := a, N := N, in_interval := hI
    hcs := by rw [P.hc,P.hs,Int.cast_natCast]; exact mul_ne_zero hcp (F.hspe _ hv₀)
    hcb := by rw [P.hc,P.hb',Int.cast_natCast]; exact mul_ne_zero hcp hbp
    hprod := by rw [P.hq,P.he,P.hs,Int.cast_natCast]; exact mul_ne_zero hqep (F.hsp' _ hv₀)
    hb := by rw [P.hb',Int.cast_natCast]; exact hb'
    hgamma := F.hγ
    hline := fun n hn => F.hline _ (hLift n hn).1
    hprim := fun n hn => by rw [(hLift n hn).2.2.1,P.he]; exact F.hprim _ (hLift n hn).1
    hdet := fun n hn => by
      obtain ⟨hv,hE,hX,hs⟩ := hLift n hn
      rw [P.he,P.hb,P.hb',hE,hX,hs]; exact F.hdet _ hv
    hheight := fun n hn => (hheight n hn).2 }
  refine ⟨⟨f,⟨P.hs,P.hξ,P.hb,P.hq,P.hc⟩,?_,?_,card_image_of_injOn hinj⟩⟩
  · obtain ⟨k₀,hk₀⟩ := hA
    have hs₀ := F.hs _ hv₀
    exact ⟨by change 1≤(v₀.2.1:ℤ); exact_mod_cast hs₀.1,by simpa [t,label] using hs₀.2,(hheight k₀ hk₀).1,P.hκ⟩
  · intro n hn
    simpa only [f,label,P.he,P.hb,P.hs,Int.cast_natCast] using hall n hn

/-- The whole C.7 estimate for unsliced parameter triples. Slices, the
coprime approximation, their integer parameter and enclosing intervals are
all constructed from the input frames. -/
theorem frame_count : ∃ K : ℝ, 0<K ∧ ∃ Y₀ : ℝ, ∀ Y≥Y₀,
    ∀ (e pe p' b b' : ℕ) [Fact pe.Prime] [Fact p'.Prime] (α : ℝ) (V : Finset Triple),
    0<e → Squarefree e → pe∣e → ¬p'∣e → ¬pe∣b' → p'∣b' →
    Y^(3/4:ℝ)≤e → Y^(3/4:ℝ)≤pe → Y^(3/4:ℝ)≤p' → (e:ℝ)≤4*Y → (p':ℝ)≤4*Y →
    (∀ t k : ℤ, 0<t → (t:ℝ)≤Y^(49/100:ℝ) → Y^(-(51/100):ℝ) < |(t:ℝ)*α-k|) →
    Frames e pe p' b b' Y α V → (V.card:ℝ)≤K*Y^(1-1/200:ℝ) := by
  classical
  obtain ⟨K,hK,Y₀,hcount⟩ := changed_interval_triples
  obtain ⟨Y₁,happrox⟩ := rational_approximation
  obtain ⟨Y₂,hY₂⟩ := Filter.tendsto_atTop_atTop.mp (tendsto_rpow_atTop (by norm_num : 0<(24/100:ℝ))) 3
  refine ⟨K,hK,max (max Y₀ Y₁) (max Y₂ 1),?_⟩
  intro Y hY e pe p' b b' _ _ α V he hsq hpe he' hpb hb' heL hpL hp'L heu hp'u hgood F
  have h1 : 1≤Y := (le_max_right ..).trans ((le_max_right ..).trans hY)
  have hYp := zero_lt_one.trans_le h1
  have hY₁ : Y₁≤Y := (le_max_right ..).trans ((le_max_left ..).trans hY)
  obtain ⟨q,c,hq,hcop,hc0,hqL,hqU,herr⟩ := happrox Y hY₁ α pe Fact.out hgood
  have hc : (c:ZMod pe)≠0 := fun hz => hc0 ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hz)
  have hp' : (q:ℝ)<p' := by
    calc (q:ℝ) ≤ 2*Y^(51/100:ℝ) := hqU
         _ < Y^(24/100:ℝ)*Y^(51/100:ℝ) := mul_lt_mul_of_pos_right
            (by linarith [hY₂ Y ((le_max_left ..).trans ((le_max_right ..).trans hY))]) (by positivity)
         _ = Y^(3/4:ℝ) := by rw [←Real.rpow_add hYp]; norm_num
         _ ≤ _ := hp'L
  have hq' : (q:ZMod p')≠0 := by
    intro hz
    have hdiv := Int.le_of_dvd hq ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hz)
    exact (not_lt_of_ge (by exact_mod_cast hdiv : (p':ℝ)≤q)) hp'
  have hqe := mul_ne_zero hq' (fun hz => he' ((ZMod.natCast_eq_zero_iff ..).mp hz))
  let T := V.image (label b q c)
  have build t (ht : t∈T) := build_slice F hq hcop hYp hqU herr hc
    (fun hz => hpb ((ZMod.natCast_eq_zero_iff ..).mp hz)) hqe ((ZMod.natCast_eq_zero_iff ..).mpr hb') t ht
  by_cases hV : V.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hV]; positivity
  obtain ⟨v₀,hv₀⟩ := hV
  have ht₀ := mem_image_of_mem (label b q c) hv₀
  let f (t : ℤ×ℤ) := if h : t∈T then (build t h).some.f else (build _ ht₀).some.f
  have hval t (ht : t∈T) : f t=(build t ht).some.f := dite_eq_left ht
  have hbound := hcount Y ((le_max_left ..).trans ((le_max_left ..).trans hY)) e pe p' he hsq hpe he'
    heL hpL hp'L heu hp'u T f α b q c hqL.le
    (fun t ht => by rw [hval t ht]; exact (build t ht).some.hfixed)
    (fun t ht => by rw [hval t ht]; exact (build t ht).some.hparam)
    (fun t ht => by rw [hval t ht]; exact (build t ht).some.hI)
  have hcard := card_eq_sum_card_fiberwise (fun v (hv:v∈V) => (mem_image_of_mem (label b q c) hv : label b q c v∈T))
  have heq : (V.card:ℝ)=∑ t∈T, ((f t).S.card:ℝ) := by
    exact_mod_cast hcard.trans (sum_congr rfl fun t ht => by rw [hval t ht]; exact (build t ht).some.hcard.symm)
  exact heq.le.trans hbound

end
end GoldbachRectangle.Slice
