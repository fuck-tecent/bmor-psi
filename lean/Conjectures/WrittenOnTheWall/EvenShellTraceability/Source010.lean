import Conjectures.WrittenOnTheWall.EvenShellTraceability.Source009

/- 本文件改编自 Ali Hamdan 及其署名贡献者的公开证明，调整文件布局与声明可见性；许可及完整致谢见入口文件。 -/
universe u
open Graph189Conditions

section
open Finset SimpleGraph Graph189FiniteDomain
namespace Graph189ExcludeValid
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem impossible (hc : G.Connected) (cap : EvenBound G)
    (deletion : ∀ z : V, (G.induce {v : V | v ≠ z}).Connected)
    {r : Band} (ok : valid r = true) (rs : r.s = G.vertexConnectivity) (rk : r.k = G.secondSmallestDegree)
    (low : r.low ≤ Fintype.card V) : False := by
  classical
  let k := G.secondSmallestDegree
  let H (P : Finset V) := P.filter (fun v => k ≤ G.degree v)
  let core (P T : Finset V) := T.filter (fun i => ∀ a ∈ P, k ≤ G.degree a → G.Adj a i)
  have num := ok
  simp only [valid,decide_eq_true_eq] at num
  obtain ⟨s5,degree,_⟩ := num
  have higher := (Graph189CutSides.valid_recut_order ok).trans low
  rw [rs,rk] at higher
  have room : G.vertexConnectivity < Fintype.card V-1 := by omega
  have uniform {W F T : Finset V} (cut : Graph189CutSides.CutSides G W F T)
      (eq : T.card = G.vertexConnectivity) (small : (H W).card ≤ (H F).card) :
      3 ≤ (core W T).card :=
    Graph189CommonTerminal.three_common hc cut deletion eq cap small ok (by omega) rk low
  have allTwo (W F T : Finset V) (cut : Graph189CutSides.CutSides G W F T)
      (eq : T.card = G.vertexConnectivity) (small : (H W).card ≤ (H F).card)
      (y : V) (yw : y ∈ W) (yh : k ≤ G.degree y) : 2 ≤ (T.filter (G.Adj y)).card := by
    have sub : core W T ⊆ T.filter (G.Adj y) := by
      intro i hi
      obtain ⟨it,common⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨it,common y yw yh⟩
    have sz := uniform cut eq small
    have b := card_le_card sub
    omega
  obtain ⟨U,F,S,minimum,sides⟩ := Graph189GraphPopulation.minimum_sides (G:=G) room
  have select : ∃ A B : Finset V, Graph189CutSides.CutSides G A B S ∧ (H A).card ≤ (H B).card := by
    rcases le_total (H U).card (H F).card with h | h
    · exact ⟨U,F,sides,h⟩
    · exact ⟨F,U,sides.swap,h⟩
  obtain ⟨A,B,cut,orient⟩ := select
  let C := core A S
  have cs : C ⊆ S := filter_subset _ _
  have c3 : 3 ≤ C.card := uniform cut minimum orient
  have ss : 2 ≤ S.card := by omega
  have small (T : Finset V) (lt : T.card < S.card) :=
    Graph189CutSides.connected_after_smaller_deletion (G:=G) T (lt.trans_eq minimum)
  have common (a : V) (aa : a ∈ A) (ah : k ≤ G.degree a) (j : V) (jc : j ∈ C) :=
    (mem_filter.mp jc).2 a aa ah
  obtain ⟨_,big,order,_⟩ := Graph189CommonTerminal.cut_bounds hc cut minimum cap orient ok (by omega) rk low
  have cap' (v : V) : G.distEven v ≤ k+1 := by simpa [k,Nat.add_comm] using cap v
  have contact {j : V} (js : j∈S) : ∃ a∈A, k ≤ G.degree a ∧ G.Adj a j :=
    Graph189HighLabel.all_labels_in_order_range hc cut deletion small cap'
      (big.trans_le (card_le_card (filter_subset _ _))) order js
  obtain ⟨i,ic⟩ := card_pos.mp (show 0 < C.card by omega)
  by_cases full : ∃ a ∈ A, k ≤ G.degree a ∧ ∀ j ∈ S, G.Adj a j
  · obtain ⟨a,aa,ah,whole⟩ := full
    obtain ⟨j,_,b,hb,bh,support,many⟩ := Graph189FullLabelExit.full_exit hc cut cap' ss big aa ah whole
      (cs ic) (fun v va vh => common v va vh i ic)
    exact cut.private_port_terminal_band hc cap minimum ok (by omega) rk low allTwo hb bh support many
  push Not at full
  have each (j : V) (js : j∈S) : ∃ x∈H A, G.Adj x j := by
    obtain ⟨x,xa,xh,edge⟩ := contact js
    exact ⟨x,mem_filter.mpr ⟨xa,xh⟩,edge⟩
  obtain ⟨a,ax,_⟩ := each i (cs ic)
  have notFull (x : V) (hx : x ∈ H A) : ¬∀ j ∈ S, G.Adj x j := by
    obtain ⟨j,js,lack⟩ := full x (mem_filter.mp hx).1 (mem_filter.mp hx).2
    exact fun all => lack (all j js)
  have two := Graph189MissingLabels.two_residual (show (H A).Nonempty from ⟨a,ax⟩) each
    (fun x hx => common x (mem_filter.mp hx).1 (mem_filter.mp hx).2) notFull
  have D_eq : S.filter (fun i => ∃ a∈H A, ¬G.Adj a i) = S \ C := by
    ext i
    constructor
    · intro hi
      obtain ⟨si,x,hx,miss⟩ := mem_filter.mp hi
      exact mem_sdiff.mpr ⟨si,fun ci => miss (common x (mem_filter.mp hx).1 (mem_filter.mp hx).2 i ci)⟩
    · intro hi
      obtain ⟨si,nc⟩ := mem_sdiff.mp hi
      have lack : ¬∀ x∈A, k ≤ G.degree x → G.Adj x i := fun h => nc (mem_filter.mpr ⟨si,h⟩)
      push Not at lack
      obtain ⟨a,aa,ah,miss⟩ := lack
      exact mem_filter.mpr ⟨si,a,mem_filter.mpr ⟨aa,ah⟩,miss⟩
  have singles (x : V) (xa : x ∈ A) (xh : k ≤ G.degree x) :
      (Graph189PortLabels.support G S x \ C).card ≤ 1 := by
    have hx : x∈H A := mem_filter.mpr ⟨xa,xh⟩
    rcases Graph189CutFamilies.singleton_or_two_missing hc cut small deletion cap big order with left | few
    · have row : Graph189PortLabels.support G S x \ C =
          (Graph189PortLabels.support G S x).filter (fun i => ∃ y∈H A, ¬G.Adj y i) := by
        ext i
        constructor
        · intro hi
          obtain ⟨sup,nc⟩ := mem_sdiff.mp hi
          have mm : i∈S.filter (fun j => ∃ y∈H A, ¬G.Adj y j) := D_eq.symm ▸ mem_sdiff.mpr ⟨(mem_filter.mp sup).1,nc⟩
          exact mem_filter.mpr ⟨sup,(mem_filter.mp mm).2⟩
        · intro hi
          obtain ⟨sup,y,hy,miss⟩ := mem_filter.mp hi
          exact mem_sdiff.mpr ⟨sup,fun ci => miss (common y (mem_filter.mp hy).1 (mem_filter.mp hy).2 i ci)⟩
      rw [row]
      exact left x hx
    · change (S.filter (fun i => ∃ a∈H A, ¬G.Adj a i)).card ≤ 2 at few
      rw [D_eq] at few
      exact Graph189MissingLabels.at_most_one (common x xa xh) (notFull x hx) few
  exact Graph189ResidualPrivatePort.terminal_of_missing_label hc cut cap minimum ok (by omega) rk low
    C cs c3 two (fun j hj => contact (mem_sdiff.mp hj).1) common singles
    ⟨a,(mem_filter.mp ax).1,(mem_filter.mp ax).2,full a (mem_filter.mp ax).1 (mem_filter.mp ax).2⟩ big allTwo
end Graph189ExcludeValid
end

section
namespace Graph189WidthWindows
def first (m q e : ℤ) : ℤ := q-2*m-4*(e+2)
def second (m q e : ℤ) : ℤ := 2*q-4*m+m*e
def debit (m q H e : ℤ) : ℤ :=
  first m q e * second m q e - (m*m*(H+1+e)+4*m*e)
theorem concave {m q H L U E : ℤ} (hm : 0 ≤ m) (hL : L ≤ E) (hU : E ≤ U)
    (hl : 0 < debit m q H L) (hu : 0 < debit m q H U) : 0 < debit m q H E := by
  rcases eq_or_lt_of_le hL with he|hle
  · simpa [← he] using hl
  rcases eq_or_lt_of_le hU with he|hue
  · simpa [he] using hu
  by_contra! hn
  have ha := mul_pos (sub_pos.mpr hue) (sub_pos.mpr (hn.trans_lt hl))
  have hb := mul_pos (sub_pos.mpr hle) (sub_pos.mpr (hn.trans_lt hu))
  have hc := mul_nonneg (mul_nonneg (mul_nonneg hm (sub_nonneg.mpr hU))
    (sub_nonneg.mpr hL)) (sub_nonneg.mpr (hL.trans hU))
  dsimp [debit, first, second] at ha hb
  nlinarith only [ha,hb,hc]
theorem window_impossible {k n e L H q E₀ : ℤ}
    (hL : 0 < L) (hlk : L ≤ k) (hkH : k ≤ H)
    (he : 0 ≤ e) (heu : e ≤ 2*k)
    (horder : q*k ≤ (4*L)*n)
    (hore : n ≤ 3*k+1+k*e)
    (hwidth : (n-2*k-e-2)*(2*(n-2*k)+k*e) ≤ k*(k+1)*(k+e))
    (hefloor : (4*L)*(E₀-1) < q-3*(4*L)-4)
    (hfirst : 0 ≤ first (4*L) q (2*H))
    (hsecond : 0 ≤ second (4*L) q E₀)
    (hgoodL : 0 < debit (4*L) q H E₀)
    (hgoodH : 0 < debit (4*L) q H (2*H)) : False := by
  let m := 4*L
  change q*k ≤ m*n at horder
  have hm : 0 < m := by dsimp [m]; omega
  have hk : 0 < k := hL.trans_le hlk
  have hmk : m ≤ 4*k := by dsimp [m]; omega
  have hscale := mul_le_mul_of_nonneg_left hore hm.le
  have hround : q-3*m-4 ≤ m*e := by
    apply (mul_le_mul_iff_right₀ hk).mp
    nlinarith only [horder,hscale,hmk]
  have hlo : E₀ ≤ e := by
    by_contra! hh
    have hh1 : e ≤ E₀-1 := by omega
    have hh2 := mul_le_mul_of_nonneg_left hh1 hm.le
    change m*(E₀-1) < q-3*m-4 at hefloor
    omega
  have hupper : e ≤ 2*H := by omega
  have hpos := concave hm.le hlo hupper hgoodL hgoodH
  have ha : 0 ≤ first m q e := by
    change 0 ≤ q-2*m-4*(2*H+2) at hfirst
    dsimp [first]; omega
  have hb : 0 ≤ second m q e := by
    change 0 ≤ 2*q-4*m+m*E₀ at hsecond
    have hsub := mul_le_mul_of_nonneg_left hlo hm.le
    dsimp [second]; omega
  have hfactor := mul_nonneg (sub_nonneg.mpr hmk) (by omega : 0 ≤ e+2)
  have hA : k*first m q e ≤ m*(n-2*k-e-2) := by
    dsimp [first]; nlinarith only [horder,hfactor]
  have hB : k*second m q e ≤ m*(2*(n-2*k)+k*e) := by
    dsimp [second]; nlinarith only [horder]
  have hAB := mul_le_mul hA hB (mul_nonneg hk.le hb) ((mul_nonneg hk.le ha).trans hA)
  have hw := mul_le_mul_of_nonneg_left hwidth (sq_nonneg m)
  have hdiff₁ := mul_nonneg (mul_nonneg (sq_nonneg k) (sq_nonneg m)) (sub_nonneg.mpr hkH)
  have hdiff₂ := mul_nonneg (mul_nonneg (mul_nonneg hk.le hm.le) he) (sub_nonneg.mpr hmk)
  have hneg : first m q e*second m q e ≤ m*m*(H+1+e)+4*m*e := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hk)).mp
    nlinarith only [hAB,hw,hdiff₁,hdiff₂]
  dsimp [debit] at hpos
  omega
end Graph189WidthWindows
end

section
namespace Graph189WindowCover
open Graph189WidthWindows
def basic (s l : ℤ) : ℤ := 4*((s+1)*(l-s+2)-1)
def robust (s l : ℤ) : ℤ := 4*((s+2)*(l-2*s+2)-1)
def ratioNumerator (s l : ℤ) : ℤ :=
  if 4*s ≤ l then max (basic s l) (min (robust s l) (l*(l-1))) else basic s l
theorem affine_ratio {a C l k n : ℤ} (hC : 0 ≤ C) (hl : 0 ≤ l)
    (hk : l ≤ k) (hn : a*k-C ≤ n) : 4*(a*l-C)*k ≤ (4*l)*n := by
  have h₁ := mul_le_mul_of_nonneg_left hn hl
  have h₂ := mul_nonneg hC (sub_nonneg.mpr hk)
  nlinarith only [h₁,h₂]
theorem lower_ratio {s l k n : ℤ} (hs : 9 ≤ s) (hl : 0 ≤ l) (hk : l ≤ k)
    (hb : (s+1)*(k-s+2)-1 ≤ n)
    (hr : 4*s ≤ k → 4*n < k*(k-1) → (s+2)*(k-2*s+2)-1 ≤ n) :
    ratioNumerator s l * k ≤ (4*l)*n := by
  have hk0 := hl.trans hk
  have cb := mul_nonneg (show 0 ≤ s+1 by omega) (show 0 ≤ s-2 by omega)
  have hlo := affine_ratio (n := n) (a := s+1) (C := (s+1)*(s-2)+1) (by omega) hl hk
    (by nlinarith only [hb])
  have hbase : basic s l * k ≤ (4*l)*n := by dsimp [basic]; nlinarith only [hlo]
  by_cases hcut : 4*s ≤ l
  · have hmin : min (robust s l) (l*(l-1))*k ≤ 4*l*n := by
      by_cases hc : 4*n < k*(k-1)
      · have hlo := hr (hcut.trans hk) hc
        have cc := mul_nonneg (show 0 ≤ s+2 by omega) (show 0 ≤ 2*s-2 by omega)
        have hh := affine_ratio (n := n) (a := s+2) (C := (s+2)*(2*s-2)+1) (by omega) hl hk
          (by nlinarith only [hlo])
        apply (mul_le_mul_of_nonneg_right (min_le_left _ _) hk0).trans
        dsimp [robust]; nlinarith only [hh]
      · have hi := mul_le_mul_of_nonneg_left (le_of_not_gt hc) hl
        have hj := mul_nonneg (mul_nonneg hl hk0) (sub_nonneg.mpr hk)
        apply (mul_le_mul_of_nonneg_right (min_le_right _ _) hk0).trans
        nlinarith only [hi,hj]
    unfold ratioNumerator
    rw [if_pos hcut]
    rcases le_total (basic s l) (min (robust s l) (l*(l-1))) with h|h
    · simpa only [max_eq_right h] using hmin
    · simpa only [max_eq_left h] using hbase
  · simpa only [ratioNumerator,if_neg hcut] using hbase
def valid (s l u : ℤ) : Bool :=
  let m := 4*l
  let q := ratioNumerator s l
  let e := -((-(q-3*m-4))/m)
  decide (0 < l ∧ l ≤ u ∧ m*(e-1) < q-3*m-4 ∧
    0 ≤ first m q (2*u) ∧ 0 ≤ second m q e ∧
    0 < debit m q u e ∧ 0 < debit m q u (2*u))
def scan (s l h : ℤ) : List ℤ → Bool
  | [] => decide (h < l)
  | u::t => Bool.and (valid s l u) (scan s (u+1) h t)
theorem scan_covers {s l H k : ℤ} {t : List ℤ}
    (h : scan s l H t = true) (hlk : l ≤ k) (hkH : k ≤ H) :
    ∃ l' u', l' ≤ k ∧ k ≤ u' ∧ valid s l' u'=true := by
  induction t generalizing l with
  | nil =>
    simp only [scan,decide_eq_true_eq] at h
    omega
  | cons u t ih =>
    have hh := Bool.and_eq_true_iff.mp h
    by_cases hu : k ≤ u
    · exact ⟨l,u,hlk,hu,hh.1⟩
    · exact ih hh.2 (by omega)
def lastDegree (s : ℤ) : ℤ := if s=9 then 162 else 2*s*s+3*s-3
def upperEndpoints : Nat → List ℤ
  | 9 => [44, 61, 95, 129, 146, 162]
  | 10 => [55, 80, 129, 178, 203, 215, 221, 227]
  | 11 => [63, 93, 153, 213, 243, 272]
  | 12 => [108, 179, 250, 321]
  | 13 => [123, 207, 291, 374]
  | 14 => [140, 237, 431]
  | 15 => [157, 269, 492]
  | 16 => [176, 303, 557]
  | 17 => [195, 339, 626]
  | 18 => [216, 377, 699]
  | 19 => [237, 417, 776]
  | 20 => [260, 459, 857]
  | 21 => [283, 503, 942]
  | 22 => [308, 549, 1031]
  | 23 => [333, 597, 1124]
  | 24 => [360, 647, 1221]
  | 25 => [387, 699, 1322]
  | 26 => [416, 753, 1427]
  | 27 => [445, 809, 1536]
  | 28 => [476, 867, 1649]
  | 29 => [507, 927, 1766]
  | 30 => [540, 989, 1887]
  | 31 => [573, 1053, 2012]
  | 32 => [608, 1119, 2141]
  | 33 => [643, 1187, 2274]
  | 34 => [680, 1257, 2411]
  | 35 => [717, 1329, 2552]
  | 36 => [756, 1403, 2697]
  | 37 => [795, 1479, 2846]
  | 38 => [836, 1557, 2999]
  | 39 => [877, 1637, 3156]
  | 40 => [920, 1719, 3317]
  | 41 => [963, 1803, 3482]
  | 42 => [1008, 1889, 3651]
  | 43 => [1053, 1977, 3824]
  | 44 => [1100, 2067, 4001]
  | 45 => [1147, 2159, 4182]
  | 46 => [1196, 2253, 4367]
  | 47 => [1245, 2349, 4556]
  | 48 => [1296, 2447, 4749]
  | 49 => [1347, 2547, 4946]
  | 50 => [1400, 2649, 5147]
  | 51 => [1453, 2753, 5352]
  | 52 => [1508, 2859, 5561]
  | 53 => [1563, 2967, 5774]
  | 54 => [1620, 3077, 5991]
  | 55 => [1677, 3189, 6212]
  | 56 => [1736, 3303, 6437]
  | 57 => [1795, 3419, 6666]
  | 58 => [1856, 3537, 6899]
  | 59 => [1917, 3657, 7136]
  | 60 => [1980, 3779, 7377]
  | 61 => [2043, 3903, 7622]
  | 62 => [2108, 4029, 7871]
  | 63 => [2173, 4157, 8124]
  | 64 => [2240, 4287, 8381]
  | 65 => [2307, 4419, 8642]
  | 66 => [2376, 4553, 8907]
  | 67 => [2445, 4689, 9176]
  | 68 => [2516, 4827, 9449]
  | 69 => [2587, 4967, 9726]
  | 70 => [2660, 5109, 10007]
  | 71 => [2733, 5253, 10292]
  | 72 => [2808, 5399, 10581]
  | 73 => [2883, 5547, 10874]
  | 74 => [2960, 5697, 11171]
  | 75 => [3037, 5849, 11472]
  | 76 => [3116, 6003, 11777]
  | 77 => [3195, 6159, 12086]
  | 78 => [3276, 6317, 12399]
  | 79 => [3357, 6477, 12716]
  | 80 => [3440, 6639, 13037]
  | 81 => [3523, 6803, 13362]
  | 82 => [3608, 6969, 13691]
  | 83 => [3693, 7137, 14024]
  | 84 => [3780, 7307, 14361]
  | 85 => [3867, 7479, 14702]
  | 86 => [3956, 7653, 15047]
  | 87 => [4045, 7829, 15396]
  | 88 => [4136, 8007, 15749]
  | 89 => [4227, 8187, 16106]
  | 90 => [4320, 8369, 16467]
  | 91 => [4413, 8553, 16832]
  | 92 => [4508, 8739, 17201]
  | 93 => [4603, 8927, 17574]
  | 94 => [4700, 9117, 17951]
  | 95 => [4797, 9309, 18332]
  | 96 => [4896, 9503, 18717]
  | 97 => [4995, 9699, 19106]
  | 98 => [5096, 9897, 19499]
  | 99 => [5197, 10097, 19896]
  | _ => []
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem all_windows : ∀ s : Fin 100, s.val < 9 ∨
    scan (s.val : ℤ) (3*(s.val : ℤ)+1) (lastDegree (s.val : ℤ)) (upperEndpoints s.val) = true := by
  decide
theorem no_lower_range (t : Fin 100) {k n e : ℤ} (hs : 9 ≤ t.val)
    (hk : 3*(t.val : ℤ) < k) (hstop : k ≤ lastDegree (t.val : ℤ))
    (he : 0 ≤ e) (heu : e ≤ 2*k) (hore : n ≤ 3*k+1+k*e)
    (hwidth : (n-2*k-e-2)*(2*(n-2*k)+k*e) ≤ k*(k+1)*(k+e))
    (horder : ((t.val : ℤ)+1)*(k-(t.val : ℤ)+2)-1 ≤ n)
    (hbridge : 4*(t.val : ℤ) ≤ k → 4*n < k*(k-1) →
      ((t.val : ℤ)+2)*(k-2*(t.val : ℤ)+2)-1 ≤ n) : False := by
  have htab := (all_windows t).resolve_left (by omega)
  obtain ⟨l,u,hl,hu,hv⟩ := scan_covers htab (by omega : 3*(t.val : ℤ)+1 ≤ k) hstop
  simp only [valid,decide_eq_true_eq] at hv
  obtain ⟨hl0,_,hfloor,ha,hb,hL,hU⟩ := hv
  have hr := lower_ratio (s := (t.val : ℤ)) (by exact_mod_cast hs) hl0.le hl horder hbridge
  exact window_impossible hl0 hl hu he heu hr hore hwidth hfloor ha hb hL hU
end Graph189WindowCover
end

section
namespace Graph189LargeDegree
theorem no_high_degree {s k n : ℤ}
    (hs : 10 ≤ s) (hk : 2*s^2+3*s-2 ≤ k)
    (hhalf : 6*(s-1) < k → 2*n < (2*s+3)*k+4*s+4)
    (hthree : 6*(s-1) < k → (s-2)*(n-2*s-3) < ((s+1)*(s-2)+3)*k)
    (hrob : 4*s ≤ k → 4*n < k*(k-1) → (s+2)*(k-2*s+2)-1 ≤ n)
    (halt : 4*s ≤ k → 4*n < k*(k-1) →
      (∃ r d : ℤ, 1 ≤ d ∧ r ≤ s ∧ k*d≤2*k+(k+1)*r-n) ∨
      (s+2)*(k-s+1)-1 ≤ n) : False := by
  have hss := mul_nonneg (by omega : 0 ≤ s) (sub_nonneg.mpr hs)
  have hkbound : 4*s+11 ≤ k := by nlinarith only [hs,hk,hss]
  have hdeg : 6*(s-1) < k := by nlinarith only [hs,hss,hk]
  have hk0 : 0 ≤ k := by omega
  have small := hhalf hdeg
  have hp := mul_nonneg hk0 (sub_nonneg.mpr hkbound)
  have hn : 4*n < k*(k-1) := by nlinarith only [small,hp,hkbound,hs]
  have big := hrob (by omega) hn
  have horder : (s+1)*k+s < n := by nlinarith only [big,hk]
  rcases halt (by omega) hn with ⟨r,d,hd,hr,hwed⟩|hfull
  · have h₁ := mul_le_mul_of_nonneg_left hd hk0
    have h₂ := mul_le_mul_of_nonneg_left hr (show 0 ≤ k+1 by omega)
    nlinarith only [h₁,h₂,hwed,horder]
  · have h₁ := mul_le_mul_of_nonneg_left hfull (show 0 ≤ s-2 by omega)
    have h₂ := hthree hdeg
    have h₃ := mul_le_mul_of_nonneg_left hk (show 0 ≤ s-5 by omega)
    have h₄ := mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hs)
    have h₅ := mul_nonneg (show 0 ≤ s by omega) (show 0≤2*s-13 by omega)
    nlinarith only [h₁,h₂,h₃,h₄,h₅]
end Graph189LargeDegree
end

section
namespace Graph189InfiniteTail
theorem square_order_bound {n k e x : ℚ}
    (hk : 1 ≤ k) (he : 0 ≤ e) (hemax : e ≤ 2*k) (hn : n=k*x)
    (hroot : n ≤ 3*k+1+k*e)
    (hwidth : (n-2*k-e-2)*(2*(n-2*k)+k*e) ≤ k*(k+1)*(k+e))
    (hx : 9 ≤ x) : 3*(x-9)^2 ≤ k+1 := by
  subst n
  have hk0 : 0 < k := by linarith
  have hemin : x-4 ≤ e := (mul_le_mul_iff_right₀ hk0).mp (by nlinarith only [hroot, hk])
  have hfirst : k*(x-7) ≤ k*x-2*k-e-2 := by nlinarith only [hemax, hk]
  have hw : 0 ≤ 2*x-4+e := by linarith
  have hprod : (k*x-2*k-e-2)*(2*x-4+e) ≤ (k+1)*(k+e) := by
    apply (mul_le_mul_iff_right₀ hk0).mp
    nlinarith only [hwidth]
  have hrhs := mul_nonneg (sub_nonneg.mpr hk) he
  have hleft := mul_le_mul_of_nonneg_right hfirst hw
  have hbase : (x-7)*(2*x-4+e) ≤ k+1+2*e := by
    apply (mul_le_mul_iff_right₀ hk0).mp
    nlinarith only [hleft, hprod, hrhs]
  have hmore := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hemin)
  nlinarith only [hbase, hmore, hx]
theorem connectivity_lt_100 {s k n : ℚ}
    (hk : 3*s < k)
    (horder : (s+1)*(k-s+2)-1 ≤ n)
    (hside : (n-2*k-1)*(k-s) ≤ s*k*k)
    (hsquare : 9 ≤ n/k → 3*(n/k-9)^2 ≤ k+1)
    (hbridge : 4*s ≤ k → 4*n < k*(k-1) →
      (s+2)*(k-2*s+2)-1 ≤ n)
    (hcut : 6*(s-1) < k →
      (s-2)*(n-2*s-3) < ((s+1)*(s-2)+3)*k) :
    s < 100 := by
  by_contra! hs
  have hs0 : 0 ≤ s := by linarith
  have hk0 : 0 < k := by linarith
  have hsquare100 := mul_nonneg hs0 (sub_nonneg.mpr hs)
  let x := n/k
  have hnx : n=x*k := (div_mul_cancel₀ n hk0.ne').symm
  have htwo : 2*s/3 ≤ x := by
    apply (mul_le_mul_iff_left₀ hk0).mp
    have hd := mul_nonneg hs0 (sub_nonneg.mpr hk.le)
    nlinarith only [horder, hnx, hd, hk0, hs0]
  have hx9 : 9 ≤ x := by linarith
  have hsq : 3*(x-9)^2 ≤ k+1 := hsquare hx9
  by_cases hdeg : k < 25*s
  · have hasq := mul_self_le_mul_self
        (by linarith : (0:ℚ) ≤ s/2) (by linarith : s/2 ≤ x-9)
    nlinarith only [hsquare100, hasq, hsq, hdeg, hs]
  · have h25 : 25*s ≤ k := le_of_not_gt hdeg
    have h24 : 24*s/25 ≤ x := by
      apply (mul_le_mul_iff_left₀ hk0).mp
      have hd := mul_nonneg hs0 (sub_nonneg.mpr h25)
      nlinarith only [horder, hnx, hd, hk0, hs0]
    have hup : n ≤ (2*s+3)*k := by
      by_contra! hn
      have hroot : 2*s*k < n-2*k-1 := by nlinarith only [hn, hk, hs]
      have hm := mul_lt_mul_of_pos_right hroot (by linarith : 0 < k-s)
      have hx := mul_nonneg (mul_nonneg hs0 hk0.le) (by linarith : 0 ≤ k-2*s)
      nlinarith only [hm, hx, hside]
    have hgap := mul_lt_mul_of_pos_right (by linarith : 4*(2*s+3) < k-1) hk0
    have hsmall : 4*n < k*(k-1) := by nlinarith only [hgap, hup]
    have hlow := hbridge (by linarith) hsmall
    have hhigh := hcut (by linarith)
    have hm := mul_le_mul_of_nonneg_left hlow (by linarith : 0 ≤ s-2)
    have hfold : (s-5)*k < (2*s^2+4*s)*(s-2) := by nlinarith only [hm, hhigh]
    have hpoly : (2*s^2+4*s)*(s-2) < (s-5)*(2*s^2+11*s) := by
      nlinarith only [mul_pos (by linarith : 0 < s) (by linarith : 0 < s-47)]
    have hkmax := (mul_lt_mul_iff_right₀ (by linarith : 0 < s-5)).mp (hfold.trans hpoly)
    have hasq := mul_self_le_mul_self
        (by linarith : (0:ℚ) ≤ 6*s/7) (by linarith : 6*s/7 ≤ x-9)
    nlinarith only [hsquare100, hasq, hsq, hkmax, hs]
theorem degree_lt_cutoff {s k n : ℚ} (hs : 5 ≤ s)
    (hbridge : 4*s ≤ k → 4*n < k*(k-1) →
      (s+2)*(k-2*s+2)-1 ≤ n)
    (hcut : 6*(s-1) < k → 2*n < (2*s+3)*k+4*s+4) :
    k < 4*s^2+8*s-2 := by
  by_contra! hk
  have hkbound : 4*s+11 ≤ k := by nlinarith [sq_nonneg s]
  have hhigh := hcut (by nlinarith [sq_nonneg s])
  have hmul := mul_nonneg (by linarith : (0:ℚ) ≤ k) (sub_nonneg.mpr hkbound)
  have hsmall : 4*n < k*(k-1) := by nlinarith only [hhigh, hmul, hkbound, hs]
  have hlow := hbridge (by linarith) hsmall
  nlinarith only [hhigh, hlow, hk]
theorem finite_rectangle_of_width {s k n e w : ℚ}
    (hs : 5 ≤ s) (hk : 3*s < k) (he : 0 ≤ e) (hemax : e ≤ 2*k)
    (hroot : n ≤ 3*k+1+k*e)
    (hwlo : 2*(n-2*k)+k*e ≤ (k+1)*w)
    (hwhi : w*(n-2*k-e-2) ≤ k*(k+e))
    (horder : (s+1)*(k-s+2)-1 ≤ n)
    (hside : (n-2*k-1)*(k-s) ≤ s*k*k)
    (hbridge : 4*s ≤ k → 4*n < k*(k-1) →
      (s+2)*(k-2*s+2)-1 ≤ n)
    (hcut1 : 6*(s-1) < k → 2*n < (2*s+3)*k+4*s+4)
    (hcut2 : 6*(s-1) < k →
      (s-2)*(n-2*s-3) < ((s+1)*(s-2)+3)*k) :
    s < 100 ∧ k < 4*s^2+8*s-2 := by
  have hk1 : 1 ≤ k := by linarith
  have hk0 : 0 < k := by linarith
  have hfactor : 0 ≤ n-2*k-e-2 := by
    have hleft := mul_nonneg (by linarith : 0 ≤ s-3) (sub_nonneg.mpr hk.le)
    have hsquare := mul_nonneg (by linarith : 0 ≤ s) (sub_nonneg.mpr hs)
    nlinarith only [horder, hemax, hleft, hsquare, hs]
  have h₁ := mul_le_mul_of_nonneg_left hwlo hfactor
  have h₂ := mul_le_mul_of_nonneg_left hwhi (by linarith : 0 ≤ k+1)
  have hwidth : (n-2*k-e-2)*(2*(n-2*k)+k*e) ≤ k*(k+1)*(k+e) := by
    nlinarith only [h₁,h₂]
  have hnx : n=k*(n/k) := by rw [mul_comm, div_mul_cancel₀ n hk0.ne']
  exact ⟨connectivity_lt_100 hk horder hside
    (square_order_bound hk1 he hemax hnx hroot hwidth) hbridge hcut2,
    degree_lt_cutoff hs hbridge hcut1⟩
end Graph189InfiniteTail
end

section
namespace Graph189NineCutDebit
theorem three_excess {n k e w : ℚ}
    (kp : 0 < k) (nk : 8*k+2 ≤ n) (he : 0 ≤ e) (emax : e ≤ 2*k)
    (width : 2*(n-2*k)+k*e ≤ (k+1)*w)
    (budget : w*(n-2*k-e-2) ≤ k*(k+e)) : 3*e ≤ k := by
  have ew : e ≤ w := by
    apply (le_of_mul_le_mul_left ?_ (by linarith : 0 < k+1))
    nlinarith
  have ww : 0 ≤ w := he.trans ew
  have a := mul_le_mul_of_nonneg_right ew (by linarith : 0 ≤ 4*k)
  have b := mul_le_mul_of_nonneg_left (by linarith : 4*k ≤ n-2*k-e-2) ww
  have e3 : 3*e ≤ k := by
    apply (le_of_mul_le_mul_left ?_ kp)
    nlinarith only [a,b,budget]
  exact e3
theorem no_low_at_nine {n k e w x y d r : ℚ}
    (hk : 163 ≤ k) (base : 10*k-71 ≤ n)
    (he : 0 ≤ e) (emax : e ≤ 2*k)
    (width : 2*(n-2*k)+k*e ≤ (k+1)*w)
    (budget : w*(n-2*k-e-2) ≤ k*(k+e))
    (hx : 0 ≤ x) (side : x ≤ y) (cross : x*(y-k) ≤ 9*k*k)
    (hd : 1 ≤ d) (nine : r = 9 ∨ r ≤ 8)
    (low : k*d ≤ 2*k+(k+1)*r-n)
    (mixed : (r-1)*(k-8) ≤ 10*k-n+x+9+r*(e+8)) : False := by
  have kp : 0 < k := by linarith
  have nk : 8*k+2 ≤ n := by linarith
  have r9 : r = 9 := by
    rcases nine with h | h
    · exact h
    · have kd := mul_le_mul_of_nonneg_left hd kp.le
      have cap := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ k+1)
      nlinarith
  subst r
  have e3 := three_excess kp nk he emax width budget
  have x3 : 3*x ≤ 11*k := by
    by_contra! bigger
    have xx := mul_nonneg hx (sub_nonneg.mpr side)
    have product := mul_nonneg (sub_nonneg.mpr bigger.le)
      (by linarith : 0 ≤ 3*x+8*k)
    nlinarith only [product,xx,cross,sq_pos_of_pos kp]
  linarith
theorem no_lifted_nine_middle {n k e w : ℚ}
    (hk : 163 ≤ k) (ku : k ≤ 192) (lift : 11*k-89 ≤ n)
    (rooted : n ≤ 3*k+1+k*e) (gap : e ≤ 7 ∨ 8 ≤ e)
    (he : 0 ≤ e) (emax : e ≤ 2*k)
    (width : 2*(n-2*k)+k*e ≤ (k+1)*w)
    (budget : w*(n-2*k-e-2) ≤ k*(k+e)) : False := by
  have kp : 0 < k := by linarith
  have kp1 : 0 < k+1 := by linarith
  have pos := sq_pos_of_pos kp
  have e8 : 8 ≤ e := by
    rcases gap with h | h
    · have t := mul_le_mul_of_nonneg_left h kp.le
      nlinarith
    · exact h
  have e3 := three_excess kp (by linarith) he emax width budget
  have lowA : 81*k/10 ≤ n-2*k-e-2 := by linarith
  have lowB : 169*k/10 ≤ 2*(n-2*k) := by linarith
  have a0 : 0 ≤ n-2*k-e-2 := by linarith
  have ke := mul_nonneg kp.le he
  have b0 : 0 ≤ 169*k/10+k*e := by linarith
  have h1 := mul_le_mul_of_nonneg_right width a0
  have h2 := mul_le_mul_of_nonneg_left budget kp1.le
  have h3 := mul_le_mul_of_nonneg_right lowA b0
  have h4 := mul_le_mul_of_nonneg_left (add_le_add_right lowB (k*e)) a0
  have h5 := mul_le_mul_of_nonneg_right (by linarith : k+1 ≤ 193) pos.le
  have h6 := mul_le_mul_of_nonneg_right (by linarith : k+1 ≤ 101*k/100) ke
  have win := mul_pos (by linarith : 0 < 709*e-5611) pos
  nlinarith only [h1,h2,h3,h4,h5,h6,win]
end Graph189NineCutDebit
end

section
namespace Graph189EightCutoff
theorem connectivity_le_eight {s k n e w : ℤ} (hs : 5 ≤ s) (hk : 3*s < k)
    (he : 0 ≤ e) (hemax : e≤2*k) (hore : n≤3*k+1+k*e)
    (hwlo : 2*(n-2*k)+k*e≤(k+1)*w)
    (hwhi : w*(n-2*k-e-2) ≤ k*(k+e))
    (hbase : (s+1)*(k-s+2)-1 ≤ n)
    (hside : (n-2*k-1)*(k-s) ≤ s*k*k)
    (hbridge : 4*s ≤ k → 4*n < k*(k-1) → (s+2)*(k-2*s+2)-1 ≤ n)
    (hhalf : 6*(s-1) < k → 2*n<(2*s+3)*k+4*s+4)
    (hthree : 6*(s-1) < k → (s-2)*(n-2*s-3)<((s+1)*(s-2)+3)*k)
    (halt : 4*s ≤ k → 4*n < k*(k-1) →
      (∃ r d x y : ℤ, 1 ≤ d ∧ r ≤ s ∧ 0 ≤ x ∧ x ≤ y ∧ x*(y-k) ≤ s*k*k ∧
        k*d≤2*k+(k+1)*r-n ∧ (r-1)*(k-s+1)≤(s+1)*k-n+x+s+r*(e+s-1)) ∨
      (s+2)*(k-s+1)-1 ≤ n) :
    s≤8 := by
  by_contra! hlarge
  have h9 : 9 ≤ s := by omega
  have htail := Graph189InfiniteTail.finite_rectangle_of_width
    (s := (s:ℚ)) (k := (k:ℚ)) (n := (n:ℚ)) (e := (e:ℚ)) (w := (w:ℚ))
    (by exact_mod_cast hs) (by exact_mod_cast hk) (by exact_mod_cast he)
    (by exact_mod_cast hemax) (by exact_mod_cast hore) (by exact_mod_cast hwlo)
    (by exact_mod_cast hwhi) (by exact_mod_cast hbase) (by exact_mod_cast hside)
    (by intro h₁ h₂; exact_mod_cast hbridge (by exact_mod_cast h₁) (by exact_mod_cast h₂))
    (by intro h; exact_mod_cast hhalf (by exact_mod_cast h))
    (by intro h; exact_mod_cast hthree (by exact_mod_cast h))
  have h100 : s<100 := by exact_mod_cast htail.1
  have hk0 : 0 ≤ k := by omega
  have hf : 0 ≤ n-2*k-e-2 := by
    have h₁ := mul_nonneg (show 0 ≤ s-3 by omega) (sub_nonneg.mpr hk.le)
    have h₂ := mul_nonneg (show 0 ≤ s by omega) (sub_nonneg.mpr hs)
    nlinarith only [h₁,h₂,hbase,hemax,hs]
  have hw₁ := mul_le_mul_of_nonneg_left hwlo hf
  have hw₂ := mul_le_mul_of_nonneg_left hwhi (show 0 ≤ k+1 by omega)
  have hw : (n-2*k-e-2)*(2*(n-2*k)+k*e) ≤ k*(k+1)*(k+e) := by nlinarith only [hw₁,hw₂]
  by_cases hsmall : k ≤ Graph189WindowCover.lastDegree s
  · let t : Fin 100 := ⟨s.toNat, by omega⟩
    have ht : (t.val:ℤ)=s := by dsimp [t]; omega
    exact Graph189WindowCover.no_lower_range t (by omega)
      (by simpa only [ht] using hk) (by simpa only [ht] using hsmall)
      he hemax hore hw (by simpa only [ht] using hbase) (by simpa only [ht] using hbridge)
  by_cases heq : s=9
  · subst s
    change ¬ k≤162 at hsmall
    have kk : 163 ≤ k := by omega
    have hu := hhalf (by omega)
    have hm := mul_nonneg hk0 (show 0 ≤ k-50 by omega)
    have hcut : 4*n < k*(k-1) := by nlinarith only [hu,hm,kk]
    rcases halt (by omega) hcut with ⟨r,d,x,y,hd,hr,hx,hxy,hp,hl,hdebit⟩|hlift
    · apply Graph189NineCutDebit.no_low_at_nine (n:=(n:ℚ)) (k:=(k:ℚ)) (e:=(e:ℚ))
        (w:=(w:ℚ)) (x:=(x:ℚ)) (y:=(y:ℚ)) (d:=(d:ℚ)) (r:=(r:ℚ))
      · exact_mod_cast kk
      · exact_mod_cast (show 10*k-71 ≤ n by nlinarith only [hbase])
      · exact_mod_cast he
      · exact_mod_cast hemax
      · exact_mod_cast hwlo
      · exact_mod_cast hwhi
      · exact_mod_cast hx
      · exact_mod_cast hxy
      · exact_mod_cast hp
      · exact_mod_cast hd
      · rcases (show r=9 ∨ r≤8 by omega) with h|h
        · left; exact_mod_cast h
        · right; exact_mod_cast h
      · exact_mod_cast hl
      · exact_mod_cast (show (r-1)*(k-8)≤10*k-n+x+9+r*(e+8) by nlinarith only [hdebit])
    · have hf9 : 11*k-89 ≤ n := by nlinarith only [hlift]
      by_cases h192 : k≤192
      · apply Graph189NineCutDebit.no_lifted_nine_middle
            (n:=(n:ℚ)) (k:=(k:ℚ)) (e:=(e:ℚ)) (w:=(w:ℚ))
        · exact_mod_cast kk
        · exact_mod_cast h192
        · exact_mod_cast hf9
        · exact_mod_cast hore
        · rcases (show e≤7 ∨ 8 ≤ e by omega) with h|h
          · left; exact_mod_cast h
          · right; exact_mod_cast h
        · exact_mod_cast he
        · exact_mod_cast hemax
        · exact_mod_cast hwlo
        · exact_mod_cast hwhi
      · have upper := hthree (by omega)
        nlinarith only [upper,hf9,h192]
  · simp only [Graph189WindowCover.lastDegree,if_neg heq] at hsmall
    apply Graph189LargeDegree.no_high_degree (s:=s) (k:=k) (n:=n) (by omega)
      (by nlinarith only [hsmall]) hhalf hthree hbridge
    intro h₁ h₂
    rcases halt h₁ h₂ with ⟨r,d,x,y,hd,hr,_,_,_,hl,_⟩|h
    · exact Or.inl ⟨r,d,hd,hr,hl⟩
    · exact Or.inr h
end Graph189EightCutoff
end

section
namespace Graph189SmallWindowCover
open Graph189FiniteDomain Graph189WidthWindows
def independent (k : ℤ) : ℤ := (k*(k-1)+3)/4
def startOrder (s k : ℤ) : ℤ :=
  let base := (s+1)*(k-s+2)-1
  if 4*s ≤ k then max base (min ((s+2)*(k-2*s+2)-1) (independent k)) else base
def maxDeficit (s k : ℤ) : ℤ :=
  if s=5 ∧ 46 ≤ k ∧ k≤58 then 0 else
    max 0 (min (s-1) ((2*k+(k+1)*s-startOrder s k)/k))
def lower (s k : ℤ) : ℤ :=
  let d := maxDeficit s k
  if 3*s<2*(k-d-1) ∧ 2*s ≤ k-2*d-2 then
    max (startOrder s k) (min ((s+2)*(k-d-s+1)-1) (independent k))
  else startOrder s k
theorem lower_le {s k n d : ℤ} (hs : 5 ≤ s) (hk : 3*s < k)
    (hbase : (s+1)*(k-s+2)-1 ≤ n)
    (hbridge : 4*s ≤ k → 4*n < k*(k-1) → (s+2)*(k-2*s+2)-1 ≤ n)
    (hd : 0 ≤ d) (hdmax : d ≤ s-1)
    (hwedge : 0 < d → k*d≤2*k+(k+1)*s-n)
    (hfive : s=5 → 46 ≤ k → k≤58 → d=0)
    (hlift : 3*s<2*(k-d-1) → 2*s ≤ k-2*d-2 → 4*n < k*(k-1) →
      (s+2)*(k-d-s+1)-1 ≤ n) : lower s k ≤ n := by
  have hk0 : 0 < k := by omega
  have hind : k*(k-1)≤4*n → independent k ≤ n := by unfold independent; omega
  have hstart : startOrder s k ≤ n := by
    unfold startOrder
    split
    next h =>
      apply max_le hbase
      by_cases hc : 4*n < k*(k-1)
      · exact (min_le_left _ _).trans (hbridge h hc)
      · exact (min_le_right _ _).trans (hind (by omega))
    next => exact hbase
  have hmax : d ≤ maxDeficit s k := by
    unfold maxDeficit
    split
    next h => rw [hfive h.1 h.2.1 h.2.2]
    next =>
      by_cases hpos : 0 < d
      · have hr : d≤(2*k+(k+1)*s-startOrder s k)/k := by
          apply (Int.le_ediv_iff_mul_le hk0).mpr
          nlinarith only [hwedge hpos,hstart]
        exact (le_min hdmax hr).trans (le_max_right _ _)
      · exact (by omega : d≤0).trans (le_max_left _ _)
  dsimp only [lower]
  split
  next h =>
    apply max_le hstart
    by_cases hc : 4*n < k*(k-1)
    · have hl := hlift (by omega) (by omega) hc
      have ha := mul_nonneg (show 0 ≤ s+2 by omega) (sub_nonneg.mpr hmax)
      apply (min_le_left _ _).trans
      nlinarith only [ha,hl]
    · exact (min_le_right _ _).trans (hind (by omega))
  next => exact hstart
def badOrder (s k l : ℤ) : Bool := decide
  (s*k*k < (l-2*k-1)*(k-s) ∨
    (6*(s-1) < k ∧ ((2*s+3)*k+4*s+4≤2*l ∨
       ((s+1)*(s-2)+3)*k≤(s-2)*(l-2*s-3))))
def badWidth (k l : ℤ) : Bool :=
  let m := 4*k
  let q := 4*l
  let e := -((-(q-3*m-4))/m)
  decide (m*(e-1) < q-3*m-4 ∧ 0 ≤ first m q (2*k) ∧ 0 ≤ second m q e ∧
    0 < debit m q k e ∧ 0 < debit m q k (2*k))
def populationCap : Nat → Nat → ℤ
  | 5, 51 => 62
  | 5, 52 => 63
  | 5, 53 => 64
  | 5, 54 => 65
  | 5, 55 => 66
  | 5, 56 => 67
  | 5, 57 => 67
  | 5, 58 => 68
  | 5, 59 => 72
  | 5, 60 => 73
  | 5, 61 => 74
  | 5, 62 => 75
  | 5, 63 => 73
  | 5, 64 => 74
  | 5, 65 => 75
  | 5, 66 => 76
  | 5, 67 => 77
  | 5, 68 => 78
  | 5, 69 => 79
  | 5, 70 => 80
  | 5, 71 => 81
  | 5, 72 => 82
  | 5, 73 => 83
  | 5, 74 => 84
  | 5, 75 => 85
  | 5, 76 => 86
  | 5, 77 => 87
  | 5, 78 => 88
  | 5, 79 => 89
  | 5, 80 => 90
  | 5, 81 => 91
  | 6, 77 => 90
  | 6, 78 => 91
  | 6, 79 => 92
  | 6, 80 => 93
  | 6, 81 => 94
  | 6, 82 => 95
  | 6, 83 => 96
  | 6, 84 => 97
  | 6, 85 => 98
  | 6, 86 => 99
  | 6, 87 => 100
  | 6, 88 => 99
  | 6, 89 => 100
  | 6, 90 => 101
  | 6, 91 => 102
  | 6, 92 => 103
  | 6, 93 => 103
  | 6, 94 => 104
  | 6, 95 => 105
  | 6, 96 => 106
  | 6, 97 => 107
  | 6, 98 => 108
  | 6, 99 => 109
  | 6, 100 => 110
  | 6, 101 => 111
  | 6, 102 => 112
  | 6, 103 => 113
  | 6, 104 => 114
  | 6, 105 => 115
  | 6, 106 => 116
  | 6, 107 => 117
  | 6, 108 => 118
  | 6, 109 => 119
  | 7, 113 => 126
  | 7, 114 => 127
  | 7, 115 => 128
  | 7, 116 => 129
  | 7, 117 => 128
  | 7, 118 => 129
  | 7, 119 => 130
  | 7, 120 => 131
  | 7, 121 => 132
  | 7, 122 => 133
  | 7, 123 => 134
  | 7, 124 => 135
  | 7, 125 => 136
  | 7, 126 => 137
  | 7, 127 => 138
  | 7, 128 => 139
  | 7, 129 => 140
  | 7, 130 => 141
  | 7, 131 => 142
  | 7, 132 => 143
  | 7, 133 => 144
  | 7, 134 => 145
  | 7, 135 => 146
  | 7, 136 => 147
  | 7, 137 => 148
  | 7, 138 => 149
  | 7, 139 => 150
  | 7, 140 => 151
  | 7, 141 => 152
  | 8, 158 => 170
  | 8, 159 => 171
  | 8, 160 => 172
  | 8, 161 => 173
  | 8, 162 => 174
  | 8, 163 => 175
  | 8, 164 => 176
  | 8, 165 => 177
  | 8, 166 => 178
  | 8, 167 => 179
  | 8, 168 => 180
  | 8, 169 => 181
  | 8, 170 => 182
  | 8, 171 => 183
  | 8, 172 => 184
  | 8, 173 => 185
  | 8, 174 => 186
  | 8, 175 => 187
  | 8, 176 => 188
  | 8, 177 => 189
  | _, _ => 0
def band (s k : ℤ) : Band :=
  ⟨s,k,lower s k,lower s k,populationCap s.toNat k.toNat⟩
def check (s k : ℤ) : Bool := decide (
  s<5 ∨ 8 < s ∨ k<26 ∨ k≤3*s ∨ 4*s^2+8*s-2 ≤ k ∨ badOrder s k (lower s k)=true ∨
  badWidth k (lower s k)=true ∨ valid (band s k)=true)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem all_pairs : ∀ s : Fin 9, ∀ k : Fin 318, check s.val k.val = true := by
  decide
theorem terminal_quotas {s k n e : ℤ} (hs : 5 ≤ s) (hs8 : s≤8) (hk26 : 26 ≤ k)
    (hk : 3*s < k) (hkmax : k<4*s^2+8*s-2)
    (he : 0 ≤ e) (hemax : e≤2*k) (hore : n≤3*k+1+k*e)
    (hwidth : (n-2*k-e-2)*(2*(n-2*k)+k*e) ≤ k*(k+1)*(k+e))
    (hl : lower s k ≤ n)
    (hside : (n-2*k-1)*(k-s) ≤ s*k*k)
    (hhalf : 6*(s-1) < k → 2*n<(2*s+3)*k+4*s+4)
    (hthree : 6*(s-1) < k → (s-2)*(n-2*s-3)<((s+1)*(s-2)+3)*k) :
    valid (band s k)=true := by
  have hsquare := mul_nonneg (show 0 ≤ s+8 by omega) (sub_nonneg.mpr hs8)
  have hk318 : k<318 := by nlinarith only [hsquare,hs8,hkmax]
  let i : Fin 9 := ⟨s.toNat,by omega⟩
  let j : Fin 318 := ⟨k.toNat,by omega⟩
  have hi : (i.val:ℤ)=s := by dsimp [i]; omega
  have hj : (j.val:ℤ)=k := by dsimp [j]; omega
  have h := all_pairs i j
  rw [hi,hj] at h
  simp only [check,decide_eq_true_eq] at h
  rcases h with h|h|h|h|h|ho|hw|h
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [badOrder,decide_eq_true_eq] at ho
    rcases ho with h|⟨hc,h|h⟩
    · have hp := mul_le_mul_of_nonneg_right hl (show 0 ≤ k-s by omega)
      nlinarith only [hp,h,hside]
    · have hh := hhalf hc
      omega
    · have hh := hthree hc
      have hp := mul_le_mul_of_nonneg_left hl (show 0 ≤ s-2 by omega)
      nlinarith only [hh,hp,h]
  · simp only [badWidth,decide_eq_true_eq] at hw
    obtain ⟨hf,ha,hb,h1,h2⟩ := hw
    have hk0 : 0 < k := by omega
    have hq := mul_le_mul_of_nonneg_right hl hk0.le
    exact (window_impossible (L:=k) (H:=k) (q:=4*lower s k)
      hk0 le_rfl le_rfl he hemax (by nlinarith only [hq]) hore hwidth hf ha hb h1 h2).elim
  · exact h
end Graph189SmallWindowCover
end

section
namespace Graph189FiveCutDebit
def gap (k z : ℤ) :=
  (25*k-295-z)*(50*k-570+k*z)-5*k*(k+1)*(5*k+z)
theorem endpoints {k : ℤ} (hk : 46 ≤ k) (ku : k ≤ 58) :
    0 < gap k k ∧ 0 < gap k (10*k) := by
  let t := k-46
  have t0 : 0 ≤ t := by dsimp [t]; omega
  have t12 : 0 ≤ 12-t := by dsimp [t]; omega
  have tt := sq_nonneg t
  have c := mul_nonneg t0 tt
  have u := mul_nonneg t12 tt
  have v := mul_nonneg t12 t0
  constructor
  · have eq : gap k k = -6*t^3+47*t^2+13982*t+127854 := by dsimp [gap,t]; ring
    rw [eq]
    nlinarith only [u,v,t0]
  · have eq : gap k (10*k) = 25*(3*t^3+323*t^2+9740*t+63306) := by dsimp [gap,t]; ring
    rw [eq]
    nlinarith only [c,tt,t0]
theorem small_excess {k n e : ℤ} (hk : 46 ≤ k) (ku : k ≤ 58)
    (hn : 7*k-57 ≤ n) (he : 0 ≤ e) (h2 : e ≤ 2*k)
    (width : (n-2*k-e-2)*(2*(n-2*k)+k*e) ≤ k*(k+1)*(k+e)) : 5*e < k := by
  have ke := mul_nonneg (show 0 ≤ k by omega) he
  have m := mul_le_mul (show 5*k-59-e ≤ n-2*k-e-2 by omega)
    (show 10*k-114+k*e ≤ 2*(n-2*k)+k*e by omega)
    (show 0 ≤ 10*k-114+k*e by omega) (show 0 ≤ n-2*k-e-2 by omega)
  have g : gap k (5*e) ≤ 0 := by
    dsimp [gap]
    nlinarith only [m,width]
  obtain ⟨gl,gr⟩ := endpoints hk ku
  by_contra! h
  have eqLeft : k ≠ 5*e := by rintro eq; rw [← eq] at g; omega
  have eqRight : 5*e ≠ 10*k := by rintro eq; rw [eq] at g; omega
  have p := mul_pos (show 0 < 10*k-5*e by omega) (show 0 < gap k k-gap k (5*e) by omega)
  have q := mul_pos (show 0 < 5*e-k by omega) (show 0 < gap k (10*k)-gap k (5*e) by omega)
  have c := mul_nonneg (mul_nonneg (mul_nonneg (show 0 ≤ k by omega)
    (show 0 ≤ 10*k-5*e by omega)) (show 0 ≤ 5*e-k by omega))
    (show 0 ≤ 10*k-k by omega)
  dsimp [gap] at p q
  nlinarith only [p,q,c]
theorem no_low {k n e x y d r : ℤ} (hk : 46 ≤ k) (ku : k ≤ 58)
    (hn : 7*k-57 ≤ n) (he : 0 ≤ e) (h2 : e ≤ 2*k)
    (width : (n-2*k-e-2)*(2*(n-2*k)+k*e) ≤ k*(k+1)*(k+e))
    (hx : 0 ≤ x) (hxy : x ≤ y) (hsum : x+y = n-5) (cross : x*(y-k) ≤ 5*k*k)
    (hd : 1 ≤ d) (hr : r ≤ 5) (low : n+k*d ≤ 2*k+(k+1)*r)
    (mixed : n+(r-1)*(k-4) ≤ 6*k+x+5+r*(e+4)) : False := by
  have kp : 0 < k := by omega
  have se := small_excess hk ku hn he h2 width
  have r5 : r = 5 := by
    by_contra! ne
    have kd := mul_le_mul_of_nonneg_left hd kp.le
    have rc := mul_le_mul_of_nonneg_left (show r ≤ 4 by omega) (show 0 ≤ k+1 by omega)
    nlinarith only [kd,rc,low,hn,hk]
  subst r
  have sq := sq_pos_of_pos kp
  have yy := mul_nonneg hx (sub_nonneg.mpr hxy)
  have x14 : 5*x < 14*k := by
    by_contra! big
    have t := mul_nonneg (show 0 ≤ 5*x-14*k by omega) (show 0 ≤ 5*x+9*k by omega)
    nlinarith only [t,yy,cross,sq]
  have x9 : 5*x ≤ 9*k := by
    by_contra! big
    have t := mul_nonneg (show 0 ≤ 5*x-9*k by omega) (show 0 ≤ 14*k-5*x by omega)
    have t' := mul_nonneg hx (show 0 ≤ 5*(x+y)-28*k by omega)
    nlinarith only [t,t',cross,sq]
  linarith
end Graph189FiveCutDebit
end

section
namespace Graph189ScalarConclusion
open Graph189FiniteDomain Graph189SmallWindowCover
theorem terminal_band {s k n e w d : ℤ} (hs : 5 ≤ s) (hk26 : 26 ≤ k) (hk : 3*s < k)
    (he : 0 ≤ e) (hemax : e≤2*k) (hore : n≤3*k+1+k*e)
    (hwlo : 2*(n-2*k)+k*e≤(k+1)*w)
    (hwhi : w*(n-2*k-e-2) ≤ k*(k+e))
    (hbase : (s+1)*(k-s+2)-1 ≤ n)
    (hside : (n-2*k-1)*(k-s) ≤ s*k*k)
    (hhalf : 6*(s-1) < k → 2*n<(2*s+3)*k+4*s+4)
    (hthree : 6*(s-1) < k → (s-2)*(n-2*s-3)<((s+1)*(s-2)+3)*k)
    (hd : 0 ≤ d)
    (hlow : 0 < d → ∃ r x y : ℤ, r ≤ s ∧ d ≤ r-1 ∧ 0 ≤ x ∧ x ≤ y ∧ x+y=n-s ∧
      x*(y-k) ≤ s*k*k ∧ k*d≤2*k+(k+1)*r-n ∧
      (r-1)*(k-s+1)≤(s+1)*k-n+x+s+r*(e+s-1))
    (hlift : 3*s<2*(k-d-1) → 2*s ≤ k-2*d-2 → 4*n < k*(k-1) →
      (s+2)*(k-d-s+1)-1 ≤ n) :
    s≤8 ∧ valid (band s k)=true ∧ (band s k).low ≤ n := by
  have hk0 : 0 ≤ k := by omega
  have hdmax : d ≤ s-1 := by
    by_cases hp : 0 < d
    · obtain ⟨r,_,_,hr,hh,_⟩ := hlow hp
      omega
    · omega
  have hbridge : 4*s ≤ k → 4*n < k*(k-1) → (s+2)*(k-2*s+2)-1 ≤ n := by
    intro h₁ h₂
    have hh := hlift (by omega) (by omega) h₂
    have hm := mul_nonneg (show 0 ≤ s+2 by omega) (sub_nonneg.mpr hdmax)
    nlinarith only [hm,hh]
  have hAlt : 4*s ≤ k → 4*n < k*(k-1) →
      (∃ r d x y : ℤ, 1 ≤ d ∧ r ≤ s ∧ 0 ≤ x ∧ x ≤ y ∧ x*(y-k) ≤ s*k*k ∧
        k*d≤2*k+(k+1)*r-n ∧ (r-1)*(k-s+1)≤(s+1)*k-n+x+s+r*(e+s-1)) ∨
      (s+2)*(k-s+1)-1 ≤ n := by
    intro ha hb
    by_cases hp : 0 < d
    · obtain ⟨r,x,y,hr,_,hx,hxy,_,hc,hw,hm⟩ := hlow hp
      exact Or.inl ⟨r,d,x,y,by omega,hr,hx,hxy,hc,hw,hm⟩
    · have hzero : d=0 := by omega
      have hh := hlift (by omega) (by omega) hb
      exact Or.inr (by simpa only [hzero,sub_zero] using hh)
  have hs8 := Graph189EightCutoff.connectivity_le_eight hs hk he hemax hore hwlo hwhi
    hbase hside hbridge hhalf hthree hAlt
  have hkc := Graph189InfiniteTail.degree_lt_cutoff (s:=(s:ℚ)) (k:=(k:ℚ))
    (n:=(n:ℚ)) (by exact_mod_cast hs)
    (by intro h₁ h₂; exact_mod_cast hbridge (by exact_mod_cast h₁) (by exact_mod_cast h₂))
    (by intro h; exact_mod_cast hhalf (by exact_mod_cast h))
  have hkmax : k<4*s^2+8*s-2 := by exact_mod_cast hkc
  have hf : 0 ≤ n-2*k-e-2 := by
    have h₁ := mul_nonneg (show 0 ≤ s-3 by omega) (sub_nonneg.mpr hk.le)
    have h₂ := mul_nonneg (show 0 ≤ s by omega) (sub_nonneg.mpr hs)
    nlinarith only [h₁,h₂,hbase,hemax,hs]
  have hw₁ := mul_le_mul_of_nonneg_left hwlo hf
  have hw₂ := mul_le_mul_of_nonneg_left hwhi (show 0 ≤ k+1 by omega)
  have hwidth : (n-2*k-e-2)*(2*(n-2*k)+k*e) ≤ k*(k+1)*(k+e) :=
    by nlinarith only [hw₁,hw₂]
  have hedge : 0 < d → k*d≤2*k+(k+1)*s-n := by
    intro hp
    obtain ⟨r,_,_,hr,_,_,_,_,_,hw,_⟩ := hlow hp
    have hh := mul_le_mul_of_nonneg_left hr (show 0 ≤ k+1 by omega)
    omega
  have hfiv : s=5 → 46 ≤ k → k≤58 → d=0 := by
    intro hs5 h46 h58
    subst s
    by_contra! hn
    obtain ⟨r,x,y,hr,_,hx,hxy,hsum,hp,hw,hm⟩ := hlow (by omega)
    have hn7 : 7*k-57 ≤ n := by
      by_cases hq : 4*n < k*(k-1)
      · have hh := hbridge (by omega) hq
        nlinarith only [hh]
      · have hh := mul_nonneg hk0 (show 0 ≤ k-46 by omega)
        nlinarith only [hh,hq,h46]
    exact Graph189FiveCutDebit.no_low (d:=d) (r:=r) h46 h58 hn7 he hemax hwidth hx hxy hsum hp
      (by omega) hr (by nlinarith only [hw]) (by nlinarith only [hm])
  have hl := lower_le hs hk hbase hbridge hd hdmax hedge hfiv hlift
  exact ⟨hs8,terminal_quotas hs hs8 hk26 hk hkmax he hemax hore hwidth hl hside hhalf hthree,hl⟩
end Graph189ScalarConclusion
end

section
namespace Graph189SyntheticBand
open Graph189FiniteDomain
def row (s k n : ℤ) : Band := ⟨s,k,n,n,k+k/(s-1)⟩
theorem build {s k n R z : ℤ} (hs : 5 ≤ s) (degree : 6*(s-1) < k)
    (eqR : R = n-s-1-(s+1)*k) (room : s ≤ R) (enough : 2*k≤(s-1)*R)
    (z0 : 0 ≤ z) (floor₁ : (s-1)*z ≤ k) (floor₂ : k<(s-1)*(z+1)) :
    valid ⟨s,k,n,n,k+z⟩ = true := by
  have k0 : 0 < k := by omega
  have r0 : 0 < R := by omega
  have st : 0 < s-1 := by omega
  have doubleZ : 2*z ≤ R := by
    apply (mul_le_mul_iff_right₀ st).mp
    nlinarith only [floor₁,enough]
  have zlt : z < R := by omega
  have zHalf : 2*z ≤ k := by
    have h := mul_nonneg (show 0 ≤ s-3 by omega) z0
    nlinarith only [floor₁,h]
  let h := n-s-1
  let a := k+z+1
  let b := h-k-a
  have hb : (s-1)*k ≤ b := by dsimp [b,h,a]; nlinarith only [eqR,zlt]
  have bk : k ≤ b := by
    have h := mul_nonneg (show 0 ≤ s-2 by omega) k0.le
    nlinarith only [hb,h]
  have apos : 0 ≤ a := by dsimp [a]; omega
  have ab : s*k*k < a*b := by
    have x := mul_nonneg apos (sub_nonneg.mpr hb)
    have y := mul_pos k0 (sub_pos.mpr floor₂)
    dsimp [a] at *
    nlinarith only [x,y]
  have bbw : s*k*k < b*(b-k) := by
    have y := mul_nonneg (show 0 ≤ s-4 by omega) k0.le
    have bb : 2*k ≤ b-k := by nlinarith only [hb,y]
    have b0 : 0 ≤ b := by omega
    have x := mul_nonneg b0 (sub_nonneg.mpr bb)
    have q := mul_nonneg (by omega : 0≤2*k) (sub_nonneg.mpr hb)
    have p := mul_pos (by omega : 0 < s-2) (mul_pos k0 k0)
    nlinarith only [x,q,p]
  have spare : s < s*(s-1)*s := by
    have u := mul_nonneg (show 0 ≤ s-2 by omega) (show 0 ≤ s by omega)
    have v := mul_nonneg (show 0 ≤ s*(s-1)-1 by nlinarith only [u,hs]) (show 0 ≤ s-1 by omega)
    nlinarith only [u,v,hs]
  have privateBound : (s*k-s*(s-1)+(k+z)+1)*s+(k+z) < h*s := by
    dsimp [h]
    have identity : (n-s-1)*s = ((s+1)*k+R)*s := by rw [show n-s-1 = (s+1)*k+R by omega]
    nlinarith only [identity,enough,doubleZ,floor₁,spare]
  have factor : k ≤ (s-2)*R := by
    have h := mul_nonneg (show 0 ≤ s-3 by omega) r0.le
    nlinarith only [enough,h]
  have quotas (c : ℤ) (hc : c=1 ∨ c=2) :
      (s*k+k-(s-c)*(s-c-1)+c+1)*(s-c)+k < h*(s-c) := by
    have hd : 3 ≤ s-c := by omega
    have room' : k ≤ (s-c)*R := by
      have t := mul_nonneg (by omega : 0≤2-c) r0.le
      nlinarith only [factor,t]
    have positive : 0 < (s-c)*(s-c-1)-c-1 := by
      have u := mul_nonneg (by omega : 0 ≤ s-c-3) (by omega : 0 ≤ s-c+2)
      nlinarith only [u,hd,show c≤2 by omega]
    have prod := mul_pos positive (show 0 < s-c by omega)
    have form : h = (s+1)*k+R := by dsimp [h]; linarith only [eqR]
    rw [form]
    nlinarith only [prod,room']
  simp only [valid,decide_eq_true_eq]
  change 5 ≤ s ∧ _ ∧ n ≤ n ∧ k ≤ b ∧ 0 ≤ b ∧ s*k*k < a*b ∧ s*k*k < b*(b-k) ∧
    (s+1)*k+2*s < n ∧ s*k+(k+z) < h ∧ _ ∧ k+z<2*k-s ∧ _ ∧ _
  refine ⟨hs,degree,le_rfl,bk,by omega,ab,bbw,?_,?_,privateBound,by omega,?_,?_⟩
  · nlinarith only [eqR,room]
  · dsimp [h]; nlinarith only [eqR,zlt]
  · simpa [quotaPass,h] using quotas 1 (Or.inl rfl)
  · simpa [quotaPass,h] using quotas 2 (Or.inr rfl)
theorem high_order {s k n : ℤ} (hs : 5 ≤ s) (degree : 6*(s-1) < k)
    (high : (2*s+3)*k+4*s+4 ≤ 2*n ∨
      ((s+1)*(s-2)+3)*k ≤ (s-2)*(n-2*s-3)) : valid (row s k n) = true := by
  let R := n-s-1-(s+1)*k
  have hR : s ≤ R ∧ 2*k≤(s-1)*R := by
    rcases high with h | h
    · have hr : k+2*s+2 ≤ 2*R := by dsimp [R]; nlinarith only [h]
      have rs : s ≤ R := by omega
      have diff := mul_nonneg (by omega : 0 ≤ s-5) (show 0 ≤ R by omega)
      exact ⟨rs,by nlinarith only [hr,diff,hs]⟩
    · have hh : 3*k ≤ (s-2)*(R-s-2) := by dsimp [R]; nlinarith only [h]
      have rs : s+2 ≤ R := by
        by_contra! bad
        have neg := mul_neg_of_pos_of_neg (by omega : 0 < s-2) (by omega : R-s-2<0)
        linarith
      have lift := mul_nonneg (by omega : 0 ≤ s-2) (by omega : 0 ≤ s+2)
      exact ⟨by omega,by nlinarith only [hh,lift,rs,hs,degree]⟩
  have st : 0 < s-1 := by omega
  apply build (R:=R) hs degree rfl hR.1 hR.2
  · exact Int.ediv_nonneg (by omega) st.le
  · simpa only [mul_comm] using (Int.ediv_mul_le k st.ne')
  · nlinarith only [Int.mul_ediv_add_emod k (s-1),Int.emod_lt_of_pos k st]
end Graph189SyntheticBand
end

section
namespace Graph189MixedDebit
open Finset
open scoped BigOperators
theorem trim_common_rows {V I : Type*} [DecidableEq V] [DecidableEq I]
    (B D W : Finset V) (S R : Finset I) (E : I → Finset V) (k t : ℕ)
    (subset : R ⊆ S) (active : R.Nonempty) (cover : B ⊆ D ∪ S.biUnion E)
    (dquota : D.card ≤ k)
    (row : ∀ i ∈ S, i ∉ R → (E i).card ≤ k)
    (marked : ∀ i ∈ R, (E i ∪ W).card ≤ k+t) :
    B.card + (R.card-1)*W.card ≤ (S.card+1)*k + R.card*t := by
  classical
  let F (i : I) := E i \ W
  let K := S \ R
  have cov : B ⊆ ((D ∪ W) ∪ R.biUnion F) ∪ K.biUnion E := by
    intro v hv
    rcases mem_union.mp (cover hv) with hd | he
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hd))
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
    by_cases h : i ∈ R
    · by_cases w : v ∈ W
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ w))
      · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨i,h,mem_sdiff.mpr ⟨he,w⟩⟩))
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨hi,h⟩,he⟩)
  have un : (K.biUnion E).card ≤ K.card*k := calc
    _ ≤ ∑ i ∈ K, (E i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ K, k := sum_le_sum fun i hi => row i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
    _ = _ := by simp
  have com : ∑ i ∈ R, ((F i).card + W.card) ≤ ∑ _i ∈ R, (k+t) := by
    apply sum_le_sum
    intro i hi
    exact (card_sdiff_add_card (E i) W).le.trans (marked i hi)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at com
  have unions := card_le_card cov
  have j1 := card_union_le D W
  have j2 := card_union_le (D ∪ W) (R.biUnion F)
  have j3 := card_union_le ((D ∪ W) ∪ R.biUnion F) (K.biUnion E)
  have raw := card_biUnion_le (s := R) (t := F)
  have cards := card_sdiff_add_card_eq_card subset
  change K.card+R.card=S.card at cards
  have ck := congrArg (fun n : ℕ => n*k) cards
  have rpos := card_pos.mpr active
  have cw := congrArg (fun n : ℕ => n*W.card) (show R.card-1+1=R.card by omega)
  nlinarith only [unions,j1,j2,j3,raw,un,com,dquota,ck,cw]
end Graph189MixedDebit
end

section
namespace Graph189MixedDebit
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
noncomputable def positiveEven (G : SimpleGraph V) (i : V) : Finset V := by
  classical
  exact (univ.filter fun y => Even (G.dist i y)).erase i
omit [DecidableRel G.Adj] in
theorem quota {i : V} {k : ℕ} (cap : G.distEven i ≤ k+1) :
    (positiveEven G i).card ≤ k := by
  classical
  let E := univ.filter fun y => Even (G.dist i y)
  have mem : i ∈ E := by simp [E]
  change (E.erase i).card ≤ k
  have h := card_erase_add_one mem
  change E.card ≤ k+1 at cap
  omega
omit [DecidableRel G.Adj] in
theorem two_mem {i v : V} (d : G.dist i v = 2) : v ∈ positiveEven G i := by
  classical
  have ne : v ≠ i := by rintro rfl; simp at d
  exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,by simp [d]⟩⟩
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem two {i p y : V} (ip : G.Adj i p) (py : G.Adj p y) (ne : i ≠ y)
    (miss : ¬G.Adj i y) : G.dist i y = 2 := by
  let walk : G.Walk i y := .cons ip (.cons py .nil)
  have hl := walk.reachable.one_lt_dist_of_ne_of_not_adj ne miss
  have hu : G.dist i y ≤ 2 := G.dist_le walk
  omega
def block (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (c : V) :=
  insert c (T ∩ G.neighborFinset c)
theorem block_subset {T : Finset V} {c : V} (hc : c ∈ T) : block G T c ⊆ T := by
  intro y hy
  exact (mem_insert.mp hy).elim (fun e => e ▸ hc) (fun h => (mem_inter.mp h).1)
theorem block_near {T : Finset V} {i c : V} (h : G.Adj i c) (out : i ∉ T) :
    block G T c ⊆ G.neighborFinset i ∪ positiveEven G i := by
  classical
  intro y hy
  rcases mem_insert.mp hy with rfl | hy
  · exact mem_union_left _ ((G.mem_neighborFinset _ _).mpr h)
  obtain ⟨yt,ey⟩ := mem_inter.mp hy
  by_cases iy : G.Adj i y
  · exact mem_union_left _ ((G.mem_neighborFinset _ _).mpr iy)
  · exact mem_union_right _ (two_mem (two h ((G.mem_neighborFinset _ _).mp ey)
      (fun e => out (e ▸ yt)) iy))
theorem block_degree {A B S : Finset V} (sides : Graph189CutSides.CutSides G A B S)
    {a : V} (ha : a ∈ A) : G.degree a+1 ≤ (block G A a).card + S.card := by
  classical
  have sub : G.neighborFinset a ⊆ (A ∩ G.neighborFinset a) ∪ S := by
    intro v hv
    rcases sides.cover v with h | h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨h,hv⟩)
    · exact (sides.no_cross a ha v h ((G.mem_neighborFinset _ _).mp hv)).elim
    · exact mem_union_right _ h
  have old := (card_le_card sub).trans (card_union_le (A ∩ G.neighborFinset a) S)
  rw [G.card_neighborFinset_eq_degree] at old
  have non : a ∉ A ∩ G.neighborFinset a :=
    fun h => G.loopless.irrefl a ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).2)
  unfold block
  rw [card_insert_of_notMem non]
  omega
theorem mixed_cut_pair [Nontrivial V] {A B S : Finset V}
    (sides : Graph189CutSides.CutSides G A B S) (hc : G.Connected)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    (cap : EvenBound G) {a b z : V}
    (ha : a ∈ A) (hb : b ∈ B) (az : G.Adj a z) (bz : G.Adj b z)
    (ah : G.secondSmallestDegree ≤ G.degree a)
    (highB : ∀ y ∈ B, G.secondSmallestDegree ≤ G.degree y) :
    B.card + ((G.neighborFinset a ∩ G.neighborFinset b).card-1)*
        (G.secondSmallestDegree+1-S.card) ≤
      (S.card+1)*G.secondSmallestDegree + (G.neighborFinset a ∩ G.neighborFinset b).card *
        (G.maxDegree-G.secondSmallestDegree+S.card-1) := by
  classical
  let k := G.secondSmallestDegree
  let e := G.maxDegree-k
  let R := G.neighborFinset a ∩ G.neighborFinset b
  let W := block G B b
  let C := block G A a
  let E (i : V) := B.filter fun y => G.dist i y = if G.Adj a i then 2 else 1
  have cap' (v : V) : G.distEven v ≤ k+1 := by simpa only [k,Nat.add_comm 1] using cap v
  have rout : R ⊆ S := by
    intro i hi
    obtain ⟨ai,bi⟩ := mem_inter.mp hi
    rcases sides.cover i with h | h | h
    · exact (sides.no_cross i h b hb ((G.mem_neighborFinset _ _).mp bi).symm).elim
    · exact (sides.no_cross a ha i h ((G.mem_neighborFinset _ _).mp ai)).elim
    · exact h
  have active : R.Nonempty := ⟨z,mem_inter.mpr
    ⟨(G.mem_neighborFinset _ _).mpr az,(G.mem_neighborFinset _ _).mpr bz⟩⟩
  have bcover : B ⊆ positiveEven G a ∪ S.biUnion E := by
    intro y hy
    have ne : a ≠ y := fun eq => Finset.disjoint_left.mp sides.apart (eq ▸ ha) hy
    by_cases even : Even (G.dist a y)
    · exact mem_union_left _ (mem_erase.mpr ⟨ne.symm,mem_filter.mpr ⟨mem_univ _,even⟩⟩)
    have diam := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u := a) (v := y)).trans
      (diameter_le_five hc cap)
    have nofive : G.dist a y ≠ 5 := by
      intro d
      rcases five_endpoints hc cap' a y d with h | h
      · exact (not_lt_of_ge ah) h
      · exact (not_lt_of_ge (highB y hy)) h
    have noone : G.dist a y ≠ 1 := fun h => sides.no_cross a ha y hy (dist_eq_one_iff_adj.mp h)
    have d3 : G.dist a y = 3 := by rw [Nat.even_iff] at even; omega
    obtain ⟨p,hp⟩ := (hc a y).exists_walk_length_eq_dist
    obtain ⟨i,hi,hmem⟩ := sides.meets ha hy p
    have dlen := congrArg SimpleGraph.Walk.length (Walk.take_spec p hmem)
    rw [Walk.length_append] at dlen
    have d₁ := G.dist_le (p.takeUntil i hmem)
    have d₂ := G.dist_le (p.dropUntil i hmem)
    have d₃ := hc.dist_triangle (u := a) (v := i) (w := y)
    have ai0 : G.dist a i ≠ 0 := by
      intro hh
      exact Finset.disjoint_left.mp sides.left_cut ((hc.dist_eq_zero_iff.mp hh) ▸ ha) hi
    have iy0 : G.dist i y ≠ 0 := by
      intro hh
      exact Finset.disjoint_left.mp sides.right_cut hy ((hc.dist_eq_zero_iff.mp hh) ▸ hi)
    apply mem_union_right
    apply mem_biUnion.mpr
    refine ⟨i,hi,mem_filter.mpr ⟨hy,?_⟩⟩
    by_cases h : G.Adj a i
    · rw [if_pos h]
      have ai := dist_eq_one_iff_adj.mpr h
      omega
    · rw [if_neg h]
      have no : G.dist a i ≠ 1 := fun hh => h (dist_eq_one_iff_adj.mp hh)
      omega
  have row (i : V) (hi : i ∈ S) : (E i).card ≤ k := by
    by_cases ai : G.Adj a i
    · apply (card_le_card (t := positiveEven G i) ?_).trans (quota (cap' i))
      intro y hy
      have d := (mem_filter.mp hy).2
      rw [if_pos ai] at d
      exact two_mem d
    · obtain ⟨u,hu,ui⟩ := (sides.contacts_of_minimum smaller hi).1
      apply (card_le_card (t := positiveEven G u) ?_).trans (quota (cap' u))
      intro y hy
      obtain ⟨hyB,d⟩ := mem_filter.mp hy
      rw [if_neg ai] at d
      exact two_mem (two ui (dist_eq_one_iff_adj.mp d)
        (fun eq => Finset.disjoint_left.mp sides.apart (eq ▸ hu) hyB)
        (sides.no_cross u hu y hyB))
  have cwsize := block_degree sides ha
  change G.degree a+1 ≤ C.card+S.card at cwsize
  have Kdeg : k ≤ G.maxDegree := ah.trans (G.degree_le_maxDegree a)
  have sign : 0 < S.card := card_pos.mpr (active.mono rout)
  have marked (i : V) (hi : i ∈ R) : (E i ∪ W).card ≤ k+(e+S.card-1) := by
    obtain ⟨ai',bi'⟩ := mem_inter.mp hi
    have ai := (G.mem_neighborFinset _ _).mp ai'
    have bi := (G.mem_neighborFinset _ _).mp bi'
    have hiS := rout hi
    have wnear := block_near (G := G) bi.symm (T := B)
      (fun hy => Finset.disjoint_left.mp sides.right_cut hy hiS)
    have cnear := block_near (G := G) ai.symm (T := A)
      (fun hy => Finset.disjoint_left.mp sides.left_cut hy hiS)
    have ewB : E i ∪ W ⊆ B := by
      intro v hv
      exact (mem_union.mp hv).elim (fun h => (mem_filter.mp h).1) (fun h => block_subset (G := G) hb h)
    have dis : Disjoint (E i ∪ W) C := sides.apart.symm.mono ewB (block_subset ha)
    have all : (E i ∪ W) ∪ C ⊆ G.neighborFinset i ∪ positiveEven G i := by
      intro v hv
      rcases mem_union.mp hv with h | h
      · rcases mem_union.mp h with h | h
        · have d := (mem_filter.mp h).2
          rw [if_pos ai] at d
          exact mem_union_right _ (two_mem d)
        · exact wnear h
      · exact cnear h
    have upper := (card_le_card all).trans (card_union_le (G.neighborFinset i) (positiveEven G i))
    rw [card_union_of_disjoint dis,G.card_neighborFinset_eq_degree] at upper
    have deg := G.degree_le_maxDegree i
    have ev := quota (cap' i)
    change (E i ∪ W).card ≤ k+(G.maxDegree-k+S.card-1)
    omega
  have trim := trim_common_rows B (positiveEven G a) W S R E k (e+S.card-1)
    rout active bcover (quota (cap' a)) (fun i hi _ => row i hi) marked
  have wb := block_degree sides.swap hb
  change G.degree b+1 ≤ W.card+S.card at wb
  have bh := highB b hb
  change k ≤ G.degree b at bh
  have product := Nat.mul_le_mul_left (R.card-1) (show k+1-S.card ≤ W.card by omega)
  change B.card+(R.card-1)*(k+1-S.card) ≤ (S.card+1)*k+R.card*(e+S.card-1)
  omega
end Graph189MixedDebit
end

section
namespace Graph189CutSides
namespace CutSides
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {A B S : Finset V}
theorem low_cut_three_bounds (sides : CutSides G A B S) (hc : G.Connected)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    (cap : EvenBound G)
    {z : V} (hz : z ∈ S) (low : G.degree z < G.secondSmallestDegree) :
    ∃ a ∈ A, ∃ b ∈ B, G.Adj a z ∧ G.Adj b z ∧ ∃ r : ℕ,
      r = (G.neighborFinset a ∩ G.neighborFinset b).card ∧ 1 ≤ r ∧ r ≤ S.card ∧
      G.secondSmallestDegree - G.degree z + 1 ≤ r ∧
      Fintype.card V + G.secondSmallestDegree * (G.secondSmallestDegree - G.degree z) ≤
        2 * G.secondSmallestDegree + (G.secondSmallestDegree + 1)*r ∧
      Fintype.card V + (r-1)*(G.secondSmallestDegree+1-S.card) ≤
        (S.card+1)*G.secondSmallestDegree+A.card+S.card+
        r*(G.maxDegree-G.secondSmallestDegree+S.card-1) := by
  obtain ⟨a,ha,b,hb,az,bz,r,eq,hr,hs,deficit,debit⟩ :=
    sides.low_cut_deficit hc smaller cap hz low
  have ah := (degree_pair (G := G) a z az.ne).resolve_right (not_le.mpr low)
  have highB (y : V) (hy : y ∈ B) : G.secondSmallestDegree ≤ G.degree y :=
    (degree_pair (G := G) y z (fun e => disjoint_left.mp sides.right_cut (e ▸ hy) hz)).resolve_right
      (not_le.mpr low)
  have mixed := Graph189MixedDebit.mixed_cut_pair sides hc smaller cap ha hb az bz ah highB
  rw [← eq] at mixed
  have order := (sides.low_cut_product hc smaller cap hz low).1
  exact ⟨a,ha,b,hb,az,bz,r,eq,hr,hs,deficit,debit,by omega⟩
end CutSides
end Graph189CutSides
end

section
namespace Graph189EffectiveDeficit
open SimpleGraph Finset Graph189CutSides
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
def carriesLow : Prop :=
  ∃ A B S : Finset V, ∃ z : V, CutSides G A B S ∧ S.card=G.vertexConnectivity ∧
    z∈S ∧ G.degree z < G.secondSmallestDegree
noncomputable def effectiveDeficit : ℕ := by
  classical
  exact if carriesLow G then G.secondSmallestDegree-G.minDegree else 0
variable {G}
theorem low_witnesses (hc : G.Connected) (cap : EvenBound G)
    (hs : 5 ≤ G.vertexConnectivity) (hk : 3*G.vertexConnectivity < G.secondSmallestDegree) :
    let k : ℤ := G.secondSmallestDegree
    let n : ℤ := Fintype.card V
    let s : ℤ := G.vertexConnectivity
    let e : ℤ := (G.maxDegree-G.secondSmallestDegree : ℕ)
    let d : ℤ := effectiveDeficit G
    0 < d → ∃ r x y : ℤ, r ≤ s ∧ d ≤ r-1 ∧ 0 ≤ x ∧ x ≤ y ∧ x+y=n-s ∧
      x*(y-k) ≤ s*k*k ∧ k*d≤2*k+(k+1)*r-n ∧
      (r-1)*(k-s+1)≤(s+1)*k-n+x+s+r*(e+s-1) := by
  classical
  dsimp only
  intro hpos
  by_cases has : carriesLow G
  · have hchoice : effectiveDeficit G=G.secondSmallestDegree-G.minDegree := by simp [effectiveDeficit,has]
    obtain ⟨A,B,S,z,sides,sz,hz,low⟩ := has
    have zmin : G.degree z=G.minDegree := by
      obtain ⟨u,hu⟩ := G.exists_minimal_degree_vertex
      by_cases eu : u=z
      · subst u
        exact hu.symm
      · have h' := (degree_pair (G:=G) u z eu).resolve_right (not_le.mpr low)
        have hm := G.minDegree_le_degree z
        omega
    have defeq : effectiveDeficit G=G.secondSmallestDegree-G.degree z := by
      simpa only [zmin] using hchoice
    rw [defeq]
    have smaller (T : Finset V) (ht : T.card < S.card) :
        (G.induce {v : V | v∉T}).Connected :=
      connected_after_smaller_deletion T (by omega)
    let k := G.secondSmallestDegree
    let n := Fintype.card V
    let s := G.vertexConnectivity
    let e := G.maxDegree-k
    let d := k-G.degree z
    have oriented {U W : Finset V} (cuts : CutSides G U W S) (small : U.card ≤ W.card) :
        ∃ r x y : ℤ, r≤(s:ℤ) ∧ (d:ℤ) ≤ r-1 ∧ 0 ≤ x ∧ x ≤ y ∧ x+y=(n:ℤ)-s ∧
          x*(y-k)≤(s:ℤ)*k*k ∧ (k:ℤ)*d≤2*(k:ℤ)+(k+1:ℤ)*r-n ∧
          (r-1)*((k:ℤ)-s+1)≤(s+1:ℤ)*k-n+x+s+r*((e:ℤ)+s-1) := by
      obtain ⟨_,_,_,_,_,_,r,_,rpos,rmax,dfloor,debit,mixed⟩ :=
        cuts.low_cut_three_bounds hc smaller cap hz low
      obtain ⟨total,cross⟩ := cuts.low_cut_product hc smaller cap hz low
      rw [sz] at rmax total cross mixed
      change n=s+U.card+W.card at total
      change U.card*W.card ≤ U.card*k+s*(k*k) at cross
      change n+k*d≤2*k+(k+1)*r at debit
      change n+(r-1)*(k+1-s)≤(s+1)*k+U.card+s+r*(e+s-1) at mixed
      change d+1 ≤ r at dfloor
      have totalZ : (n:ℤ)=s+U.card+W.card := by exact_mod_cast total
      have crossZ : (U.card:ℤ)*W.card≤(U.card:ℤ)*k+(s:ℤ)*(k*k) := by exact_mod_cast cross
      have debitZ : (n:ℤ)+(k:ℤ)*d≤2*(k:ℤ)+(k+1:ℤ)*r := by exact_mod_cast debit
      have mixedZ : (n:ℤ)+((r-1:ℕ):ℤ)*((k+1-s:ℕ):ℤ)≤
          (s+1:ℤ)*k+U.card+s+(r:ℤ)*((e+s-1:ℕ):ℤ) := by exact_mod_cast mixed
      have hsk : s ≤ k+1 := by change G.vertexConnectivity ≤ G.secondSmallestDegree+1; omega
      have hes : 1 ≤ e+s := by change 1 ≤ e+G.vertexConnectivity; omega
      rw [Nat.cast_sub rpos,Nat.cast_sub hsk,Nat.cast_sub hes] at mixedZ
      push_cast at mixedZ
      refine ⟨r,U.card,W.card,by exact_mod_cast rmax,?_,by positivity,by exact_mod_cast small,
        by omega,by nlinarith only [crossZ],by linarith only [debitZ],by nlinarith only [mixedZ]⟩
      have hdZ : (d:ℤ)+1 ≤ r := by exact_mod_cast dfloor
      omega
    rcases le_total A.card B.card with ha|hb
    · exact oriented sides ha
    · exact oriented sides.swap hb
  · simp [effectiveDeficit,has] at hpos
end Graph189EffectiveDeficit
end

section
namespace Graph189TerminalGraph
open SimpleGraph Finset Graph189SmallWindowCover Graph189FiniteDomain
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem terminal_band (hc : G.Connected)
    (hcap : MaxEvenBound G)
    (hn : ¬Traceable G)
    (hsN : 5 ≤ G.vertexConnectivity) (hk26N : 26 ≤ G.secondSmallestDegree)
    (hkN : 3*G.vertexConnectivity < G.secondSmallestDegree) :
    let s : ℤ := G.vertexConnectivity
    let k : ℤ := G.secondSmallestDegree
    let n : ℤ := Fintype.card V
    let d : ℤ := Graph189EffectiveDeficit.effectiveDeficit G
    (s+1)*(k-s+2)-1 ≤ n →
    (6*(s-1) < k → 2*n<(2*s+3)*k+4*s+4) →
    (6*(s-1) < k → (s-2)*(n-2*s-3)<((s+1)*(s-2)+3)*k) →
    (3*s<2*(k-d-1) → 2*s ≤ k-2*d-2 → 4*n < k*(k-1) →
      (s+2)*(k-d-s+1)-1 ≤ n) →
    s≤8 ∧ valid (band s k)=true ∧ (band s k).low ≤ n := by
  classical
  intro s k n d hbase hhalf hthree hlift
  have hs5 : (5:ℤ) ≤ s := by dsimp only [s]; exact_mod_cast hsN
  have hk26 : (26:ℤ) ≤ k := by dsimp only [k]; exact_mod_cast hk26N
  have hk : 3*s < k := by dsimp only [s,k]; exact_mod_cast hkN
  have m₁ := mul_nonneg (show 0 ≤ s-3 by omega) (sub_nonneg.mpr hk.le)
  have m₂ := mul_nonneg (show 0 ≤ s by omega) (sub_nonneg.mpr hs5)
  have large : 4*k+2 ≤ n := by nlinarith only [hbase,m₁,m₂,hs5]
  have har : 4*G.secondSmallestDegree+2 ≤ Fintype.card V := by
    dsimp only [k,n] at large
    exact_mod_cast large
  have room : G.vertexConnectivity < Fintype.card V-1 := by omega
  have cap (v : V) : G.distEven v≤1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans hcap
  obtain ⟨he,hem,ho,hwl,hwh⟩ := Graph189ActualScalarWidth.bounds hc hcap hn har
  have hside := Graph189GraphPopulation.actual_order_upper hc cap hsN hkN room
  have hlow := Graph189EffectiveDeficit.low_witnesses hc cap hsN hkN
  have hd : 0 ≤ d := by dsimp [d]; positivity
  exact Graph189ScalarConclusion.terminal_band hs5 hk26 hk he hem ho hwl hwh hbase hside
    hhalf hthree hd hlow hlift
theorem exists_valid_band (hc : G.Connected)
    (hcap : MaxEvenBound G)
    (hn : ¬Traceable G)
    (hsN : 5 ≤ G.vertexConnectivity) (hk26N : 26 ≤ G.secondSmallestDegree)
    (hkN : 3*G.vertexConnectivity < G.secondSmallestDegree) :
    let s : ℤ := G.vertexConnectivity
    let k : ℤ := G.secondSmallestDegree
    let n : ℤ := Fintype.card V
    let d : ℤ := Graph189EffectiveDeficit.effectiveDeficit G
    (s+1)*(k-s+2)-1 ≤ n →
    (3*s<2*(k-d-1) → 2*s ≤ k-2*d-2 → 4*n < k*(k-1) →
      (s+2)*(k-d-s+1)-1 ≤ n) →
    ∃ r : Band, r.s=s ∧ r.k=k ∧ r.low ≤ n ∧ valid r=true := by
  classical
  intro s k n d hbase hlift
  by_cases bad : 6*(s-1) < k ∧ ((2*s+3)*k+4*s+4≤2*n ∨
      ((s+1)*(s-2)+3)*k≤(s-2)*(n-2*s-3))
  · exact ⟨Graph189SyntheticBand.row s k n,rfl,rfl,le_rfl,
      Graph189SyntheticBand.high_order (by dsimp only [s]; exact_mod_cast hsN) bad.1 bad.2⟩
  · have half (small : 6*(s-1) < k) : 2*n<(2*s+3)*k+4*s+4 := by
      apply lt_of_not_ge
      exact fun h => bad ⟨small,Or.inl h⟩
    have three (small : 6*(s-1) < k) : (s-2)*(n-2*s-3)<((s+1)*(s-2)+3)*k := by
      apply lt_of_not_ge
      exact fun h => bad ⟨small,Or.inr h⟩
    obtain ⟨_,v,l⟩ := terminal_band hc hcap hn hsN hk26N hkN hbase half three hlift
    exact ⟨band s k,rfl,rfl,l,v⟩
end Graph189TerminalGraph
end

section
namespace Graph189StructuralConclusion
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem traceable_of_structural_lower_bounds (hc : G.Connected)
    (cap : MaxEvenBound G)
    (deletion : ∀ z : V, (G.induce {v : V | v ≠ z}).Connected)
    (hs : 5 ≤ G.vertexConnectivity) (hk : 26 ≤ G.secondSmallestDegree)
    (ratio : 3*G.vertexConnectivity < G.secondSmallestDegree) :
    let s : ℤ := G.vertexConnectivity
    let k : ℤ := G.secondSmallestDegree
    let n : ℤ := Fintype.card V
    let d : ℤ := Graph189EffectiveDeficit.effectiveDeficit G
    (s+1)*(k-s+2)-1 ≤ n →
    (3*s<2*(k-d-1) → 2*s ≤ k-2*d-2 → 4*n < k*(k-1) →
      (s+2)*(k-d-s+1)-1 ≤ n) →
    Traceable G := by
  intro s k n d baseline lift
  by_contra bad
  obtain ⟨r,rs,rk,order,valid⟩ :=
    Graph189TerminalGraph.exists_valid_band hc cap bad hs hk ratio baseline lift
  have point (v : V) : G.distEven v≤1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  exact Graph189ExcludeValid.impossible hc point deletion valid rs rk order
end Graph189StructuralConclusion
end

section
namespace Graph189RootedSplice
theorem accumulate (f : Nat→Nat) (a t step : Nat)
    (rise : ∀ i, a ≤ i → i < a+t → f i+step ≤ f (i+1)) :
    f a+t*step ≤ f (a+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have past := ih (fun i lo hi => rise i lo (by omega))
    have last := rise (a+t) (by omega) (by omega)
    rw [Nat.succ_mul]
    change _ ≤ f (a+t+1)
    omega
theorem two_tight_gaps {d m : Nat} (f : Nat → Nat) (positive : 1 ≤ m)
    (lengths : ∀ i : Fin (d+1), m ≤ f (i.val+1)-f i.val-1)
    (ending : f (d+1)≤(d+1)*m+2*d) :
    ∃ i j : Fin (d+1), i < j ∧ f (i.val+1)-f i.val-1=m ∧ f (j.val+1)-f j.val-1=m := by
  let gap (i : Fin (d+1)) := f (i.val+1)-f i.val-1
  have strict (i : Nat) (hi : i < d+1) (more : gap ⟨i,hi⟩≠m) :
      f i+(m+2) ≤ f (i+1) := by
    have low := lengths ⟨i,hi⟩
    change m ≤ f (i+1)-f i-1 at low
    change f (i+1)-f i-1≠m at more
    omega
  have expand : (d+1)*(m+2)=(d+1)*m+2*d+2 := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_two,Nat.two_mul]
    omega
  have first : ∃ i : Fin (d+1), gap i=m := by
    apply Classical.byContradiction
    intro noFirst
    have all (i : Fin (d+1)) : gap i ≠ m := fun eq => noFirst ⟨i,eq⟩
    have bound := accumulate f 0 (d+1) (m+2) (fun i _ hi => strict i (by omega) (all _))
    simp only [Nat.zero_add] at bound
    omega
  obtain ⟨i,hi⟩ := first
  have other : ∃ j : Fin (d+1), j≠i ∧ gap j=m := by
    apply Classical.byContradiction
    intro none
    have away (j : Nat) (hj : j < d+1) (ji : j≠i.val) : gap ⟨j,hj⟩≠m := by
      intro eq
      exact none ⟨⟨j,hj⟩,fun same => ji (congrArg Fin.val same),eq⟩
    have left := accumulate f 0 i.val (m+2)
      (fun j _ hj => strict j (by omega) (away j (by omega) (by omega)))
    simp only [Nat.zero_add] at left
    have mid : f i.val+(m+1) ≤ f (i.val+1) := by
      have low := lengths i
      omega
    have right := accumulate f (i.val+1) (d-i.val) (m+2)
      (fun j lo hj => strict j (by omega) (away j (by omega) (by omega)))
    have endEq : i.val+1+(d-i.val)=d+1 := by omega
    rw [endEq] at right
    have sumEq : i.val*(m+2)+(d-i.val)*(m+2)=d*(m+2) := by
      rw [← Nat.add_mul,show i.val+(d-i.val)=d by omega]
    have lastEq : d*(m+2)+(m+1)=(d+1)*m+2*d+1 := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_two,Nat.two_mul]
      omega
    omega
  obtain ⟨j,ji,hj⟩ := other
  by_cases less : j < i
  · exact ⟨j,i,less,hj,hi⟩
  · have diff : j.val≠i.val := fun eq => ji (Fin.ext eq)
    exact ⟨i,j,by change i.val < j.val; change ¬j.val < i.val at less; omega,hi,hj⟩
end Graph189RootedSplice
end
