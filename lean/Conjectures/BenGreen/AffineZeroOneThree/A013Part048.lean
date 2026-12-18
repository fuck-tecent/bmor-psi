import Conjectures.BenGreen.AffineZeroOneThree.A013Rates

namespace Affine013.Cert

private def ct100xxyyllr : Tree :=
  (.bis 1 3 (.bis 0 2 (single5 0 0 y2m4 y2lw y2ly) (.bis 0 2 (single5 y2m4 0 y2m3 y2lw y2ly) (.bis 2 4 (single5 y2m3 0 y2le y2lw y2lx) (single5 y2m3 0 y2lx y2lw y2ly)))) (.bis 0 2 (single5 0 y2lw y2m4 y2lv y2ly) (.bis 0 2 (single5 y2m4 y2lw y2m3 y2lv y2ly) (.bis 2 4 (single5 y2m3 y2lw y2le y2lv y2lx) (single5 y2m3 y2lw y2lx y2lv y2ly)))))

theorem ct100xxyyllrProof : Seen true ((((rootSlice true false false .xxyy).sub 3 0).sub 4 0).sub 2 3) := by
  refine ⟨ct100xxyyllr, ?_⟩
  decide +kernel

private def ct100xxyylrll : Tree :=
  (.bis 1 4 (.bis 0 2 (.bis 0 3 (single5 y2ly 0 y2m2 y2lx y2lk) (single5 y2lx 0 y2m2 y2le y2lk)) (.bis 2 4 (single5 y2m2 0 y2m0 y2le y2m1) (single5 y2m2 0 y2m1 y2le y2lk))) (.bis 2 4 (.bis 0 2 (.bis 0 3 (single5 y2ly y2lk y2m2 y2lx y2lz) (single5 y2lx y2lk y2m2 y2le y2lz)) (.bis 1 2 (single5 y2m2 y2lk y2m1 y2le y2lz) (single5 y2m2 y2m1 y2m0 y2le y2lz))) (.bis 0 3 (single5 y2ly y2lk y2lz y2lx y2li) (single5 y2lx y2lk y2lz y2le y2li))))

theorem ct100xxyylrllProof : Seen true (((((rootSlice true false false .xxyy).sub 3 0).sub 0 4).sub 3 2).sub 2 0) := by
  refine ⟨ct100xxyylrll, ?_⟩
  decide +kernel

private def ct100xxyylrlr : Tree :=
  (.bis 1 4 (.bis 2 4 (.bis 1 4 (single5 y2m0 0 0 y2le y2lo) (single5 y2m0 y2lo 0 y2le y2ln)) (.bis 1 2 (.bis 0 4 (single5 y2m0 0 y2lo y2le y2m1) (single5 y2m1 0 y2lo y2le y2lk)) (.bis 0 4 (single5 y2m0 y2lo y2ln y2le y2m1) (single5 y2m1 y2lo y2ln y2le y2lk)))) (.bis 1 2 (.bis 0 4 (.bis 0 1 (single5 y2m0 y2m1 y2ln y2le y2lz) (single5 y2m1 y2lk y2ln y2le y2lz)) (single5 y2lz y2lk y2ln y2le y2li)) (.bis 0 4 (single5 y2m0 y2ln 0 y2le y2lz) (single5 y2lz y2ln 0 y2le y2li))))

theorem ct100xxyylrlrProof : Seen true (((((rootSlice true false false .xxyy).sub 3 0).sub 0 4).sub 3 2).sub 0 2) := by
  refine ⟨ct100xxyylrlr, ?_⟩
  decide +kernel

private def ct100xxyylrr : Tree :=
  (.bis 1 3 (.bis 1 4 (.bis 0 2 (single5 y2ly 0 y2lx y2lw y2lk) (single5 y2lx 0 y2le y2lw y2lk)) (.bis 0 2 (single5 y2ly y2lk y2lx y2lw y2li) (single5 y2lx y2lk y2le y2lw y2li))) (.bis 0 2 (single5 y2ly y2lw y2lx y2lv y2li) (single5 y2lx y2lw y2le y2lv y2li)))

theorem ct100xxyylrrProof : Seen true ((((rootSlice true false false .xxyy).sub 3 0).sub 0 4).sub 2 3) := by
  refine ⟨ct100xxyylrr, ?_⟩
  decide +kernel

private def ct100xxyyrl : Tree :=
  (.bis 1 3 (.bis 0 1 (single5 y2lv y2lw y2le y2lf y2li) (.bis 1 4 (.bis 1 3 (single5 y2lw 0 y2le y2lm y2lk) (single5 y2lw y2lm y2le y2lf y2lk)) (single5 y2lw y2lk y2le y2lf y2li))) (single5 y2lv y2lf y2le y2lh y2li))

theorem ct100xxyyrlProof : Seen true (((rootSlice true false false .xxyy).sub 0 3).sub 2 0) := by
  refine ⟨ct100xxyyrl, ?_⟩
  decide +kernel

private def ct100xxyyrrlllll : Tree :=
  (.bis 2 3 (.bis 1 3 (.bis 1 4 (.bis 2 3 (.bis 1 3 (single5 y2le 0 0 y2lu y2lo) (single5 y2le y2lu 0 y2ls y2lo)) (.bis 2 3 (.bis 1 2 (single5 y2le 0 y2lu y2lt y2lo) (single5 y2le y2lu y2ls y2lt y2lo)) (single5 y2le 0 y2lt y2lr y2lo))) (.bis 2 3 (single5 y2le y2lo 0 y2ls y2ln) (.bis 2 3 (single5 y2le y2lo y2ls y2lt y2ln) (single5 y2le y2lo y2lt y2lr y2ln)))) (.bis 1 2 (.bis 1 3 (.bis 1 2 (single5 y2le y2lr y2lt y2lq y2ln) (single5 y2le y2lt y2ls y2lq y2ln)) (single5 y2le y2lq y2ls y2lp y2ln)) (single5 y2le y2ls 0 y2lp y2ln))) (.bis 1 2 (.bis 1 4 (single5 y2le 0 y2lr y2ll y2lo) (single5 y2le y2lo y2lr y2ll y2ln)) (.bis 1 2 (single5 y2le y2lr y2lq y2ll y2ln) (single5 y2le y2lq y2lp y2ll y2ln))))

theorem ct100xxyyrrlllllProof : Seen true ((((((((rootSlice true false false .xxyy).sub 0 3).sub 0 2).sub 3 1).sub 3 2).sub 4 1).sub 4 2).sub 3 1) := by
  refine ⟨ct100xxyyrrlllll, ?_⟩
  decide +kernel

private def ct100xxyyrrllllr : Tree :=
  (.bis 1 2 (single5 y2le y2ll y2lp y2lj y2ln) (single5 y2le y2lp 0 y2lj y2ln))

theorem ct100xxyyrrllllrProof : Seen true ((((((((rootSlice true false false .xxyy).sub 0 3).sub 0 2).sub 3 1).sub 3 2).sub 4 1).sub 4 2).sub 1 3) := by
  refine ⟨ct100xxyyrrllllr, ?_⟩
  decide +kernel

private def ct100xxyyrrlllr : Tree :=
  (.bis 1 3 (.bis 1 2 (single5 y2le 0 y2lo y2ll y2lk) (single5 y2le y2lo y2ln y2ll y2lk)) (single5 y2le y2ll y2ln y2lj y2lk))

theorem ct100xxyyrrlllrProof : Seen true (((((((rootSlice true false false .xxyy).sub 0 3).sub 0 2).sub 3 1).sub 3 2).sub 4 1).sub 2 4) := by
  refine ⟨ct100xxyyrrlllr, ?_⟩
  decide +kernel

end Affine013.Cert
