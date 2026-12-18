import Conjectures.BenGreen.AffineZeroOneThree.A013Rates

namespace Affine013.Cert

private def ct100xxyyrrllr : Tree :=
  (.bis 1 2 (single5 y2le y2lk y2ln y2lj y2li) (single5 y2le y2ln 0 y2lj y2li))

theorem ct100xxyyrrllrProof : Seen true ((((((rootSlice true false false .xxyy).sub 0 3).sub 0 2).sub 3 1).sub 3 2).sub 1 4) := by
  refine ⟨ct100xxyyrrllr, ?_⟩
  decide +kernel

private def ct100xxyyrrlr : Tree :=
  (.bis 1 4 (.bis 1 2 (.bis 1 3 (single5 y2le 0 y2ll y2lm y2lk) (single5 y2le y2lm y2ll y2lf y2lk)) (single5 y2le y2ll y2lj y2lf y2lk)) (single5 y2le y2lk y2lj y2lf y2li))

theorem ct100xxyyrrlrProof : Seen true (((((rootSlice true false false .xxyy).sub 0 3).sub 0 2).sub 3 1).sub 2 3) := by
  refine ⟨ct100xxyyrrlr, ?_⟩
  decide +kernel

private def ct100xxyyrrr : Tree :=
  (.bis 2 3 (.bis 1 2 (single5 y2le y2lf y2lj y2lg y2li) (single5 y2le y2lj 0 y2lg y2li)) (single5 y2le y2lf y2lg y2lh y2li))

theorem ct100xxyyrrrProof : Seen true ((((rootSlice true false false .xxyy).sub 0 3).sub 0 2).sub 1 3) := by
  refine ⟨ct100xxyyrrr, ?_⟩
  decide +kernel

private def ct100xyxy : Tree :=
  (.bis 0 3 (.bis 0 4 (.bis 1 2 (.bis 1 3 (single5 0 0 y2m8 y2lw y2ly) (single5 0 y2lw y2m8 y2lv y2ly)) (single5 0 y2m8 y2m7 y2lv y2ly)) (.bis 1 2 (.bis 1 3 (.bis 1 4 (single5 y2ly 0 y2m8 y2lw y2lk) (single5 y2ly y2lk y2m8 y2lw y2li)) (single5 y2ly y2lw y2m8 y2lv y2li)) (single5 y2ly y2m8 y2m7 y2lv y2li))) (.bis 1 3 (.bis 1 2 (.bis 0 1 (single5 y2lv y2lw y2m8 y2lf y2li) (.bis 1 4 (.bis 1 3 (single5 y2lw 0 y2m8 y2lm y2lk) (single5 y2lw y2lm y2m8 y2lf y2lk)) (single5 y2lw y2lk y2m8 y2lf y2li))) (single5 y2lv y2m8 y2m7 y2lf y2li)) (single5 y2lv y2lf y2m7 y2lh y2li)))

theorem ct100xyxyProof : Seen true (rootSlice true false false .xyxy) := by
  refine ⟨ct100xyxy, ?_⟩
  decide +kernel

private def ct100xyyx : Tree :=
  (.bis 0 4 (.bis 1 2 (single5 0 0 y2m8 y2m9 y2ly) (single5 0 y2m8 y2m7 y2m9 y2ly)) (.bis 1 2 (.bis 1 4 (single5 y2ly 0 y2m8 y2m9 y2lk) (single5 y2ly y2lk y2m8 y2m9 y2li)) (single5 y2ly y2m8 y2m7 y2m9 y2li)))

theorem ct100xyyxProof : Seen true (rootSlice true false false .xyyx) := by
  refine ⟨ct100xyyx, ?_⟩
  decide +kernel

private def ct100yxxy : Tree :=
  (.bis 0 3 (.bis 0 4 (single5 0 y2mb y2m7 y2lv y2ly) (.bis 1 4 (single5 y2ly y2mb y2m7 y2lv y2ma) (single5 y2ly y2ma y2m7 y2lv y2li))) (.bis 1 4 (single5 y2lv y2mb y2m7 y2lh y2ma) (single5 y2lv y2ma y2m7 y2lh y2li)))

theorem ct100yxxyProof : Seen true (rootSlice true false false .yxxy) := by
  refine ⟨ct100yxxy, ?_⟩
  decide +kernel

private def ct100yxyx : Tree :=
  (.bis 0 4 (single5 0 y2mb y2m7 y2m9 y2ly) (.bis 1 4 (single5 y2ly y2mb y2m7 y2m9 y2ma) (single5 y2ly y2ma y2m7 y2m9 y2li)))

theorem ct100yxyxProof : Seen true (rootSlice true false false .yxyx) := by
  refine ⟨ct100yxyx, ?_⟩
  decide +kernel

private def ct100yyxx : Tree :=
  (.bis 0 4 (single5 0 y2mb y2md y2m9 y2ly) (.bis 2 4 (single5 y2ly y2mb y2md y2m9 y2mc) (.bis 1 4 (single5 y2ly y2mb y2mc y2m9 y2ma) (single5 y2ly y2ma y2mc y2m9 y2li))))

theorem ct100yyxxProof : Seen true (rootSlice true false false .yyxx) := by
  refine ⟨ct100yyxx, ?_⟩
  decide +kernel

end Affine013.Cert
