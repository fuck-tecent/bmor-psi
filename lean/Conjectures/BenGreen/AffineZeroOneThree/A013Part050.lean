import Conjectures.BenGreen.AffineZeroOneThree.A013Rates

namespace Affine013.Cert

private def ct110xyxylllllll : Tree :=
  (.bis 0 3 (.bis 1 2 (.bis 1 3 (single5 0 0 y2m6 y2mn y2mj) (single5 0 y2mn y2m6 y2ml y2mj)) (single5 0 y2m6 y2m4 y2ml y2mj)) (.bis 1 2 (.bis 0 1 (.bis 0 3 (single5 y2ml y2mn y2m6 y2mk y2mj) (.bis 2 3 (single5 y2mk y2mn y2m6 y2n4 y2mj) (.bis 1 3 (single5 y2mk y2mn y2n4 y2mm y2mj) (single5 y2mk y2mm y2n4 y2me y2mj)))) (.bis 2 3 (single5 y2mn 0 y2m6 y2n4 y2mj) (.bis 0 3 (single5 y2mn 0 y2n4 y2mm y2mj) (single5 y2mm 0 y2n4 y2me y2mj)))) (.bis 2 3 (single5 y2ml y2m6 y2m4 y2n0 y2mj) (.bis 0 3 (single5 y2ml y2m6 y2n0 y2mk y2mj) (.bis 1 3 (single5 y2mk y2m6 y2n0 y2n4 y2mj) (.bis 2 3 (single5 y2mk y2n4 y2n0 y2mz y2mj) (single5 y2mk y2n4 y2mz y2me y2mj)))))))

theorem ct110xyxylllllllProof : Seen true ((((((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0).sub 3 1).sub 2 1).sub 2 0).sub 4 1) := by
  refine ⟨ct110xyxylllllll, ?_⟩
  decide +kernel

private def ct110xyxyllllllr : Tree :=
  (.bis 0 3 (single5 0 y2mj y2m4 y2ml y2mi) (.bis 2 3 (single5 y2ml y2mj y2m4 y2n0 y2mi) (.bis 0 3 (single5 y2ml y2mj y2n0 y2mk y2mi) (.bis 2 3 (single5 y2mk y2mj y2n0 y2mz y2mi) (single5 y2mk y2mj y2mz y2me y2mi)))))

theorem ct110xyxyllllllrProof : Seen true ((((((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0).sub 3 1).sub 2 1).sub 2 0).sub 1 4) := by
  refine ⟨ct110xyxyllllllr, ?_⟩
  decide +kernel

private def ct110xyxylllllrllll : Tree :=
  (.bis 0 2 (.bis 2 4 (single5 y2m4 y2m6 y2m3 y2n0 y2n5) (.bis 3 4 (single5 y2m4 y2m6 y2n5 y2n0 y2n2) (.bis 0 4 (single5 y2m4 y2m6 y2n5 y2n2 y2n3) (single5 y2n3 y2m6 y2n5 y2n2 y2my)))) (.bis 0 4 (.bis 2 3 (.bis 1 2 (single5 y2m3 y2m6 y2m5 y2n1 y2n5) (single5 y2m3 y2m5 y2le y2n1 y2n5)) (single5 y2m3 y2m6 y2n1 y2n0 y2n5)) (.bis 3 4 (.bis 2 3 (.bis 1 2 (single5 y2n5 y2m6 y2m5 y2n1 y2n2) (single5 y2n5 y2m5 y2le y2n1 y2n2)) (single5 y2n5 y2m6 y2n1 y2n0 y2n2)) (.bis 1 2 (single5 y2n5 y2m6 y2m5 y2n2 y2my) (single5 y2n5 y2m5 y2le y2n2 y2my)))))

theorem ct110xyxylllllrllllProof : Seen true (((((((((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0).sub 3 1).sub 2 1).sub 0 2).sub 4 2).sub 4 1).sub 1 0).sub 3 0) := by
  refine ⟨ct110xyxylllllrllll, ?_⟩
  decide +kernel

private def ct110xyxylllllrlllr : Tree :=
  (.bis 0 4 (.bis 1 3 (.bis 0 2 (single5 y2n0 y2m6 y2n1 y2n4 y2n2) (.bis 1 2 (single5 y2n1 y2m6 y2m5 y2n4 y2n2) (single5 y2n1 y2m5 y2le y2n4 y2n2))) (.bis 0 2 (.bis 0 3 (single5 y2n0 y2n4 y2n1 y2mz y2n2) (single5 y2mz y2n4 y2n1 y2me y2n2)) (single5 y2n1 y2n4 y2le y2me y2n2))) (.bis 1 3 (.bis 1 2 (single5 y2n2 y2m6 y2m5 y2n4 y2my) (single5 y2n2 y2m5 y2le y2n4 y2my)) (single5 y2n2 y2n4 y2le y2me y2my)))

theorem ct110xyxylllllrlllrProof : Seen true (((((((((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0).sub 3 1).sub 2 1).sub 0 2).sub 4 2).sub 4 1).sub 1 0).sub 0 3) := by
  refine ⟨ct110xyxylllllrlllr, ?_⟩
  decide +kernel

private def ct110xyxylllllrllr : Tree :=
  (.bis 0 3 (.bis 0 2 (single5 y2m6 0 y2m5 y2n4 y2my) (single5 y2m5 0 y2le y2n4 y2my)) (single5 y2n4 0 y2le y2me y2my))

theorem ct110xyxylllllrllrProof : Seen true ((((((((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0).sub 3 1).sub 2 1).sub 0 2).sub 4 2).sub 4 1).sub 0 1) := by
  refine ⟨ct110xyxylllllrllr, ?_⟩
  decide +kernel

private def ct110xyxylllllrlrl : Tree :=
  (.bis 0 2 (.bis 1 2 (.bis 1 3 (.bis 0 1 (single5 y2m4 y2n3 y2n5 y2n2 y2mw) (single5 y2n3 y2my y2n5 y2n2 y2mw)) (single5 y2m4 y2n2 y2n5 y2n0 y2mw)) (single5 y2m4 y2n5 y2m3 y2n0 y2mw)) (.bis 0 1 (.bis 2 4 (.bis 2 3 (single5 y2m3 y2n5 y2le y2n1 y2mx) (single5 y2m3 y2n5 y2n1 y2n0 y2mx)) (single5 y2m3 y2n5 y2mx y2n0 y2mw)) (.bis 1 3 (.bis 2 4 (single5 y2n5 y2my y2le y2n2 y2mx) (single5 y2n5 y2my y2mx y2n2 y2mw)) (.bis 2 4 (.bis 2 3 (single5 y2n5 y2n2 y2le y2n1 y2mx) (single5 y2n5 y2n2 y2n1 y2n0 y2mx)) (single5 y2n5 y2n2 y2mx y2n0 y2mw)))))

theorem ct110xyxylllllrlrlProof : Seen true ((((((((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0).sub 3 1).sub 2 1).sub 0 2).sub 4 2).sub 1 4).sub 3 0) := by
  refine ⟨ct110xyxylllllrlrl, ?_⟩
  decide +kernel

private def ct110xyxylllllrlrr : Tree :=
  (.bis 0 1 (.bis 2 4 (.bis 0 2 (.bis 0 3 (single5 y2n0 y2n2 y2n1 y2mz y2mx) (single5 y2mz y2n2 y2n1 y2me y2mx)) (single5 y2n1 y2n2 y2le y2me y2mx)) (.bis 0 3 (single5 y2n0 y2n2 y2mx y2mz y2mw) (single5 y2mz y2n2 y2mx y2me y2mw))) (.bis 2 4 (single5 y2n2 y2my y2le y2me y2mx) (single5 y2n2 y2my y2mx y2me y2mw)))

theorem ct110xyxylllllrlrrProof : Seen true ((((((((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0).sub 3 1).sub 2 1).sub 0 2).sub 4 2).sub 1 4).sub 0 3) := by
  refine ⟨ct110xyxylllllrlrr, ?_⟩
  decide +kernel

private def ct110xyxylllllrrl : Tree :=
  (.bis 1 2 (.bis 0 1 (.bis 0 3 (.bis 2 3 (.bis 0 2 (single5 y2m4 y2m6 y2n3 y2n2 y2mj) (single5 y2n3 y2m6 y2my y2n2 y2mj)) (single5 y2m4 y2m6 y2n2 y2n0 y2mj)) (.bis 0 2 (.bis 1 3 (single5 y2n0 y2m6 y2n2 y2n4 y2mj) (.bis 0 3 (single5 y2n0 y2n4 y2n2 y2mz y2mj) (single5 y2mz y2n4 y2n2 y2me y2mj))) (.bis 1 3 (single5 y2n2 y2m6 y2my y2n4 y2mj) (single5 y2n2 y2n4 y2my y2me y2mj)))) (.bis 0 3 (single5 y2m6 0 y2my y2n4 y2mj) (single5 y2n4 0 y2my y2me y2mj))) (.bis 0 3 (.bis 1 3 (.bis 0 1 (single5 y2m4 y2n3 y2mw y2n2 y2mj) (single5 y2n3 y2my y2mw y2n2 y2mj)) (single5 y2m4 y2n2 y2mw y2n0 y2mj)) (.bis 0 1 (.bis 0 3 (single5 y2n0 y2n2 y2mw y2mz y2mj) (single5 y2mz y2n2 y2mw y2me y2mj)) (single5 y2n2 y2my y2mw y2me y2mj))))

theorem ct110xyxylllllrrlProof : Seen true (((((((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0).sub 3 1).sub 2 1).sub 0 2).sub 2 4).sub 4 1) := by
  refine ⟨ct110xyxylllllrrl, ?_⟩
  decide +kernel

end Affine013.Cert
