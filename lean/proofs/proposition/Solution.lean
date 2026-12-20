import Target
import CQProof

open PetzSW
open scoped BigOperators ComplexOrder

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  dsimp only
  constructor
  · refine ⟨2,2,2,2,classicalPsi,classicalV,by decide,by decide,by decide,by decide,
      classicalPsi_norm,classicalV_iso,classicalRootOmega,classicalRootProduct,classicalRootSandwich,
      classicalRootR,classicalRootOmega_psd,classicalOmega.symm,classicalRootProduct_psd,
      classicalRootProduct_sq,classicalRootSandwich_psd,classicalRootSandwich_sq,classicalRootR_psd,
      classicalR.symm,?_⟩
    exact classicalComparison
  · refine ⟨2,2,4,2,cqPsi,cqV,by decide,by decide,by decide,by decide,cqPsi_norm,cqV_iso,
      cqRootOmega,cqRootProduct,cqRootSandwich,cqRootR,cqRootOmega_psd,cqRootOmega_sq,
      cqRootProduct_psd,cqRootProduct_sq,cqRootSandwich_psd,cqRootSandwich_sq,cqRootR_psd,cqR.symm,?_⟩
    exact cqComparison
