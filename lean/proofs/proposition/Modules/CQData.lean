import Block

open Matrix
open scoped BigOperators ComplexOrder
noncomputable section
namespace PetzSW

def cqX (i : Q) : M := !![15,if i=0 then 8 else -8; if i=0 then 8 else -8,6]
def cqPsi : RE → ℂ := fun x => if x.1=x.2 then ((Real.sqrt 2)⁻¹:ℝ) else 0
def cqV : Matrix (Fin 4 × Q) Q ℂ := Matrix.of fun x i =>
  if x.1.val/2=i.val then (cqX i) x.2 ⟨x.1.val%2,by omega⟩ * ((Real.sqrt 389)⁻¹:ℝ) else 0
def cqScale : ℝ := (Real.sqrt 2)⁻¹ * (Real.sqrt 389)⁻¹
def cqRootOmega : Joint := block ((cqScale:ℂ) • cqX 0) ((cqScale:ℂ) • cqX 1)
def cqRootR : M := Matrix.diagonal ![↑((Real.sqrt 2)⁻¹:ℝ),↑((Real.sqrt 2)⁻¹:ℝ)]
def cqRootProduct : Joint :=
  block (Matrix.diagonal ![↑(17*cqScale),↑(10*cqScale)]) (Matrix.diagonal ![↑(17*cqScale),↑(10*cqScale)])
def cqSand (i : Q) : M := !![87941,if i=0 then 28560 else -28560; if i=0 then 28560 else -28560,14420]
def cqSandScale : ℝ := 1/(778*Real.sqrt 102361)
def cqRootSandwich : Joint := block ((cqSandScale:ℂ) • cqSand 0) ((cqSandScale:ℂ) • cqSand 1)

lemma cqScale_pos : 0<cqScale := by unfold cqScale; positivity
lemma cqScale_sq : cqScale^2=1/778 := by
  unfold cqScale
  rw [mul_pow,inv_pow,inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sq_sqrt (by norm_num : (0:ℝ)≤389)]
  norm_num

lemma cqSandScale_pos : 0<cqSandScale := by unfold cqSandScale; positivity

lemma cqPsi_norm : ∑ x,Complex.normSq (cqPsi x)=1 := by
  norm_num [cqPsi,Fintype.sum_prod_type,Fin.sum_univ_two,Complex.normSq_ofReal]

lemma cqV_iso : cqVᴴ*cqV=1 := by
  have h : Real.sqrt 389 ^2=389 := Real.sq_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [cqV,cqX,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Fin.sum_univ_two,Matrix.one_apply,Complex.mul_re,Complex.mul_im] <;>
    nlinarith

lemma cqRootOmega_psd : cqRootOmega.PosSemidef := by
  unfold cqRootOmega
  apply block_psd
  · apply Matrix.PosSemidef.smul
    · simpa [cqX] using rootPos2 15 6 8 (by norm_num) (by norm_num)
    · exact Complex.nonneg_iff.mpr ⟨cqScale_pos.le,by simp⟩
  · apply Matrix.PosSemidef.smul
    · simpa [cqX] using rootPos2 15 6 (-8) (by norm_num) (by norm_num)
    · exact Complex.nonneg_iff.mpr ⟨cqScale_pos.le,by simp⟩

lemma cqRootR_psd : cqRootR.PosSemidef := by
  apply diagPSD <;> positivity
lemma cqRootProduct_psd : cqRootProduct.PosSemidef := by
  unfold cqRootProduct
  apply block_psd <;> apply diagPSD <;> have := cqScale_pos <;> positivity
lemma cqRootSandwich_psd : cqRootSandwich.PosSemidef := by
  unfold cqRootSandwich
  apply block_psd
  · apply Matrix.PosSemidef.smul
    · simpa [cqSand] using rootPos2 87941 14420 28560 (by norm_num) (by norm_num)
    · exact Complex.nonneg_iff.mpr ⟨cqSandScale_pos.le,by simp⟩
  · apply Matrix.PosSemidef.smul
    · simpa [cqSand] using rootPos2 87941 14420 (-28560) (by norm_num) (by norm_num)
    · exact Complex.nonneg_iff.mpr ⟨cqSandScale_pos.le,by simp⟩

end PetzSW
