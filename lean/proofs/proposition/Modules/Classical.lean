import Core

open Matrix
open scoped BigOperators ComplexOrder

noncomputable section
namespace PetzSW

def classicalPsi : RE → ℂ := fun x => if x.1=x.2 then (![3/5,4/5]:Q→ℂ) x.1 else 0
def classicalV : Matrix (Q×Q) Q ℂ := Matrix.of fun x i => if x.1=i ∧ x.2=i then 1 else 0
def classicalRootR : M := Matrix.diagonal ![3/5,4/5]
def classicalRootOmega : Joint := Matrix.diagonal classicalPsi
def classicalRootProduct : Joint := tensor classicalRootR classicalRootR
def classicalRootSandwich : Joint := Matrix.diagonal (fun x => if x.1=x.2 then (![27/125,64/125]:Q→ℂ) x.1 else 0)

lemma classicalPsi_norm : ∑ x,Complex.normSq (classicalPsi x)=1 := by
  norm_num [classicalPsi,Fintype.sum_prod_type,Fin.sum_univ_two,Complex.normSq_apply]
lemma classicalV_iso : classicalVᴴ*classicalV=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [classicalV,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.one_apply]
lemma classicalOmega : omega classicalPsi classicalV=classicalRootOmega*classicalRootOmega := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [omega,phi,classicalPsi,classicalV,classicalRootOmega,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.diagonal_apply]
  all_goals norm_num [Complex.star_def,Complex.conj_ofNat]
lemma classicalR : marginalR (omega classicalPsi classicalV)=classicalRootR*classicalRootR := by
  rw [classicalOmega]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [marginalR,classicalRootOmega,classicalRootR,classicalPsi,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.diagonal_apply]
lemma classicalE : marginalE (omega classicalPsi classicalV)=classicalRootR*classicalRootR := by
  rw [classicalOmega]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [marginalE,classicalRootOmega,classicalRootR,classicalPsi,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.diagonal_apply]
lemma classicalRootOmega_psd : classicalRootOmega.PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> norm_num [classicalPsi,Complex.nonneg_iff]
lemma classicalRootR_psd : classicalRootR.PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i <;> norm_num [Complex.nonneg_iff]
lemma classicalRootProduct_psd : classicalRootProduct.PosSemidef := by
  exact classicalRootR_psd.kronecker classicalRootR_psd
lemma classicalRootSandwich_psd : classicalRootSandwich.PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> norm_num [Complex.nonneg_iff]

lemma tensor_mul (A B C D : M) : tensor A B * tensor C D=tensor (A*C) (B*D) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [tensor,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]
  ring
lemma classicalRootProduct_sq : classicalRootProduct*classicalRootProduct=
    tensor (marginalR (omega classicalPsi classicalV)) (marginalE (omega classicalPsi classicalV)) := by
  rw [classicalRootProduct,tensor_mul,classicalR,classicalE]
lemma classicalRootSandwich_sq : classicalRootSandwich*classicalRootSandwich =
    classicalRootProduct*omega classicalPsi classicalV*classicalRootProduct := by
  rw [classicalOmega]
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [classicalRootSandwich,classicalRootProduct,tensor,classicalRootR,classicalRootOmega,classicalPsi,
      Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.diagonal_apply,Matrix.of_apply]

lemma classicalSW : (Matrix.trace classicalRootSandwich).re^2=(91/125:ℝ)^2 := by
  norm_num [classicalRootSandwich,Matrix.trace,Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.diagonal_apply]
lemma classicalScore (T : M) : (Matrix.trace (classicalRootOmega*tensor classicalRootR T)).re=
    (9/25:ℝ)*(T 0 0).re+(16/25)*(T 1 1).re := by
  simp [classicalRootOmega,classicalRootR,classicalPsi,tensor,Matrix.trace,Matrix.mul_apply,
    Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.diagonal_apply,Complex.mul_re]
  ring
lemma classicalTau_mem : (337/625:ℝ) ∈ scoreSet classicalRootOmega classicalRootR := by
  let k := Real.sqrt 337
  have hk : k^2=337 := Real.sq_sqrt (by norm_num)
  have hk0 : 0<k := Real.sqrt_pos.mpr (by norm_num)
  let T : M := Matrix.diagonal ![((9/k:ℝ):ℂ),((16/k:ℝ):ℂ)]
  refine ⟨T,diagPSD _ _ (by positivity) (by positivity),?_,?_⟩
  · apply Complex.ext
    · simp [T,Matrix.trace,Fin.sum_univ_two,Complex.mul_re]
      field_simp [hk0.ne']
      nlinarith
    · simp [T,Matrix.trace,Fin.sum_univ_two,Complex.mul_im]
  · rw [classicalScore]
    simp [T]
    field_simp [hk0.ne']
    nlinarith
lemma classicalComparison : (Matrix.trace classicalRootSandwich).re^2<
    sSup (scoreSet classicalRootOmega classicalRootR) := by
  rw [classicalSW]
  refine (by norm_num : (91/125:ℝ)^2<337/625).trans_le ?_
  exact le_csSup (scoreSet_bound _ _ (9/25) (16/25) classicalScore) classicalTau_mem

end PetzSW
