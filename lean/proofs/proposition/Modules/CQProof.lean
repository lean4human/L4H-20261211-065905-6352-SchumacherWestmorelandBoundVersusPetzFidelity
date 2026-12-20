import CQData

open Matrix
open scoped BigOperators ComplexOrder

noncomputable section
namespace PetzSW

def cqOBlock (i : Q) : M := !![↑(289/778:ℝ),↑((if i=0 then 168 else -168)/778:ℝ);
  ↑((if i=0 then 168 else -168)/778:ℝ),↑(100/778:ℝ)]

lemma cqPhi (i : Q) (j : Fin 4) (k : Q) :
    phi cqPsi cqV (i,j,k)=if j.val/2=i.val then (cqScale:ℂ)*cqX i k ⟨j.val%2,by omega⟩ else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [phi,cqPsi,cqV,cqScale,cqX,Fin.sum_univ_two] <;> ring

lemma cqOmega : omega cqPsi cqV=block (cqOBlock 0) (cqOBlock 1) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  change (∑ b : Fin 4,phi cqPsi cqV (i,b,j)*star (phi cqPsi cqV (k,b,l))) = _
  simp_rw [cqPhi]
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;> apply Complex.ext <;>
    norm_num [block,cqOBlock,cqX,Fin.sum_univ_succ,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im] <;>
    nlinarith [cqScale_sq]

lemma cqRootOmega_sq : cqRootOmega*cqRootOmega=omega cqPsi cqV := by
  rw [cqOmega,cqRootOmega,block_mul]
  have eq (i : Q) : ((cqScale:ℂ) • cqX i)*((cqScale:ℂ) • cqX i)=cqOBlock i := by
    ext j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> apply Complex.ext <;>
      norm_num [cqX,cqOBlock,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply,Complex.mul_re,Complex.mul_im] <;>
      nlinarith [cqScale_sq]
  rw [eq,eq]

lemma cqR : marginalR (omega cqPsi cqV)=cqRootR*cqRootR := by
  rw [cqOmega,block_marginalR]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [cqOBlock,cqRootR,Matrix.trace,Fin.sum_univ_two,Matrix.mul_apply,Complex.mul_re,Complex.mul_im] <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

lemma cqE : marginalE (omega cqPsi cqV)=Matrix.diagonal ![289/389,100/389] := by
  rw [cqOmega,block_marginalE]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [cqOBlock,Matrix.diagonal_apply]

lemma cqRootProduct_sq : cqRootProduct*cqRootProduct=
    tensor (marginalR (omega cqPsi cqV)) (marginalE (omega cqPsi cqV)) := by
  rw [cqR,cqE,cqRootProduct,block_mul]
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
    apply Complex.ext <;>
    norm_num [block,tensor,cqRootR,Matrix.diagonal_apply,Matrix.mul_apply,Fin.sum_univ_two,
      Complex.mul_re,Complex.mul_im] <;> nlinarith [cqScale_sq,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

lemma cqSandScale_sq : cqSandScale^2=1/(778^2*102361) := by
  unfold cqSandScale
  rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤102361)]
  norm_num

lemma cqRootSandwich_sq : cqRootSandwich*cqRootSandwich =
    cqRootProduct*omega cqPsi cqV*cqRootProduct := by
  rw [cqOmega,cqRootProduct,cqRootSandwich,block_mul,block_mul,block_mul]
  have eq (i : Q) :
      ((cqSandScale:ℂ) • cqSand i)*((cqSandScale:ℂ) • cqSand i) =
        ( (Matrix.diagonal ![↑(17*cqScale),↑(10*cqScale)] : M) * cqOBlock i) *
          (Matrix.diagonal ![↑(17*cqScale),↑(10*cqScale)] : M) := by
    ext j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> apply Complex.ext <;>
      norm_num [cqSand,cqOBlock,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply,
        Complex.mul_re,Complex.mul_im] <;>
      nlinarith [cqScale_sq,cqSandScale_sq]
  rw [eq,eq]

lemma cqSW : (Matrix.trace cqRootSandwich).re^2=102361/151321 := by
  rw [cqRootSandwich,block_trace]
  norm_num [cqSand,Matrix.trace,Matrix.smul_apply,Fin.sum_univ_two,Complex.mul_re]
  nlinarith [cqSandScale_sq]

lemma cqScore (T : M) : (Matrix.trace (cqRootOmega*tensor cqRootR T)).re=
    (15/Real.sqrt 389)*(T 0 0).re+(6/Real.sqrt 389)*(T 1 1).re := by
  have h : Real.sqrt 2^2=2 := Real.sq_sqrt (by norm_num)
  simp [cqRootOmega,cqRootR,block,tensor,cqX,Matrix.trace,Matrix.mul_apply,
    Fintype.sum_prod_type,Fin.sum_univ_two,Complex.mul_re,cqScale]
  ring_nf
  rw [h]
  have h389 : Real.sqrt 389 ^ 2 = 389 := Real.sq_sqrt (by norm_num)
  have hpos : Real.sqrt 389 ≠ 0 := by positivity
  have he : Real.sqrt 389 * (389:ℝ)⁻¹ = (Real.sqrt 389)⁻¹ := by
    field_simp [hpos]
    nlinarith
  rw [show 2 * (√389:ℝ) * (T 0 0).re * (15/778) = (T 0 0).re * (√389 * (389:ℝ)⁻¹) * 15 by ring,
    show 2 * (√389:ℝ) * (T 1 1).re * (3/389) = (T 1 1).re * (√389 * (389:ℝ)⁻¹) * 6 by ring]
  rw [he]

lemma cqScore_nonempty : (scoreSet cqRootOmega cqRootR).Nonempty := by
  let T : M := Matrix.diagonal ![1,0]
  exact ⟨_,T,by simp [T],by simp [T,Matrix.trace,Fin.sum_univ_two],rfl⟩

lemma cqComparison : sSup (scoreSet cqRootOmega cqRootR)<(Matrix.trace cqRootSandwich).re^2 := by
  rw [cqSW]
  apply (scoreSet_sup_le _ _ _ _ cqScore cqScore_nonempty).trans_lt
  rw [div_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤389)]
  norm_num

end PetzSW
