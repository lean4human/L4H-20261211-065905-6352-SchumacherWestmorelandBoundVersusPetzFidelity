import Classical

open Matrix
open scoped BigOperators ComplexOrder

noncomputable section
namespace PetzSW

def block (A B : M) : Joint := Matrix.of fun x y =>
  if x.1=y.1 then (if x.1=0 then A else B) x.2 y.2 else 0

lemma block_psd {A B : M} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (block A B).PosSemidef := by
  have h : block A B =
      tensor (Matrix.diagonal ![1,0]) A + tensor (Matrix.diagonal ![0,1]) B := by
    ext ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases k <;> simp [block,tensor]
  rw [h]
  have h₀ : (Matrix.diagonal ![1,0] : M).PosSemidef := by
    simp
  have h₁ : (Matrix.diagonal ![0,1] : M).PosSemidef := by
    simp
  exact (h₀.kronecker hA).add (h₁.kronecker hB)

lemma block_mul (A B C D : M) : block A B * block C D = block (A*C) (B*D) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases k <;>
    simp [block,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

lemma block_trace (A B : M) : Matrix.trace (block A B)=Matrix.trace A+Matrix.trace B := by
  simp [block,Matrix.trace,Fintype.sum_prod_type,Fin.sum_univ_two]

lemma block_marginalR (A B : M) :
    marginalR (block A B)=Matrix.diagonal ![Matrix.trace A,Matrix.trace B] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block,marginalR,Matrix.trace,Fin.sum_univ_two]

lemma block_marginalE (A B : M) :
    marginalE (block A B)=A+B := by
  ext i j
  simp [block,marginalE,Fin.sum_univ_two]

end PetzSW
