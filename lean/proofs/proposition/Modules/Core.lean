import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

open Matrix
open scoped BigOperators ComplexOrder

noncomputable section
namespace PetzSW

abbrev Q := Fin 2
abbrev RE := Q × Q
abbrev M := Matrix Q Q ℂ
abbrev Joint := Matrix RE RE ℂ

def tensor (A B : M) : Joint := Matrix.of fun x y => A x.1 y.1 * B x.2 y.2

def phi {b : ℕ} (psi : RE → ℂ) (V : Matrix (Fin b × Q) Q ℂ) (x : Q × Fin b × Q) :=
  ∑ i : Q, V (x.2.1,x.2.2) i * psi (x.1,i)

def omega {b : ℕ} (psi : RE → ℂ) (V : Matrix (Fin b × Q) Q ℂ) : Joint :=
  Matrix.of fun x y => ∑ j : Fin b,phi psi V (x.1,j,x.2)*star (phi psi V (y.1,j,y.2))

def marginalR (W : Joint) : M := Matrix.of fun i j => ∑ k : Q,W (i,k) (j,k)
def marginalE (W : Joint) : M := Matrix.of fun i j => ∑ k : Q,W (k,i) (k,j)

def scoreSet (W : Joint) (R : M) : Set ℝ :=
  {score | ∃ T : M,T.PosSemidef ∧ Matrix.trace (T*T)=1 ∧
    score=(Matrix.trace (W*tensor R T)).re^2}

lemma traceSquare_diag_le (T : M) (hT : T.PosSemidef) (ht : Matrix.trace (T*T)=1) :
    (T 0 0).re^2+(T 1 1).re^2≤1 := by
  have h00 := congrArg Complex.im (congrFun (congrFun hT.isHermitian 0) 0)
  have h11 := congrArg Complex.im (congrFun (congrFun hT.isHermitian 1) 1)
  have h01r := congrArg Complex.re (congrFun (congrFun hT.isHermitian 1) 0)
  have h01i := congrArg Complex.im (congrFun (congrFun hT.isHermitian 1) 0)
  simp [Matrix.conjTranspose_apply] at h00 h11 h01r h01i
  have h0 : (T 0 0).im=0 := by linarith
  have h1 : (T 1 1).im=0 := by linarith
  have h := congrArg Complex.re ht
  simp [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,h0,h1] at h
  rw [← h01r,← h01i] at h
  nlinarith [sq_nonneg (T 0 1).re,sq_nonneg (T 0 1).im, h01r,h01i]

lemma linear_score_bound (T : M) (hT : T.PosSemidef) (ht : Matrix.trace (T*T)=1)
    (a b : ℝ) : (a*(T 0 0).re+b*(T 1 1).re)^2≤a^2+b^2 := by
  have h := traceSquare_diag_le T hT ht
  nlinarith [sq_nonneg (a*(T 1 1).re-b*(T 0 0).re),
    mul_nonneg (show 0≤a^2+b^2 by positivity) (sub_nonneg.mpr h)]

lemma scoreSet_bound (W : Joint) (R : M) (a b : ℝ)
    (h : ∀ T : M, (Matrix.trace (W*tensor R T)).re=a*(T 0 0).re+b*(T 1 1).re) :
    BddAbove (scoreSet W R) := by
  refine ⟨a^2+b^2,?_⟩
  rintro x ⟨T,hT,ht,rfl⟩
  rw [h]
  exact linear_score_bound T hT ht a b

lemma scoreSet_sup_le (W : Joint) (R : M) (a b : ℝ)
    (h : ∀ T : M, (Matrix.trace (W*tensor R T)).re=a*(T 0 0).re+b*(T 1 1).re)
    (hn : (scoreSet W R).Nonempty) :
    sSup (scoreSet W R)≤a^2+b^2 := by
  apply csSup_le hn
  rintro x ⟨T,hT,ht,rfl⟩
  rw [h]
  exact linear_score_bound T hT ht a b

lemma diagPSD (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    (Matrix.diagonal ![(a:ℂ),(b:ℂ)] : M).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i <;> simp [Complex.nonneg_iff,ha,hb]

lemma rootPos2 (a b c : ℝ) (ha : 0<a) (hc : c^2≤a*b) :
    (!![(a:ℂ),(c:ℂ);(c:ℂ),(b:ℂ)] : M).PosSemidef := by
  let X : M := !![(Real.sqrt a:ℂ),0;((c/Real.sqrt a:ℝ):ℂ),(Real.sqrt (b-c^2/a):ℂ)]
  have hnon : 0≤b-c^2/a := sub_nonneg.mpr ((div_le_iff₀ ha).mpr (by simpa [mul_comm] using hc))
  have h1 : Real.sqrt a^2=a := Real.sq_sqrt ha.le
  have h2 : Real.sqrt (b-c^2/a)^2=b-c^2/a := Real.sq_sqrt hnon
  have h3 : Real.sqrt a≠0 := (Real.sqrt_pos.mpr ha).ne'
  have h : X*Xᴴ = !![(a:ℂ),(c:ℂ);(c:ℂ),(b:ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      simp [X,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,Complex.mul_re] <;>
      try (nlinarith [h1])
    · field_simp [h3]
    · field_simp [h3]
    · rw [Real.mul_self_sqrt hnon,← pow_two,div_pow,h1]
      ring
  rw [← h]
  exact Matrix.posSemidef_self_mul_conjTranspose X

end PetzSW
