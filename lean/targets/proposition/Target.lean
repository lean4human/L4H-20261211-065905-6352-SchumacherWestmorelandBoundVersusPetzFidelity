import Mathlib

open scoped BigOperators ComplexOrder

def wishpool_target_prop : Prop :=
  let hasWitness (compare : ℝ → ℝ → Prop) : Prop :=
    ∃ (r a b e : ℕ) (psi : Fin r × Fin a → ℂ)
      (V : Matrix (Fin b × Fin e) (Fin a) ℂ),
      let phi : Fin r × Fin b × Fin e → ℂ :=
        fun x => ∑ i : Fin a, V (x.2.1, x.2.2) i * psi (x.1, i)
      let omega : Matrix (Fin r × Fin e) (Fin r × Fin e) ℂ :=
        Matrix.of fun x y => ∑ j : Fin b, phi (x.1, j, x.2) * star (phi (y.1, j, y.2))
      let rhoR : Matrix (Fin r) (Fin r) ℂ :=
        Matrix.of fun i j => ∑ k : Fin e, omega (i, k) (j, k)
      let rhoE : Matrix (Fin e) (Fin e) ℂ :=
        Matrix.of fun i j => ∑ k : Fin r, omega (k, i) (k, j)
      let tensor (X : Matrix (Fin r) (Fin r) ℂ) (Y : Matrix (Fin e) (Fin e) ℂ) :
          Matrix (Fin r × Fin e) (Fin r × Fin e) ℂ :=
        Matrix.of fun x y => X x.1 y.1 * Y x.2 y.2
      0 < r ∧ 0 < a ∧ 0 < b ∧ 0 < e ∧
      (∑ x : Fin r × Fin a, Complex.normSq (psi x)) = 1 ∧
      V.conjTranspose * V = 1 ∧
      ∃ (rootOmega rootProduct rootSandwich : Matrix (Fin r × Fin e) (Fin r × Fin e) ℂ)
        (rootR : Matrix (Fin r) (Fin r) ℂ),
        rootOmega.PosSemidef ∧ rootOmega * rootOmega = omega ∧
        rootProduct.PosSemidef ∧ rootProduct * rootProduct = tensor rhoR rhoE ∧
        rootSandwich.PosSemidef ∧ rootSandwich * rootSandwich = rootProduct * omega * rootProduct ∧
        rootR.PosSemidef ∧ rootR * rootR = rhoR ∧
        let swBound : ℝ := (Matrix.trace rootSandwich).re ^ 2
        let petzFidelity : ℝ :=
          sSup {score : ℝ | ∃ rootTau : Matrix (Fin e) (Fin e) ℂ,
            rootTau.PosSemidef ∧ Matrix.trace (rootTau * rootTau) = 1 ∧
            score = (Matrix.trace (rootOmega * tensor rootR rootTau)).re ^ 2}
        compare swBound petzFidelity
  hasWitness (fun sw petz => sw < petz) ∧ hasWitness (fun sw petz => petz < sw)
