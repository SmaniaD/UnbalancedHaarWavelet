import UnbalancedHaarWavelet.Basic
import LaminarFamiliesMaximalBinaryTrees
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Data.Finset.Image
import Mathlib.Logic.Denumerable
import UnbalancedHaarWavelet.GridDefinition
import UnbalancedHaarWavelet.HaarWavelets_def_Martingale
import UnbalancedHaarWavelet.HaarWaveletsDenseSpan
import UnbalancedHaarWavelet.HaarWaveletsOrthogonality
import UnbalancedHaarWavelet.HaarWaveletsUnconditionalBasis


/-!
Coefficient formulas for the full Haar family.

The full Haar family has already been organized as a Schauder basis after an
enumeration.  This file records the expected concrete coefficient functional:
pair a function with the selected Haar vector and divide by its `L²` square
norm.  For a wavelet supported on a branch split `(L, R)`, that square norm is
written explicitly as `1 / μ(L) + 1 / μ(R)`.
-/
set_option linter.style.header false

namespace UnbalancedHaarWavelet

open UnconditionalCriterion
open MeasureTheory

noncomputable section

variable {α : Type*} [MeasurableSpace α]

/-- The explicit `L²` square norm of the local Haar wavelet on a branch split `(L, R)`. -/
def haarWaveletL2NormSq
    (μ : Measure α) (L R : Set α) : ℝ :=
  1 / (μ L).toReal + 1 / (μ R).toReal

/--
The formal Haar coefficient of a function against the local wavelet on `(L, R)`.

Mathematically this is
`∫ f ψ_(L,R) dμ / ‖ψ_(L,R)‖₂²`, with
`‖ψ_(L,R)‖₂² = 1 / μ(L) + 1 / μ(R)` in the normalization used here.
-/
def haarWaveletCoeff
    (μ : Measure α) (L R : Set α) (f : α → ℝ) : ℝ :=
  (∫ x, f x * haarWavelet μ L R x ∂μ) / haarWaveletL2NormSq μ L R

@[simp]
lemma haarWaveletL2NormSq_def
    (μ : Measure α) (L R : Set α) :
    haarWaveletL2NormSq μ L R =
      1 / (μ L).toReal + 1 / (μ R).toReal := rfl

@[simp]
lemma haarWaveletCoeff_def
    (μ : Measure α) (L R : Set α) (f : α → ℝ) :
    haarWaveletCoeff μ L R f =
      (∫ x, f x * haarWavelet μ L R x ∂μ) /
        (1 / (μ L).toReal + 1 / (μ R).toReal) := rfl

/-- The explicit denominator agrees with the square integral already proved for Haar wavelets. -/
theorem integral_haarWavelet_mul_self_eq_l2NormSq
    (μ : Measure α) [IsFiniteMeasure μ]
    (L R : Set α)
    (hLR : Disjoint L R)
    (hL_meas : MeasurableSet L)
    (hR_meas : MeasurableSet R)
    (hL_pos : 0 < μ L)
    (hR_pos : 0 < μ R) :
    ∫ x, haarWavelet μ L R x * haarWavelet μ L R x ∂μ =
      haarWaveletL2NormSq μ L R := by
  simpa [haarWaveletL2NormSq] using
    integral_haarWavelet_mul_self_eq μ L R hLR hL_meas hR_meas hL_pos hR_pos

/-- The explicit `L²` square norm of a full-Haar-system vector. -/
def FullHaarSystem.indexL2NormSq
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G)) :
    F.Index → ℝ
  | .alpha => 1 / (G.μ Set.univ).toReal
  | .wavelet j =>
      haarWaveletL2NormSq G.μ
        (branchSupport j.branch.1.1)
        (branchSupport j.branch.1.2)

/--
The concrete coefficient formula for the full Haar system:
`coeff_i(f) = ∫ f φ_i dμ / ‖φ_i‖₂²`.

For wavelet indices, `‖φ_i‖₂²` unfolds to
`1 / μ(L_i) + 1 / μ(R_i)`, where `L_i` and `R_i` are the two branch supports.
-/
def FullHaarSystem.coeffFormula
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    (f : α → ℝ) (i : F.Index) : ℝ :=
  (∫ x, f x * F.function G i x ∂G.μ) / F.indexL2NormSq G i

@[simp]
lemma FullHaarSystem.indexL2NormSq_alpha
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G)) :
    F.indexL2NormSq G .alpha = 1 / (G.μ Set.univ).toReal := rfl

@[simp]
lemma FullHaarSystem.indexL2NormSq_wavelet
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    (j : F.toHaarSystem.Index) :
    F.indexL2NormSq G (.wavelet j) =
      1 / (G.μ (branchSupport j.branch.1.1)).toReal +
        1 / (G.μ (branchSupport j.branch.1.2)).toReal := rfl

@[simp]
lemma FullHaarSystem.coeffFormula_alpha
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    (f : α → ℝ) :
    F.coeffFormula G f .alpha =
      (∫ x, f x * F.alphaFunction x ∂G.μ) /
        (1 / (G.μ Set.univ).toReal) := rfl

@[simp]
lemma FullHaarSystem.coeffFormula_wavelet
    (G : Grid (α := α)) [DecidableEq (Set α)]
    (F : FullHaarSystem (G := G))
    (f : α → ℝ) (j : F.toHaarSystem.Index) :
    F.coeffFormula G f (.wavelet j) =
      (∫ x, f x * HaarSystem.wavelet G F.toHaarSystem j x ∂G.μ) /
        (1 / (G.μ (branchSupport j.branch.1.1)).toReal +
          1 / (G.μ (branchSupport j.branch.1.2)).toReal) := rfl

end



end UnbalancedHaarWavelet
