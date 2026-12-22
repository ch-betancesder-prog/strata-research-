import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
open Finset Real
open scoped BigOperators
namespace StrataExtra
noncomputable section

-- The fixed-share transition preserves the total unnormalized path mass.
theorem transition_mass {ι : Type*} (s : Finset ι) (a : ι → ℝ) (T : ι → ι → ℝ)
    (hst : ∀ i ∈ s, ∑ j ∈ s, T i j = 1) :
    (∑ j ∈ s, ∑ i ∈ s, a i * T i j) = ∑ i ∈ s, a i := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_sum, hst i hi, mul_one]

theorem fixed_share_rows {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (prior : ι → ℝ) (alpha : ℝ) (hs : ∑ j ∈ s, prior j = 1) (i : ι) (hi : i ∈ s) :
    ∑ j ∈ s, ((if i = j then 1-alpha else 0) + alpha*prior j) = 1 := by
  rw [Finset.sum_add_distrib,← Finset.mul_sum,hs,mul_one]
  have h : (∑ j ∈ s, if i=j then 1-alpha else 0) = 1-alpha := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b hb ne; simp [Ne.symm ne]
    · simp [hi]
  rw [h]; ring

theorem normalizer_step {ι : Type*} (s : Finset ι) (mass loss : ι → ℝ) (eta : ℝ)
    (T : ι → ι → ℝ) (hst : ∀ i ∈ s, ∑ j ∈ s, T i j = 1)
    (hM : (∑ i ∈ s, mass i) ≠ 0) :
    (∑ j ∈ s, ∑ i ∈ s, mass i * exp (-eta*loss i) * T i j) =
      (∑ i ∈ s, mass i) * (∑ i ∈ s, (mass i / (∑ k ∈ s, mass k)) * exp (-eta*loss i)) := by
  rw [transition_mass s _ T hst, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  field_simp
  <;> ring

-- Induction: total partition mass equals product of all issue-time normalizers.
theorem product_normalizers (n : ℕ) (Z A : ℕ → ℝ) (h0 : Z 0 = 1)
    (h : ∀ t < n, Z (t+1) = Z t * A t) :
    Z n = ∏ i ∈ range n, A i := by
  induction n with
  | zero => simpa using h0
  | succ n ih => rw [h n (by omega), ih (fun t ht => h t (by omega)),Finset.prod_range_succ]

theorem log_partition (n : ℕ) (A : ℕ → ℝ) (eta : ℝ)
    (hA : ∀ i < n, 0 < A i) :
    -log (∏ i ∈ range n, A i)/eta = ∑ i ∈ range n, -log (A i)/eta := by
  rw [Real.log_prod _ _ (fun i hi => (hA i (Finset.mem_range.mp hi)).ne')]
  rw [← Finset.sum_div, ← Finset.sum_neg_distrib]

-- Theorem 5, the two inequalities underlying minimax squared-distance savings.
-- Finite coordinate form, with the projection inequality and convex-combination
-- witness explicit; these conditions are separate from the numerical PAV algorithm.
def sqDist {ι : Type*} (s : Finset ι) (q z : ι → ℝ) :=
  ∑ i ∈ s, (q i - z i)^2

theorem projection_saving {ι : Type*} (s : Finset ι) (q z y : ι → ℝ)
    (h : ∑ i ∈ s, (q i-z i)*(y i-z i) ≤ 0) :
    sqDist s q z ≤ sqDist s q y - sqDist s z y := by
  unfold sqDist
  have he : (∑ i ∈ s, (q i-y i)^2) - (∑ i ∈ s, (z i-y i)^2) =
      (∑ i ∈ s, (q i-z i)^2) - 2*(∑ i ∈ s, (q i-z i)*(y i-z i)) := by
    rw [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi; ring
  linarith

theorem weighted_saving_upper {ι κ : Type*} (s : Finset ι) (outcomes : Finset κ)
    (w : κ → ℝ) (q z b : ι → ℝ) (y : κ → ι → ℝ)
    (hw : ∑ j ∈ outcomes, w j = 1)
    (hz : ∀ i ∈ s, ∑ j ∈ outcomes, w j * y j i = z i) :
    ∑ j ∈ outcomes, w j*(sqDist s q (y j)-sqDist s b (y j)) =
      sqDist s q z - sqDist s b z := by
  unfold sqDist
  have h : (∑ j ∈ outcomes, w j*((∑ i ∈ s, (q i-y j i)^2)-
      (∑ i ∈ s,(b i-y j i)^2))) =
      ∑ j ∈ outcomes, ∑ i ∈ s,w j*((q i-y j i)^2-(b i-y j i)^2) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [h,Finset.sum_comm, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    _ = ∑ j ∈ outcomes, ((q i^2-b i^2)*w j-2*(q i-b i)*(w j*y j i)) := by
      apply Finset.sum_congr rfl
      intro j hj; ring
    _ = _ := by
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,hw,hz i hi]; ring

end
end StrataExtra

#print axioms StrataExtra.normalizer_step
#print axioms StrataExtra.product_normalizers
#print axioms StrataExtra.projection_saving
#print axioms StrataExtra.weighted_saving_upper
