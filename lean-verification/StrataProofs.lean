import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

open scoped BigOperators
open Finset Real

namespace Strata

noncomputable section

def loss (p y : ℝ) : ℝ := (p - y)^2

-- Proposition 1: expected Brier loss, and the unique minimizer.
theorem expected_loss_identity (p r : ℝ) :
    r * loss p 1 + (1-r) * loss p 0 = r*(1-r)+(p-r)^2 := by
  unfold loss
  ring

theorem expected_loss_unique (p r : ℝ) :
    r*(1-r) ≤ r*loss p 1 + (1-r)*loss p 0 ∧
    (r*(1-r) = r*loss p 1 + (1-r)*loss p 0 ↔ p = r) := by
  rw [expected_loss_identity]
  constructor
  · nlinarith [sq_nonneg (p-r)]
  · constructor
    · intro h
      nlinarith [sq_nonneg (p-r)]
    · intro h
      subst p
      ring

-- Proposition 2: any binary forecast has an adversarial outcome.
theorem adversarial_binary (p : ℝ) : (1/4 : ℝ) ≤ loss p 0 ∨ (1/4 : ℝ) ≤ loss p 1 := by
  unfold loss
  by_cases h : p ≥ 1/2
  · left; nlinarith [sq_nonneg (p-1/2)]
  · right; nlinarith [sq_nonneg (p-1/2)]

-- Proposition 3: weighted square-loss decomposition.
theorem weighted_loss_identity {ι : Type*} (s : Finset ι) (w q : ι → ℝ)
    (p y : ℝ) (hs : ∑ i ∈ s, w i = 1)
    (hp : ∑ i ∈ s, w i * q i = p) :
    ∑ i ∈ s, w i * loss (q i) y =
      loss p y + ∑ i ∈ s, w i * loss (q i) p := by
  classical
  unfold loss
  calc
    _ = ∑ i ∈ s, (w i * (q i - p)^2 + 2*(p-y)*(w i*q i - p*w i) + (p-y)^2*w i) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp, hs]
      ring

-- Theorem 1: the endpoint shortcut, directly for the paper's finite mixture.
def partition {ι : Type*} (s : Finset ι) (w q : ι → ℝ) (eta y : ℝ) : ℝ :=
  ∑ i ∈ s, w i * exp (-eta * loss (q i) y)

def mixLoss {ι : Type*} (s : Finset ι) (w q : ι → ℝ) (eta y : ℝ) : ℝ :=
  - log (partition s w q eta y) / eta

def expGap {ι : Type*} (s : Finset ι) (w q : ι → ℝ) (eta p b y : ℝ) : ℝ :=
  ∑ i ∈ s, w i * exp (eta * (loss p y - loss (q i) y - b))

theorem partition_pos {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (w q : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (eta y : ℝ) : 0 < partition s w q eta y := by
  unfold partition
  apply Finset.sum_pos
  · intro i hi; exact mul_pos (hw i hi) (exp_pos _)
  · exact hs

theorem expGap_factor {ι : Type*} (s : Finset ι) (w q : ι → ℝ) (eta p b y : ℝ) :
    expGap s w q eta p b y = exp (eta*(loss p y-b)) * partition s w q eta y := by
  unfold expGap partition
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← mul_assoc, mul_comm (exp (eta * (loss p y - b))) (w i), mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem loss_le_mix_iff_gap_le_one {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (w q : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i) (eta p b y : ℝ) (he : 0 < eta) :
    loss p y ≤ mixLoss s w q eta y + b ↔ expGap s w q eta p b y ≤ 1 := by
  have hz := partition_pos s hs w q hw eta y
  rw [expGap_factor, mixLoss]
  rw [show (1 : ℝ) = exp 0 by simp, ← exp_log hz, ← Real.exp_add, Real.exp_le_exp]
  simp only [Real.log_exp]
  constructor
  · intro h
    have h' : loss p y - b ≤ -log (partition s w q eta y) / eta := by linarith
    have := (le_div_iff₀ he).mp h'
    linarith
  · intro h
    have h' : (loss p y - b)*eta ≤ -log (partition s w q eta y) := by linarith
    have := (le_div_iff₀ he).mpr h'
    linarith

 theorem expGap_chord {ι : Type*} (s : Finset ι) (w q : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (eta p b y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    expGap s w q eta p b y ≤
      (1-y)*expGap s w q eta p b 0 + y*expGap s w q eta p b 1 := by
  unfold expGap
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have h : exp ((1-y) • (eta*(loss p 0-loss (q i) 0-b)) +
      y • (eta*(loss p 1-loss (q i) 1-b))) ≤
      (1-y) • exp (eta*(loss p 0-loss (q i) 0-b)) +
      y • exp (eta*(loss p 1-loss (q i) 1-b)) :=
    convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (by linarith) hy (by ring)
  simp only [smul_eq_mul] at h
  have harg : (1-y)*(eta*(loss p 0-loss (q i) 0-b))+
      y*(eta*(loss p 1-loss (q i) 1-b)) = eta*(loss p y-loss (q i) y-b) := by
    unfold loss
    ring
  rw [harg] at h
  calc
    _ ≤ w i * ((1-y)*exp (eta*(loss p 0-loss (q i) 0-b)) +
      y*exp (eta*(loss p 1-loss (q i) 1-b))) := mul_le_mul_of_nonneg_left h (hw i hi)
    _ = _ := by ring

theorem endpoint_equivalence {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (w q : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i) (eta p b : ℝ) (he : 0 < eta) :
    (∀ y : ℝ, 0 ≤ y → y ≤ 1 → loss p y ≤ mixLoss s w q eta y + b) ↔
      (loss p 0 ≤ mixLoss s w q eta 0 + b ∧ loss p 1 ≤ mixLoss s w q eta 1 + b) := by
  constructor
  · intro h; exact ⟨h 0 (by norm_num) (by norm_num), h 1 (by norm_num) (by norm_num)⟩
  · rintro ⟨h0,h1⟩ y hy hy'
    have a := (loss_le_mix_iff_gap_le_one s hs w q hw eta p b 0 he).mp h0
    have c := (loss_le_mix_iff_gap_le_one s hs w q hw eta p b 1 he).mp h1
    apply (loss_le_mix_iff_gap_le_one s hs w q hw eta p b y he).mpr
    apply (expGap_chord s w q (fun i hi => (hw i hi).le) eta p b y hy hy').trans
    calc
      _ ≤ (1-y)*1 + y*1 := add_le_add
        (mul_le_mul_of_nonneg_left a (by linarith)) (mul_le_mul_of_nonneg_left c hy)
      _ = 1 := by ring

theorem endpoint_interval (p x0 x1 : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) :
    (loss p 0 ≤ x0 ∧ loss p 1 ≤ x1) ↔
      (max 0 (1 - sqrt x1) ≤ p ∧ p ≤ min 1 (sqrt x0)) := by
  simp only [loss, sub_zero, max_le_iff, le_min_iff]
  have h := Real.le_sqrt hp h0
  have h' := Real.le_sqrt (show 0 ≤ 1-p by linarith) h1
  constructor
  · rintro ⟨a,c⟩
    have a' := h.mpr a
    have c' : (1-p)^2 ≤ x1 := by nlinarith
    have := h'.mpr c'
    exact ⟨⟨hp, by linarith⟩, hp', a'⟩
  · rintro ⟨⟨_,c⟩,_,a⟩
    have c' := h'.mp (by linarith)
    exact ⟨h.mp a, by nlinarith⟩

-- Credit accounting: one update, nonnegative credit and telescoping.
theorem credit_step (C m l rho : ℝ) (hc : 0 ≤ C) (hr : 0 ≤ rho)
    (hr' : rho ≤ 1) (h : l ≤ m+rho*C) :
    (1-rho)*C ≤ C+m-l ∧ 0 ≤ C+m-l := by
  constructor
  · linarith
  · nlinarith [mul_nonneg (show 0 ≤ 1-rho by linarith) hc]

theorem credit_telescope {n : ℕ} (C : ℕ → ℝ) (m l : ℕ → ℝ)
    (h0 : C 0 = 0) (h : ∀ t < n, C (t+1) = C t + m t - l t) :
    C n = (∑ t ∈ range n, m t) - (∑ t ∈ range n, l t) := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [h n (by omega), Finset.sum_range_succ, Finset.sum_range_succ,
      ih (fun t ht => h t (by omega))]
    ring

-- Theorem 2's path penalty given its partition function; no algorithmic assumption hidden.
theorem path_penalty {ι : Type*} (s : Finset ι) (P L : ι → ℝ)
    (hP : ∀ i ∈ s, 0 ≤ P i) (j : ι) (hj : j ∈ s) (hp : 0 < P j)
    (eta : ℝ) (he : 0 < eta) :
    -log (∑ i ∈ s, P i * exp (-eta*L i)) / eta ≤ L j - log (P j)/eta := by
  classical
  have hterm : 0 < P j * exp (-eta*L j) := mul_pos hp (exp_pos _)
  have hle := Finset.single_le_sum (f := fun i => P i * exp (-eta*L i))
    (fun i hi => mul_nonneg (hP i hi) (exp_nonneg _)) hj
  have hlog := Real.log_le_log hterm hle
  rw [Real.log_mul hp.ne' (exp_ne_zero _), Real.log_exp] at hlog
  apply (div_le_iff₀ he).2
  have hEq : (L j - log (P j)/eta)*eta = L j*eta-log (P j) := by
    field_simp
  rw [hEq]
  linarith

-- Theorem 3: sum separate sequential lane guarantees.
theorem sum_lane_bounds {ι : Type*} (s : Finset ι) (actual comparator penalty : ι → ℝ)
    (h : ∀ i ∈ s, actual i ≤ comparator i + penalty i) :
    (∑ i ∈ s, actual i) ≤ (∑ i ∈ s, comparator i)+(∑ i ∈ s, penalty i) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum h

-- Appendix A: the reserve invariant, issuance and resolution.
theorem pool_issue (F R M r : ℝ) (h : F+R=M) :
    (F-r)+(R+r)=M := by linarith

theorem pool_settle (F R M r m l : ℝ) (h : F+R=M) :
    (F+r+m-l)+(R-r)=M+(m-l) := by linarith

theorem reserve_nonnegative (r m l : ℝ) (h : l ≤ m+r) : 0 ≤ r+m-l := by linarith

-- Theorem 4: exact feasible interval using the two region maxima.
theorem two_region_interval (A B R m0 m1 p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : 0 ≤ m0+R-A) (hb : 0 ≤ m1+R-B) :
    (A+loss p 0-m0 ≤ R ∧ B+loss p 1-m1 ≤ R) ↔
    (max 0 (1-sqrt (m1+R-B)) ≤ p ∧ p ≤ min 1 (sqrt (m0+R-A))) := by
  rw [← endpoint_interval p (m0+R-A) (m1+R-B) hp hp' ha hb]
  constructor <;> rintro ⟨h0,h1⟩ <;> constructor <;> linarith

-- Counterexample in Appendix A. Both endpoint mix losses equal m.
-- Rigorous rational bounds replace floating-point evaluation.
def example_m : ℝ := -log ((1 + exp (-1))/2)

theorem counterexample_bound :
    5 * (1-sqrt example_m)^2 > log 2 := by
  have hx : 0 < (1+exp (-1))/2 := by positivity
  have hlow : (0.6839 : ℝ) < (1+exp (-1))/2 := by linarith [Real.exp_neg_one_gt_d9]
  have hseries := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (0.3844 : ℝ) by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at hseries
  have hprod : (1+exp (-1))/2 * exp (0.3844 : ℝ) ≥ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ (1+exp (-1))/2 - 0.6839 by linarith)
      (show 0 ≤ exp (0.3844 : ℝ) - (1+0.3844+0.3844^2/2+0.3844^3/6) by linarith)]
  have hh : exp (-0.3844 : ℝ) ≤ (1+exp (-1))/2 := by
    rw [Real.exp_neg]
    rw [← one_div]
    exact (div_le_iff₀ (exp_pos _)).2 (by nlinarith)
  have hm : example_m ≤ 0.3844 := by
    unfold example_m
    have := (Real.le_log_iff_exp_le hx).2 hh
    linarith
  have hp : sqrt example_m ≤ 0.62 := by
    exact (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num; linarith⟩
  have hlog := Real.log_two_lt_d9
  nlinarith [sq_nonneg (sqrt example_m-0.62)]

end

end Strata
open Real Set
open scoped BigOperators
namespace StrataTangent
noncomputable section

-- For eta ≤ 2, logit(t) - 2 eta t is nondecreasing on (0,1).
def logitShift (eta t : ℝ) := log t - log (1-t) - 2*eta*t

theorem logitShift_hasDeriv (eta t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    HasDerivAt (logitShift eta) (1/t + 1/(1-t) - 2*eta) t := by
  unfold logitShift
  have hlog := Real.hasDerivAt_log ht.ne'
  have hsub : HasDerivAt (fun u : ℝ => 1-u) (-1) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
  have hl := hsub.log (show 1-t ≠ 0 by linarith)
  have hlin : HasDerivAt (fun u : ℝ => 2*eta*u) (2*eta) t := by
    simpa using (hasDerivAt_id t).const_mul (2*eta)
  convert (hlog.sub hl).sub hlin using 1
  ring

theorem logitShift_mono (eta : ℝ) (he : eta ≤ 2) :
    MonotoneOn (logitShift eta) (Ioo 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
  · intro x hx
    exact (logitShift_hasDeriv eta x hx.1 hx.2).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    exact (logitShift_hasDeriv eta x hx.1 hx.2).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(logitShift_hasDeriv eta x hx.1 hx.2).deriv]
    have hpos : 0 < 1-x := by linarith [hx.2]
    have hh : 0 < x*(1-x) := mul_pos hx.1 hpos
    -- simplify the rational expression directly
    have h : (1/x + 1/(1-x) - 2*eta) = (1-2*eta*x*(1-x))/(x*(1-x)) := by
      field_simp [hx.1.ne',hpos.ne']
      <;> ring
    rw [h]
    apply div_nonneg _ hh.le
    nlinarith [sq_nonneg (x-1/2), mul_nonneg (show 0 ≤ 4-2*eta by linarith) hh.le]

-- The logit comparison translates to the signed derivative of the support curve.
theorem ratio_compare (eta p t : ℝ) (hp : 0 < p) (hp' : p < 1)
    (ht : 0 < t) (ht' : t < 1) :
    logitShift eta t ≤ logitShift eta p ↔
       (1-p)*t ≤ p*(1-t)*exp (2*eta*(t-p)) := by
  unfold logitShift
  have hpt : 0 < 1-p := by linarith
  have htt : 0 < 1-t := by linarith
  have ha : 0 < (1-p)*t := mul_pos hpt ht
  have hb : 0 < p*(1-t) := mul_pos hp htt
  rw [← Real.log_le_log_iff ha (mul_pos hb (exp_pos _))]
  rw [Real.log_mul hb.ne' (exp_ne_zero _), Real.log_exp,
    Real.log_mul hpt.ne' ht.ne', Real.log_mul hp.ne' htt.ne']
  constructor <;> intro h <;> linarith

-- A supporting inequality for the exponential Brier curve.
def aTerm (eta p t : ℝ) := exp (eta*(p^2-t^2))
def bTerm (eta p t : ℝ) := exp (eta*((1-p)^2-(1-t)^2))
def support (eta p t : ℝ) := (1-p)*aTerm eta p t + p*bTerm eta p t

theorem bTerm_eq (eta p t : ℝ) : bTerm eta p t =
    aTerm eta p t * exp (2*eta*(t-p)) := by
  unfold aTerm bTerm
  rw [← exp_add]
  congr 1
  ring

theorem support_deriv (eta p t : ℝ) :
    HasDerivAt (support eta p) (2*eta*aTerm eta p t*
      (p*(1-t)*exp (2*eta*(t-p))-(1-p)*t)) t := by
  unfold support
  have h1 : HasDerivAt (fun u : ℝ => eta*(p^2-u^2)) (-2*eta*t) t := by
    convert ((hasDerivAt_const t (p^2)).sub ((hasDerivAt_id t).pow 2)).const_mul eta using 1
    simp; ring
  have hsub : HasDerivAt (fun u : ℝ => 1-u) (-1) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
  have h2 : HasDerivAt (fun u : ℝ => eta*((1-p)^2-(1-u)^2)) (2*eta*(1-t)) t := by
    convert ((hasDerivAt_const t ((1-p)^2)).sub (hsub.pow 2)).const_mul eta using 1
    simp; ring
  convert (h1.exp.const_mul (1-p)).add (h2.exp.const_mul p) using 1
  change 2*eta*aTerm eta p t*(p*(1-t)*exp (2*eta*(t-p))-(1-p)*t) =
    (1-p)*(aTerm eta p t*(-2*eta*t))+p*(bTerm eta p t*(2*eta*(1-t)))
  rw [bTerm_eq]
  ring

theorem support_le_one (eta p t : ℝ) (he : 0 < eta) (he' : eta ≤ 2)
    (hp : 0 < p) (hp' : p < 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    support eta p t ≤ 1 := by
  have hm := logitShift_mono eta he'
  have hpp : p ∈ Ioo (0:ℝ) 1 := ⟨hp,hp'⟩
  have hval : support eta p p = 1 := by
    simp [support,aTerm,bTerm]
  have hcont : Continuous (support eta p) :=
    continuous_iff_continuousAt.mpr (fun x => (support_deriv eta p x).continuousAt)
  have hdiff : Differentiable ℝ (support eta p) :=
    fun x => (support_deriv eta p x).differentiableAt
  by_cases htp : t ≤ p
  · have hmono : MonotoneOn (support eta p) (Icc 0 p) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont.continuousOn hdiff.differentiableOn
      intro x hx
      rw [interior_Icc] at hx
      rw [(support_deriv eta p x).deriv]
      have hxx : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1, hx.2.trans hp'⟩
      apply mul_nonneg (by unfold aTerm; positivity)
      exact sub_nonneg.mpr ((ratio_compare eta p x hp hp' hxx.1 hxx.2).mp
        (hm hxx hpp hx.2.le))
    rw [← hval]
    exact hmono ⟨ht,htp⟩ ⟨hp.le,le_rfl⟩ htp
  · have hanti : AntitoneOn (support eta p) (Icc p 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont.continuousOn hdiff.differentiableOn
      intro x hx
      rw [interior_Icc] at hx
      rw [(support_deriv eta p x).deriv]
      have hxx : x ∈ Ioo (0:ℝ) 1 := ⟨hp.trans hx.1,hx.2⟩
      apply mul_nonpos_of_nonneg_of_nonpos (by unfold aTerm; positivity)
      apply sub_nonpos.mpr
      have hh := hm hpp hxx hx.1.le
      have heq := (ratio_compare eta x p hxx.1 hxx.2 hp hp').mp hh
      have heq' := mul_le_mul_of_nonneg_right heq (exp_pos (2*eta*(x-p))).le
      have hex : exp (2*eta*(p-x))*exp (2*eta*(x-p)) = 1 := by
        rw [← exp_add]; convert exp_zero using 1 <;> ring
      rw [show x*(1-p)*exp (2*eta*(p-x))*exp (2*eta*(x-p)) = x*(1-p)*(exp (2*eta*(p-x))*exp (2*eta*(x-p))) by ring, hex, mul_one] at heq'
      nlinarith
    rw [← hval]
    exact hanti ⟨le_rfl,hp'.le⟩ ⟨by linarith,ht'⟩ (by linarith)

-- Exponentiated feasibility at zero allowance: both endpoint means are dominated.
theorem brier_mixability {ι : Type*} (s : Finset ι) (w q : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (hs : ∑ i ∈ s, w i = 1)
    (hq : ∀ i ∈ s, q i ∈ Icc (0:ℝ) 1) (eta : ℝ) (he : 0 < eta) (he' : eta ≤ 2) :
    ∃ p ∈ Icc (0:ℝ) 1,
      (∑ i ∈ s, w i * exp (-eta*(q i)^2)) ≤ exp (-eta*p^2) ∧
      (∑ i ∈ s, w i * exp (-eta*(1-q i)^2)) ≤ exp (-eta*(1-p)^2) := by
  classical
  let X := ∑ i ∈ s, w i * exp (-eta*(q i)^2)
  let Z := ∑ i ∈ s, w i * exp (-eta*(1-q i)^2)
  have exp_sq_le_one (z : ℝ) : exp (-eta*z^2) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    nlinarith [mul_nonneg he.le (sq_nonneg z)]
  have hX1 : X ≤ 1 := by
    calc
      X ≤ ∑ i ∈ s, w i * 1 := Finset.sum_le_sum (fun i hi =>
        mul_le_mul_of_nonneg_left (exp_sq_le_one (q i)) (hw i hi).le)
      _ = 1 := by simpa using hs
  have hZ1 : Z ≤ 1 := by
    calc
      Z ≤ ∑ i ∈ s, w i * 1 := Finset.sum_le_sum (fun i hi =>
        mul_le_mul_of_nonneg_left (exp_sq_le_one (1-q i)) (hw i hi).le)
      _ = 1 := by simpa using hs
  have hXmin : exp (-eta) ≤ X := by
    calc
      exp (-eta) = (∑ i ∈ s, w i) * exp (-eta) := by rw [hs, one_mul]
      _ = ∑ i ∈ s, w i * exp (-eta) := by rw [Finset.sum_mul]
      _ ≤ X := by
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left _ (hw i hi).le
        rw [Real.exp_le_exp]
        have h : (q i)^2 ≤ 1 := by
          nlinarith [(hq i hi).1,(hq i hi).2,
            mul_nonneg (hq i hi).1 (show 0 ≤ 1-q i by linarith [(hq i hi).2])]
        nlinarith [mul_nonneg he.le (show 0 ≤ 1-(q i)^2 by linarith)]
  have hXpos : 0 < X := (exp_pos _).trans_le hXmin
  let p := sqrt (-log X / eta)
  have hm0 : 0 ≤ -log X / eta := by
    apply div_nonneg _ he.le
    have hh := Real.log_nonpos hXpos.le hX1
    linarith
  have hm1 : -log X / eta ≤ 1 := by
    apply (div_le_iff₀ he).mpr
    have hh := Real.log_le_log (exp_pos _) hXmin
    rw [Real.log_exp] at hh
    linarith
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hp1 : p ≤ 1 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
  have hXp : exp (-eta*p^2) = X := by
    have hsq : p^2 = -log X / eta := Real.sq_sqrt hm0
    rw [hsq, show -eta * (-log X / eta) = log X by field_simp, Real.exp_log hXpos]
  refine ⟨p,⟨hp0,hp1⟩,le_of_eq hXp.symm,?_⟩
  change Z ≤ exp (-eta*(1-p)^2)
  rcases eq_or_lt_of_le hp0 with hpz | hpp
  · -- At p=0, positive weights and X=1 force each forecast to be zero.
    have hpz' : p = 0 := hpz.symm
    have hx : X = 1 := by rw [← hXp,hpz']; simp
    have hsum : ∑ i ∈ s, (w i - w i * exp (-eta*(q i)^2)) = 0 := by
      rw [Finset.sum_sub_distrib, hs]; change 1-X=0; rw [hx]; ring
    have hnon : ∀ i ∈ s, 0 ≤ w i - w i*exp (-eta*(q i)^2) := by
      intro i hi
      have hee := exp_sq_le_one (q i)
      nlinarith [mul_nonneg (hw i hi).le (show 0 ≤ 1-exp (-eta*(q i)^2) by linarith)]
    have hqzero : ∀ i ∈ s, q i = 0 := by
      intro i hi
      have hh := (Finset.sum_eq_zero_iff_of_nonneg hnon).1 hsum i hi
      have hh' : w i * (1-exp (-eta*(q i)^2)) = 0 := by linarith
      have hExp : exp (-eta*(q i)^2) = 1 := by
        rcases mul_eq_zero.mp hh' with h | h
        · exact False.elim ((hw i hi).ne' h)
        · linarith
      rw [← Real.exp_zero, Real.exp_eq_exp] at hExp
      have hsquare : (q i)^2 = 0 := by
        rcases mul_eq_zero.mp hExp with h | h
        · exact False.elim (he.ne' (by linarith))
        · exact h
      nlinarith
    rw [hpz']
    calc
      Z = ∑ i ∈ s, w i * exp (-eta*(1-0)^2) := by
        unfold Z
        apply Finset.sum_congr rfl
        intro i hi; rw [hqzero i hi]
      _ = exp (-eta*(1-0)^2) := by rw [← Finset.sum_mul, hs, one_mul]
      _ ≤ _ := le_rfl
  · rcases eq_or_lt_of_le hp1 with hpone | hp'
    · rw [hpone]; simpa using hZ1
    · have hsupport : ∑ i ∈ s, w i*support eta p (q i) ≤ 1 := by
        calc
          _ ≤ ∑ i ∈ s, w i*1 := Finset.sum_le_sum (fun i hi =>
            mul_le_mul_of_nonneg_left (support_le_one eta p (q i) he he' hpp hp'
              (hq i hi).1 (hq i hi).2) (hw i hi).le)
          _ = 1 := by simpa using hs
      have hA : (∑ i ∈ s, w i*aTerm eta p (q i)) = 1 := by
        unfold aTerm
        have h : ∑ i ∈ s, w i * exp (eta*(p^2-(q i)^2)) =
            exp (eta*p^2)*X := by
          unfold X
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          rw [← mul_assoc, mul_comm (exp (eta*p^2)) (w i),mul_assoc,← exp_add]
          congr 2; ring
        rw [h,← hXp,← exp_add]
        convert exp_zero using 1 <;> ring
      have hB : (∑ i ∈ s, w i*bTerm eta p (q i)) =
          exp (eta*(1-p)^2)*Z := by
        unfold bTerm Z
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [← mul_assoc, mul_comm (exp (eta*(1-p)^2)) (w i),mul_assoc,← exp_add]
        congr 2; ring
      have hsup : (∑ i ∈ s, w i * support eta p (q i)) =
          (1-p)*(∑ i ∈ s, w i*aTerm eta p (q i))+p*(∑ i ∈ s, w i*bTerm eta p (q i)) := by
        rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi; unfold support; ring
      rw [hsup,hA,hB] at hsupport
      have hbound : exp (eta*(1-p)^2)*Z ≤ 1 := by
        apply (mul_le_mul_left hpp).mp
        linarith
      rw [show -eta*(1-p)^2 = -(eta*(1-p)^2) by ring,Real.exp_neg,← one_div]
      exact (le_div_iff₀ (exp_pos _)).2 (by nlinarith)

end
end StrataTangent

open scoped BigOperators
open Finset Real
namespace Strata
noncomputable section

theorem mix_nonneg {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (w q : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (hsum : ∑ i ∈ s, w i = 1)
    (eta y : ℝ) (he : 0 < eta) : 0 ≤ mixLoss s w q eta y := by
  have hpos := partition_pos s hs w q hw eta y
  have hle : partition s w q eta y ≤ 1 := by
    unfold partition
    calc
      _ ≤ ∑ i ∈ s, w i * 1 := by
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left _ (hw i hi).le
        apply Real.exp_le_one_iff.mpr
        unfold loss
        nlinarith [mul_nonneg he.le (sq_nonneg (q i-y))]
      _ = 1 := by simpa using hsum
  unfold mixLoss
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hpos.le hle)) he.le

theorem exp_endpoint_implies_loss {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (w q : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i) (eta p y : ℝ) (he : 0 < eta)
    (h : partition s w q eta y ≤ exp (-eta*loss p y)) :
    loss p y ≤ mixLoss s w q eta y := by
  have hlog := Real.log_le_log (partition_pos s hs w q hw eta y) h
  rw [Real.log_exp] at hlog
  unfold mixLoss
  apply (le_div_iff₀ he).mpr
  linarith

-- Full Theorem 1, including existence, for a finite positive normalized mixture,
-- forecasts in [0,1], 0 < eta ≤ 2, and allowance b ≥ 0.
theorem theorem1 {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (w q : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (hsum : ∑ i ∈ s, w i = 1)
    (hq : ∀ i ∈ s, q i ∈ Set.Icc (0:ℝ) 1)
    (eta b : ℝ) (he : 0 < eta) (he' : eta ≤ 2) (hb : 0 ≤ b) :
    (∀ p ∈ Set.Icc (0:ℝ) 1,
      (∀ y ∈ Set.Icc (0:ℝ) 1, loss p y ≤ mixLoss s w q eta y + b) ↔
      (max 0 (1-sqrt (mixLoss s w q eta 1 + b)) ≤ p ∧
        p ≤ min 1 (sqrt (mixLoss s w q eta 0 + b)))) ∧
     max 0 (1-sqrt (mixLoss s w q eta 1 + b)) ≤
          min 1 (sqrt (mixLoss s w q eta 0 + b)) := by
  have h0 := mix_nonneg s hs w q hw hsum eta 0 he
  have h1 := mix_nonneg s hs w q hw hsum eta 1 he
  have hequiv : ∀ p ∈ Set.Icc (0:ℝ) 1,
      (∀ y ∈ Set.Icc (0:ℝ) 1, loss p y ≤ mixLoss s w q eta y + b) ↔
      (max 0 (1-sqrt (mixLoss s w q eta 1 + b)) ≤ p ∧
        p ≤ min 1 (sqrt (mixLoss s w q eta 0 + b))) := by
    intro p hp
    have h := endpoint_equivalence s hs w q hw eta p b he
    have h' := endpoint_interval p (mixLoss s w q eta 0+b) (mixLoss s w q eta 1+b)
      hp.1 hp.2 (add_nonneg h0 hb) (add_nonneg h1 hb)
    constructor
    · intro hh
      apply h'.mp
      exact h.mp (fun y hy hy' => hh y ⟨hy,hy'⟩)
    · intro hh y hy
      exact h.mpr (h'.mpr hh) y hy.1 hy.2
  refine ⟨hequiv,?_⟩
  obtain ⟨p,hp,hx,hz⟩ := StrataTangent.brier_mixability s w q hw hsum hq eta he he'
  have h0' : partition s w q eta 0 ≤ exp (-eta*loss p 0) := by simpa [partition,loss] using hx
  have h1' : partition s w q eta 1 ≤ exp (-eta*loss p 1) := by
    have hsq (x : ℝ) : (x-1)^2 = (1-x)^2 := by ring
    simpa [partition,loss,hsq] using hz
  have h0p := exp_endpoint_implies_loss s hs w q hw eta p 0 he h0'
  have h1p := exp_endpoint_implies_loss s hs w q hw eta p 1 he h1'
  have hAll := (endpoint_equivalence s hs w q hw eta p b he).mpr
    ⟨h0p.trans (by linarith),h1p.trans (by linarith)⟩
  have hBounds := (hequiv p hp).mp (fun y hy => hAll y hy.1 hy.2)
  exact hBounds.1.trans hBounds.2

-- Exact feasibility of the counterexample's chosen p for both outcomes.
theorem appendix_feasible :
    let p := sqrt example_m
    0 ≤ p ∧ p ≤ 1 ∧ loss p 0 ≤ example_m ∧ loss p 1 ≤ example_m := by
  dsimp
  have hx : 0 < (1+exp (-1))/2 := by positivity
  have hm : (1/4 : ℝ) ≤ example_m := by
    unfold example_m
    have hl := Real.log_le_sub_one_of_pos hx
    linarith [Real.exp_neg_one_lt_d9]
  have hm' : example_m ≤ 1 := by
    unfold example_m
    have he : exp (-1) ≤ (1+exp (-1))/2 := by
      have := (Real.exp_le_one_iff).mpr (show (-1 : ℝ) ≤ 0 by norm_num)
      linarith
    have hl := Real.log_le_log (Real.exp_pos _) he
    rw [Real.log_exp] at hl
    linarith
  have hsq := Real.sq_sqrt (show 0 ≤ example_m by linarith)
  have hp := Real.sqrt_nonneg example_m
  have hp1 : sqrt example_m ≤ 1 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
  have hp0 : (1/2 : ℝ) ≤ sqrt example_m := (Real.le_sqrt (by norm_num) (by linarith : 0 ≤ example_m)).mpr (by linarith)
  exact ⟨hp,hp1,by simp [loss,hsq],by unfold loss; nlinarith⟩

end
end Strata

#print axioms Strata.theorem1
#print axioms Strata.expected_loss_unique
#print axioms Strata.weighted_loss_identity
#print axioms Strata.credit_telescope
#print axioms Strata.path_penalty
#print axioms Strata.two_region_interval
#print axioms Strata.appendix_feasible
#print axioms Strata.counterexample_bound
