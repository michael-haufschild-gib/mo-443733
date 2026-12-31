import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Individual contour contributions of a double exponential

For the integral in https://mathoverflow.net/questions/443733, work with
real `0 < x < 1` and the principal logarithm on the upper half-plane in
the variable `v = 2^z`. Orient each contour from the higher ray to the
lower ray. The main results in the namespace `ResiduesAtInfinity` are

* `individual_contour_formula` for the local residue and Gamma integral series,
* `contour_limit_of_ends_independent` for variation of the path,
* `scaled_contour_limit`, `eventually_simple_pole` and `not_summable_contour_norm`
  for the behavior as the channel index tends to infinity.
-/

/-!
## The Euler integral at a complex rate

A positive real change of scale gives the formula on the positive axis.
Analytic continuation in the rate gives the right half-plane.
-/

section

open Complex Real MeasureTheory Set Filter
open scoped Topology
open scoped BigOperators

namespace ResiduesAtInfinity.Auxiliary

noncomputable section

/-- **The scaled Euler integral for a positive real rate.**  For `w > 0` real and `Re s > 0`,

```text
∫_0^∞ t^(s-1) e^(-w t) dt = Γ(s) w^(-s).
```

The complex-rate version follows by analytic continuation in the rate. -/
theorem integral_cpow_mul_exp_neg_real_mul_Ioi {s : ℂ} (hs : 0 < s.re) {w : ℝ} (hw : 0 < w) :
    (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-((w : ℂ) * t)))
      = Complex.Gamma s * (w : ℂ) ^ (-s) := by
  rw [Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hw]
  have harg : ((w : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hw.le]
    exact (Real.pi_ne_zero).symm
  rw [one_div, Complex.inv_cpow _ _ harg, ← Complex.cpow_neg]
  ring

/-! ## Convergence of the Euler integral -/

/-- The Euler integrand with a positive real rate is integrable on the half-line. -/
theorem integrableOn_rpow_mul_exp_neg_mul_Ioi {σ a : ℝ} (hσ : -1 < σ) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ σ * Real.exp (-(a * t))) (Ioi 0) := by
  have hbase : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ ((σ + 1) - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent (by linarith)
  have hbase' : IntegrableOn (fun x : ℝ => x ^ σ * Real.exp (-x)) (Ioi 0) := by
    refine hbase.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [add_sub_cancel_right]
    ring
  have hscale := (integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ => x ^ σ * Real.exp (-x)) 0 ha).mpr (by simpa using hbase')
  have hconst : IntegrableOn
      (fun t : ℝ => (a ^ σ)⁻¹ * ((a * t) ^ σ * Real.exp (-(a * t)))) (Ioi 0) :=
    hscale.const_mul _
  refine hconst.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have ht0 : (0 : ℝ) < t := ht
  show (a ^ σ)⁻¹ * ((a * t) ^ σ * Real.exp (-(a * t))) = t ^ σ * Real.exp (-(a * t))
  rw [Real.mul_rpow ha.le ht0.le]
  field_simp

/-- **Convergence of the complex-rate Euler integral.**  For `Re s > 0` and `Re w > 0` the
integrand `t^(s-1) e^(-w t)` is integrable on the half-line. -/
theorem integrableOn_cpow_mul_exp_neg_mul_Ioi {s w : ℂ} (hs : 0 < s.re) (hw : 0 < w.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(w * t))) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(w * t))) (volume.restrict (Ioi 0)) := by
    refine ((continuousOn_of_forall_continuousAt fun t ht => ?_).aestronglyMeasurable
      measurableSet_Ioi)
    have ht0 : (0 : ℝ) < t := ht
    exact (Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr (ne_of_gt ht0))).mul
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal).neg).continuousAt)
  have hdom : IntegrableOn (fun t : ℝ => t ^ (s.re - 1) * Real.exp (-(w.re * t))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) hw
  refine Integrable.mono' hdom hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : (0 : ℝ) < t := ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
  have hexp : ‖Complex.exp (-(w * t))‖ = Real.exp (-(w.re * t)) := by
    rw [Complex.norm_exp]
    congr 1
    simp
  rw [hexp, Complex.sub_re, Complex.one_re]

/-! ## Holomorphy in the rate and the complex-rate Euler integral -/

theorem aestronglyMeasurable_cpow_mul_exp (s w : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(w * t)))
      (volume.restrict (Ioi 0)) := by
  refine ((continuousOn_of_forall_continuousAt fun t ht => ?_).aestronglyMeasurable
    measurableSet_Ioi)
  have ht0 : (0 : ℝ) < t := ht
  exact (Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr (ne_of_gt ht0))).mul
    ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal).neg).continuousAt)

/-- The `w`-derivative of the Euler integrand. -/
theorem hasDerivAt_cpow_mul_exp (s w : ℂ) (t : ℝ) :
    HasDerivAt (fun v : ℂ => (t : ℂ) ^ (s - 1) * Complex.exp (-(v * t)))
      ((t : ℂ) ^ (s - 1) * (Complex.exp (-(w * t)) * -(t : ℂ))) w := by
  have h0 : HasDerivAt (fun v : ℂ => (-(t : ℂ)) * v) (-(t : ℂ)) w := by
    simpa using (hasDerivAt_id w).const_mul (-(t : ℂ))
  have hlin : HasDerivAt (fun v : ℂ => -(v * (t : ℂ))) (-(t : ℂ)) w := by
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards with v
    ring
  exact (hlin.cexp).const_mul ((t : ℂ) ^ (s - 1))

/-- **The Euler integral is holomorphic in the rate.**  On the open right half-plane the integral
`∫_0^∞ t^(s-1) e^(-w t) dt` is complex differentiable in `w`. -/
theorem hasDerivAt_integral_cpow_mul_exp {s w₀ : ℂ} (hs : 0 < s.re) (hw : 0 < w₀.re) :
    HasDerivAt (fun w : ℂ => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-(w * t)))
      (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * (Complex.exp (-(w₀ * t)) * -(t : ℂ))) w₀ := by
  set a : ℝ := w₀.re / 2 with ha
  have ha0 : 0 < a := by positivity
  set ε : ℝ := w₀.re / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hball : ∀ w ∈ Metric.ball w₀ ε, a ≤ w.re := by
    intro w hw'
    have hdist : ‖w - w₀‖ < ε := by
      rwa [Metric.mem_ball, dist_eq_norm] at hw'
    have hre : |(w - w₀).re| ≤ ‖w - w₀‖ := Complex.abs_re_le_norm _
    simp only [Complex.sub_re] at hre
    have : w₀.re - w.re ≤ ε := by
      have h1 : -(w - w₀).re ≤ |(w - w₀).re| := neg_le_abs _
      simp only [Complex.sub_re] at h1
      linarith
    simp only [ha, hε] at *
    linarith
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound :=
      fun t : ℝ => t ^ s.re * Real.exp (-(a * t)))
    (F := fun w : ℂ => fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(w * t)))
    (F' := fun w : ℂ => fun t : ℝ => (t : ℂ) ^ (s - 1) * (Complex.exp (-(w * t)) * -(t : ℂ)))
    (Metric.ball_mem_nhds w₀ hε0)
    (Eventually.of_forall fun w => aestronglyMeasurable_cpow_mul_exp s w)
    (integrableOn_cpow_mul_exp_neg_mul_Ioi hs hw) ?_ ?_ ?_ ?_).2
  · refine ((continuousOn_of_forall_continuousAt fun t ht => ?_).aestronglyMeasurable
      measurableSet_Ioi)
    have ht0 : (0 : ℝ) < t := ht
    exact (Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr (ne_of_gt ht0))).mul
      (((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal).neg).mul
        (continuous_neg.comp Complex.continuous_ofReal)).continuousAt)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw'
    have ht0 : (0 : ℝ) < t := ht
    have hre : a ≤ w.re := hball w hw'
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, norm_mul, norm_neg,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, Complex.norm_exp]
    have hsim : (-(w * (t : ℂ))).re = -(w.re * t) := by simp
    rw [hsim, Complex.sub_re, Complex.one_re]
    rw [mul_comm (Real.exp (-(w.re * t))) t]
    have hexp : Real.exp (-(w.re * t)) ≤ Real.exp (-(a * t)) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith
    have hsplit : t ^ (s.re - 1) * t = t ^ s.re := by
      have hone : t ^ (s.re - 1) * t ^ (1 : ℝ) = t ^ (s.re - 1 + 1) :=
        (Real.rpow_add ht0 _ _).symm
      rw [Real.rpow_one] at hone
      rw [hone]
      congr 1
      ring
    calc t ^ (s.re - 1) * (t * Real.exp (-(w.re * t)))
        = (t ^ (s.re - 1) * t) * Real.exp (-(w.re * t)) := by ring
      _ = t ^ s.re * Real.exp (-(w.re * t)) := by rw [hsplit]
      _ ≤ t ^ s.re * Real.exp (-(a * t)) := by
          exact mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg ht0.le _)
  · have := integrableOn_rpow_mul_exp_neg_mul_Ioi (σ := s.re) (a := a) (by linarith) ha0
    exact this
  · filter_upwards with t w _
    exact hasDerivAt_cpow_mul_exp s w t

/-- The Euler integral is holomorphic on the open right half-plane. -/
theorem differentiableOn_integral_cpow_mul_exp {s : ℂ} (hs : 0 < s.re) :
    DifferentiableOn ℂ
      (fun w : ℂ => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-(w * t)))
      {w : ℂ | 0 < w.re} :=
  fun _ hw => ((hasDerivAt_integral_cpow_mul_exp hs hw).differentiableAt).differentiableWithinAt

/-- **The Euler integral for a complex rate.**  For `Re s > 0` and `Re w > 0`,

```text
∫_0^∞ t^(s-1) e^(-w t) dt = Γ(s) w^(-s).
```

Both sides are holomorphic on the right half-plane and agree on the positive reals, which
accumulate there, so the identity theorem propagates the real-rate case. -/
theorem integral_cpow_mul_exp_neg_mul_Ioi {s w : ℂ} (hs : 0 < s.re) (hw : 0 < w.re) :
    (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-(w * t)))
      = Complex.Gamma s * w ^ (-s) := by
  classical
  set U : Set ℂ := {v : ℂ | 0 < v.re} with hU
  have hUopen : IsOpen U := continuous_re.isOpen_preimage _ isOpen_Ioi
  have hUconv : Convex ℝ U := convex_halfSpace_re_gt 0
  have hUconn : IsPreconnected U := hUconv.isPreconnected
  set F : ℂ → ℂ := fun v => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-(v * t)) with hF
  set G : ℂ → ℂ := fun v => Complex.Gamma s * v ^ (-s) with hG
  have hFa : AnalyticOnNhd ℂ F U :=
    (differentiableOn_integral_cpow_mul_exp hs).analyticOnNhd hUopen
  have hGa : AnalyticOnNhd ℂ G U := by
    refine DifferentiableOn.analyticOnNhd (fun v hv => ?_) hUopen
    have hslit : v ∈ Complex.slitPlane := Or.inl hv
    have hcp : DifferentiableAt ℂ (fun v : ℂ => v ^ (-s)) v :=
      (differentiableAt_id).cpow_const hslit
    exact (hcp.const_mul (Complex.Gamma s)).differentiableWithinAt
  have hone : (1 : ℂ) ∈ U := by
    simp [hU]
  have hreal : ∀ x : ℝ, 0 < x → F (x : ℂ) = G (x : ℂ) := by
    intro x hx
    rw [hF, hG]
    exact integral_cpow_mul_exp_neg_real_mul_Ioi hs hx
  have htend : Filter.Tendsto (fun n : ℕ => ((1 + 1 / (n + 1 : ℝ) : ℝ) : ℂ)) atTop
      (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hR : Filter.Tendsto (fun n : ℕ => (1 + 1 / (n + 1 : ℝ))) atTop (𝓝 ((1 : ℝ) + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at hR
      have hc := (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hR
      simpa [Function.comp_def] using hc
    · filter_upwards with n
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro hcon
      have hcast : (1 : ℝ) + 1 / (n + 1 : ℝ) = 1 := by exact_mod_cast hcon
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      linarith
  have hfreq : ∃ᶠ v in 𝓝[≠] (1 : ℂ), F v = G v := by
    refine htend.frequently (Filter.Eventually.frequently ?_)
    filter_upwards with n
    refine hreal _ ?_
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    linarith
  have heq := hFa.eqOn_of_preconnected_of_frequently_eq hGa hUconn hone hfreq
  exact heq hw

end

end ResiduesAtInfinity.Auxiliary
end

/-!
## Cosecant integrals as sums of ordinary residues

On the upper half-plane the cosecant has an odd-frequency expansion.
For a parametrized curve `z`, absorb the differential and the other factors
of the integrand into `w`. One integrable geometric majorant suffices to
integrate the expansion, even if the path approaches the real axis.
The exponential transform of the same weighted path, divided by `1 + exp s`,
has the resulting coefficients as its ordinary residues.
-/

section

open MeasureTheory Filter Complex
open scoped Real Topology
noncomputable section

namespace ResiduesAtInfinity

/-- The upper zeros of `1 + exp s`, listed in increasing order of height. -/
def pole (m : ℕ) : ℂ := (↑((2 * (m : ℝ) + 1) * Real.pi) : ℂ) * I

/-- The exponential appearing in the odd Fourier modes of the cosecant. -/
def phase (z : ℂ) : ℂ := exp ((π * z) * I)

private theorem pole_split (m : ℕ) :
    pole m = π * I + (m : ℂ) * (2 * π * I) := by
  unfold pole
  push_cast
  ring

theorem exp_pole (m : ℕ) : exp (pole m) = -1 := by
  rw [pole_split, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I,
    Complex.exp_two_pi_mul_I, one_pow, mul_one]

private theorem mode (m : ℕ) (z : ℂ) :
    exp (pole m * z) = phase z * (phase z ^ 2) ^ m := by
  have he : pole m * z = (π * z) * I + (m : ℂ) * (2 * ((π * z) * I)) := by
    rw [pole_split]
    ring
  rw [he, Complex.exp_add, Complex.exp_nat_mul, two_mul, Complex.exp_add, pow_two]
  rfl

theorem geometric_ratio {z : ℂ} (hz : 0 < z.im) : ‖phase z ^ 2‖ < 1 := by
  rw [norm_pow]
  refine pow_lt_one₀ (norm_nonneg _) ?_ (by decide)
  rw [phase, Complex.norm_exp, Real.exp_lt_one_iff]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, mul_one, zero_sub]
  exact neg_lt_zero.mpr (mul_pos Real.pi_pos hz)

private theorem cosecant (z w : ℂ) :
    w / (2 * I * sin (π * z)) = -(w * phase z) * (1 - phase z ^ 2)⁻¹ := by
  have hq : phase z ≠ 0 := Complex.exp_ne_zero _
  have hs : 2 * I * sin (π * z) = phase z - (phase z)⁻¹ := by
    rw [Complex.sin, neg_mul, Complex.exp_neg]
    change 2 * I * (((phase z)⁻¹ - phase z) * I / 2) = _
    calc
      _ = ((phase z)⁻¹ - phase z) * I ^ 2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hd : phase z - (phase z)⁻¹ = -(1 - phase z ^ 2) / phase z := by
    field_simp
    ring
  rw [hs, hd, div_div_eq_mul_div, div_neg, div_eq_mul_inv, neg_mul]

private theorem hasSum_modes {z : ℂ} (hz : 0 < z.im) (w : ℂ) :
    HasSum (fun m => -(w * exp (pole m * z))) (w / (2 * I * sin (π * z))) := by
  rw [cosecant]
  refine ((hasSum_geometric_of_norm_lt_one (geometric_ratio hz)).mul_left (-(w * phase z))).congr_fun ?_
  intro m
  rw [mode, ← mul_assoc, neg_mul]

/-- Exact sum of the absolute values of the modes. -/
def majorant (z w : ℂ) : ℝ := ‖w * phase z‖ / (1 - ‖phase z ^ 2‖)

private theorem hasSum_norm_modes {z : ℂ} (hz : 0 < z.im) (w : ℂ) :
    HasSum (fun m => ‖-(w * exp (pole m * z))‖) (majorant z w) := by
  rw [majorant, div_eq_mul_inv]
  refine ((hasSum_geometric_of_lt_one (norm_nonneg _) (geometric_ratio hz)).mul_left
    ‖w * phase z‖).congr_fun ?_
  intro m
  rw [norm_neg, mode, ← mul_assoc, norm_mul (w * phase z), norm_pow (phase z ^ 2)]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {z w : α → ℂ}

/-- Exponential transform of the parametrized, weighted curve. -/
def transform (μ : Measure α) (z w : α → ℂ) (s : ℂ) : ℂ :=
  ∫ y, w y * exp (s * z y) ∂μ

/-- Integrating the odd modes requires no uniform lower bound on the height. -/
theorem hasSum_cosecant (hz : Measurable z) (hw : Measurable w)
    (hpos : ∀ᵐ y ∂μ, 0 < (z y).im)
    (hint : Integrable (fun y => majorant (z y) (w y)) μ) :
    HasSum (fun m => -transform μ z w (pole m))
      (∫ y, w y / (2 * I * sin (π * z y)) ∂μ) := by
  let F (m : ℕ) (y : α) := -(w y * exp (pole m * z y))
  have hs : HasSum (fun m => ∫ y, F m y ∂μ)
      (∫ y, w y / (2 * I * sin (π * z y)) ∂μ) := by
    refine hasSum_integral_of_dominated_convergence (F := F) (fun m y => ‖F m y‖)
      (fun m => (hw.mul (hz.const_mul (pole m)).cexp).neg.aestronglyMeasurable)
      (fun _ => ae_of_all _ fun _ => le_refl _) ?_ ?_ ?_
    · exact hpos.mono fun y hy => (hasSum_norm_modes hy (w y)).summable
    · exact hint.congr (hpos.mono fun y hy => (hasSum_norm_modes hy (w y)).tsum_eq.symm)
    · exact hpos.mono fun y hy => hasSum_modes hy (w y)
  exact hs.congr_fun fun m => (integral_neg (μ := μ) (fun y => w y * exp (pole m * z y))).symm

private def strip : Set ℂ := {s | |s.re| < 1 ∧ 0 < s.im}

private theorem open_strip : IsOpen strip :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_im)

private theorem pole_mem (m : ℕ) : pole m ∈ strip := by
  simp only [strip, Set.mem_setOf_eq, pole, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    sub_zero, add_zero, mul_one, abs_zero]
  constructor <;> positivity

private theorem norm_bound {s v : ℂ} (hs : s ∈ strip) (hv : 0 < v.im) :
    ‖exp (s * v)‖ ≤ Real.exp ‖v‖ := by
  rw [Complex.norm_exp, Real.exp_le_exp, Complex.mul_re]
  calc
    _ ≤ s.re * v.re := sub_le_self _ (mul_nonneg hs.2.le hv.le)
    _ ≤ |s.re * v.re| := le_abs_self _
    _ = |s.re| * |v.re| := abs_mul _ _
    _ ≤ |v.re| := mul_le_of_le_one_left (abs_nonneg _) hs.1.le
    _ ≤ _ := Complex.abs_re_le_norm _

private theorem differentiable_transform (hz : Measurable z) (hw : Measurable w)
    (hpos : ∀ᵐ y ∂μ, 0 < (z y).im)
    (hzero : Integrable (fun y => ‖w y‖ * Real.exp ‖z y‖) μ)
    (hone : Integrable (fun y => ‖w y‖ * (Real.exp ‖z y‖ * ‖z y‖)) μ)
    {s : ℂ} (hs : s ∈ strip) : DifferentiableAt ℂ (transform μ z w) s := by
  let F (v : ℂ) (y : α) := w y * exp (v * z y)
  let D (v : ℂ) (y : α) := w y * (exp (v * z y) * z y)
  have hFm (v) : Measurable (F v) := hw.mul (hz.const_mul v).cexp
  have hFi : Integrable (F s) μ := by
    refine hzero.mono' (hFm s).aestronglyMeasurable (hpos.mono ?_)
    intro y hy
    dsimp only [F]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_bound hs hy) (norm_nonneg _)
  have hD : ∀ᵐ y ∂μ, ∀ v ∈ strip,
      ‖D v y‖ ≤ ‖w y‖ * (Real.exp ‖z y‖ * ‖z y‖) := by
    refine hpos.mono ?_
    intro y hy v hv
    dsimp only [D]
    rw [norm_mul, norm_mul (exp _)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (norm_bound hv hy) (norm_nonneg _)) (norm_nonneg _)
  have hd (y : α) (v : ℂ) (_ : v ∈ strip) : HasDerivAt (F · y) (D v y) v := by
    simpa only [one_mul] using (((hasDerivAt_id' v).mul_const (z y)).cexp.const_mul (w y))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (open_strip.mem_nhds hs) (Eventually.of_forall fun v => (hFm v).aestronglyMeasurable)
    hFi (hw.mul ((hz.const_mul s).cexp.mul hz)).aestronglyMeasurable hD hone
    (ae_of_all _ hd)).2.differentiableAt

/-- The weighted exponential transform is analytic near each odd frequency. -/
theorem analyticAt_pole (hz : Measurable z) (hw : Measurable w)
    (hpos : ∀ᵐ y ∂μ, 0 < (z y).im)
    (hzero : Integrable (fun y => ‖w y‖ * Real.exp ‖z y‖) μ)
    (hone : Integrable (fun y => ‖w y‖ * (Real.exp ‖z y‖ * ‖z y‖)) μ)
    (m : ℕ) : AnalyticAt ℂ (transform μ z w) (pole m) := by
  have h : DifferentiableOn ℂ (transform μ z w) strip :=
    fun _ hs => (differentiable_transform hz hw hpos hzero hone hs).differentiableWithinAt
  exact h.analyticOnNhd open_strip _ (pole_mem m)

/-- Multiplication by the linear factor recovers the coefficient used in the sum.
If the coefficient is zero the apparent pole is removable. -/
theorem residue_limit (hz : Measurable z) (hw : Measurable w)
    (hpos : ∀ᵐ y ∂μ, 0 < (z y).im)
    (hzero : Integrable (fun y => ‖w y‖ * Real.exp ‖z y‖) μ)
    (hone : Integrable (fun y => ‖w y‖ * (Real.exp ‖z y‖ * ‖z y‖)) μ)
    (m : ℕ) :
    Tendsto (fun s => (s - pole m) * (transform μ z w s / (1 + exp s))) (𝓝[≠] (pole m))
      (𝓝 (-transform μ z w (pole m))) := by
  have h := (differentiable_transform hz hw hpos hzero hone (pole_mem m)).continuousAt
  have hd : HasDerivAt (fun s => 1 + exp s) (-1) (pole m) := by
    simpa only [exp_pole] using (Complex.hasDerivAt_exp (pole m)).const_add 1
  have ht := (h.tendsto.mono_left (nhdsWithin_le_nhds (s := {pole m}ᶜ))).div
    hd.tendsto_slope (neg_ne_zero.mpr one_ne_zero)
  rw [div_neg, div_eq_mul_inv (transform μ z w (pole m)) (1 : ℂ), inv_one, mul_one] at ht
  refine ht.congr' (Eventually.of_forall ?_)
  intro s
  rw [Pi.div_apply, slope_def_field, exp_pole, add_neg_cancel, sub_zero, div_div_eq_mul_div]
  ring

end ResiduesAtInfinity
end
end

/-!
## Individual contours for the iterated exponential

For `x = exp (-t)`, use the principal sheet `z = log v / log 2`.
In the v-plane the ends of the chosen path are horizontal rays with
positive heights. They can lie in different decay regions of
`exp (-t * exp (log 2 * v))`. The ordinary poles in the transform
variable recover the integral of this single path, with its orientation.
-/

section

open Complex Set MeasureTheory Filter
open scoped Real Topology
noncomputable section

namespace ResiduesAtInfinity

local notation "c" => Real.log 2
private theorem hc : 0 < c := Real.log_pos one_lt_two
private theorem hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'

/-- Principal inverse of the inner exponential. -/
def sheet (v : ℂ) := log v / (c : ℂ)

/-- The original numerator expressed in the inner variable. -/
def envelope (t : ℝ) (v : ℂ) := exp (-(t : ℂ) * exp (c * v))

/-- The exponential numerator times the change-of-variable factor. -/
def pull (t : ℝ) (v : ℂ) := exp (-(t : ℂ) * exp (c * v)) / (c * v)

/-- Horizontal ray with coordinate increasing to the right. -/
def ray (a u : ℝ) : ℂ := u + (a : ℂ) * I

/-- The vertical segment is parametrized upwards, with real part one. -/
def seam (u : ℝ) : ℂ := 1 + (u : ℂ) * I

private theorem ray_re (a u : ℝ) : (ray a u).re = u := by simp [ray]
private theorem ray_im (a u : ℝ) : (ray a u).im = a := by simp [ray]
private theorem seam_re (u : ℝ) : (seam u).re = 1 := by simp [seam]
private theorem seam_im (u : ℝ) : (seam u).im = u := by simp [seam]

/-- The integrand in the original variable, before division by the sine. -/
theorem pull_eq (t : ℝ) {v : ℂ} (hv : v ≠ 0) :
    pull t v = (↑(Real.exp (-t)) : ℂ) ^ ((2 : ℂ) ^ ((2 : ℂ) ^ sheet v)) / (c * v) := by
  have hx : (↑(Real.exp (-t)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have ht : log (2 : ℂ) = (c : ℂ) := by
    simpa only [Complex.ofReal_ofNat] using
      (Complex.ofReal_log (show (0 : ℝ) ≤ 2 by norm_num)).symm
  have he : (2 : ℂ) ^ sheet v = v := by
    rw [Complex.cpow_def_of_ne_zero two_ne_zero, ht, sheet, mul_div_cancel₀ _ hc',
      Complex.exp_log hv]
  rw [he, Complex.cpow_def_of_ne_zero hx, ← Complex.ofReal_log (Real.exp_pos _).le,
    Real.log_exp, Complex.ofReal_neg, Complex.cpow_def_of_ne_zero two_ne_zero, ht]
  rfl

private theorem sheet_deriv {v : ℝ → ℂ} {u : ℝ} {d : ℂ} (h : HasDerivAt v d u)
    (hr : 0 < (v u).re) :
    HasDerivAt (fun r => sheet (v r)) (d / (c * v u)) u := by
  have hm := Complex.mem_slitPlane_iff.mpr (Or.inl hr)
  simpa only [sheet, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]
    using! (((Complex.hasDerivAt_log hm).comp u h).div_const (c : ℂ))

theorem ray_deriv (a : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun r => sheet (ray a r)) (1 / (c * ray a u)) u := by
  refine sheet_deriv ?_ (by rwa [ray_re])
  simpa only [ray, Complex.ofReal_one] using!
    ((hasDerivAt_id' u).ofReal_comp.add_const ((a : ℂ) * I))

theorem seam_deriv (u : ℝ) :
    HasDerivAt (fun r => sheet (seam r)) (I / (c * seam u)) u := by
  refine sheet_deriv ?_ (by rw [seam_re]; norm_num)
  simpa only [seam, Complex.ofReal_one, one_mul] using!
    (((hasDerivAt_id' u).ofReal_comp.mul_const I).const_add 1)

private theorem sheet_im_pos {v : ℂ} (hi : 0 < v.im) : 0 < (sheet v).im := by
  have hp : 0 < v.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hi.le)
    (fun e => hi.ne' (Complex.arg_eq_zero_iff.mp e.symm).2)
  rw [sheet, Complex.div_ofReal_im, Complex.log_im]
  exact div_pos hp hc

/-- The loss from the nearly real end of a ray is cancelled by its differential. -/
private theorem height_bound {v : ℂ} (hi : 0 < v.im) :
    v.im ≤ (c * ‖v‖) * (sheet v).im := by
  rw [sheet, Complex.div_ofReal_im, Complex.log_im]
  calc
    v.im = ‖v‖ * Real.sin v.arg := (Complex.norm_mul_sin_arg v).symm
    _ ≤ ‖v‖ * v.arg := mul_le_mul_of_nonneg_left
      (Real.sin_le (Complex.arg_nonneg_iff.mpr hi.le)) (norm_nonneg _)
    _ = _ := by have h := hc; field_simp

private theorem majorant_le {z : ℂ} (hz : 0 < z.im) (w : ℂ) :
    majorant z w ≤ ‖w‖ / (π * z.im) := by
  have hx := mul_pos Real.pi_pos hz
  have hq : ‖phase z‖ = Real.exp (-(π * z.im)) := by
    simp [phase, Complex.norm_exp]
  have h0 := Real.exp_pos (-(π * z.im))
  have h1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.le)
  have he : Real.exp (-(π * z.im)) * Real.exp (π * z.im) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hb : ‖phase z‖ * (π * z.im) ≤ 1 - ‖phase z ^ 2‖ := by
    rw [norm_pow, hq]
    nlinarith only [he, mul_le_mul_of_nonneg_left (Real.add_one_le_exp (π * z.im)) h0.le,
      mul_le_mul_of_nonneg_left h1 h0.le]
  rw [majorant, norm_mul, div_le_div_iff₀ (sub_pos.mpr (geometric_ratio hz)) hx, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

private theorem ray_norm {a u : ℝ} (ha : 0 < a) (hu : 1 ≤ u) :
    1 ≤ ‖ray a u‖ ∧ ‖ray a u‖ ≤ (1+a) * u := by
  constructor
  · exact hu.trans (by simpa only [ray_re] using Complex.re_le_norm (ray a u))
  · refine (norm_add_le (u : ℂ) ((a : ℂ) * I)).trans ?_
    rw [norm_mul, Complex.norm_of_nonneg (by linarith : 0 ≤ u), Complex.norm_of_nonneg ha.le,
      Complex.norm_I, mul_one]
    linarith only [le_mul_of_one_le_right ha.le hu]

private def growth (a : ℝ) := (1 + a + π) / c

private theorem sheet_bound {a u : ℝ} (ha : 0 < a) (hu : 1 ≤ u) :
    ‖sheet (ray a u)‖ ≤ growth a * u := by
  obtain ⟨hlo,hhi⟩ := ray_norm ha hu
  have h := Complex.norm_le_abs_re_add_abs_im (log (ray a u))
  rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg hlo)] at h
  rw [sheet, norm_div, Complex.norm_of_nonneg hc.le, growth, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hc.le
  linarith only [h, Real.log_le_self (norm_nonneg (ray a u)), hhi,
    Complex.abs_arg_le_pi (ray a u), le_mul_of_one_le_right Real.pi_pos.le hu]

private def decay (t a u : ℝ) : ℝ := -(t * Real.cos (c * a)) * Real.exp (c * u)

/-- Exact decay on a horizontal ray. -/
theorem norm_envelope_ray (t a u : ℝ) :
    ‖envelope t (ray a u)‖ = Real.exp (-(t * Real.cos (c * a)) * Real.exp (c * u)) := by
  rw [envelope, Complex.norm_exp]
  congr 1
  rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul, Complex.exp_re, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, ray_re, ray_im]
  ring

private theorem norm_pull_ray (t a u : ℝ) :
    ‖pull t (ray a u)‖ = Real.exp (decay t a u) / (c * ‖ray a u‖) := by
  rw [pull, norm_div, norm_mul (c : ℂ), Complex.norm_of_nonneg hc.le]
  exact congrArg (· / (c * ‖ray a u‖)) (norm_envelope_ray t a u)

private def tailMeasure : Measure ℝ := volume.restrict (Ici 1)

private theorem on_tail : ∀ᵐ u ∂tailMeasure, 1 ≤ u :=
  ae_restrict_mem measurableSet_Ici

/-- A negative exponential dominates every linear term, with an explicit
integrable exponential bound obtained by completing a square. -/
private theorem integrable_decay {t a : ℝ} (ht : 0 < t) (ha : 0 < Real.cos (c * a))
    (K : ℝ) : Integrable (fun u => Real.exp (decay t a u + K * u)) tailMeasure := by
  let d := t * Real.cos (c * a)
  have hd : 0 < d := mul_pos ht ha
  have hc0 := hc
  have hbase : Integrable (fun u => Real.exp (-1 * u)) tailMeasure :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_Ioi (by norm_num) 1)
  refine (hbase.const_mul (Real.exp ((K + 1)^2 / (d * c^2)))).mono'
    (by unfold decay; fun_prop) (on_tail.mono ?_)
  intro u hu
  have hu0 : 0 < u := by linarith only [hu]
  have hx : 0 ≤ c * u / 2 := by positivity
  have hsq : (c * u / 2)^2 ≤ Real.exp (c * u) := by
    have h := Real.add_one_le_exp (c * u / 2)
    have hle : c * u / 2 ≤ Real.exp (c * u / 2) := by linarith only [h]
    rw [pow_two]
    refine (mul_self_le_mul_self hx hle).trans ?_
    rw [← Real.exp_add, show c * u / 2 + c * u / 2 = c * u by ring]
  have hquad : -d * (c * u / 2)^2 + (K + 1) * u ≤ (K + 1)^2 / (d * c^2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (K + 1 - d * c^2 * u / 2)]
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp]
  change -d * Real.exp (c * u) + K * u ≤ _
  linarith only [hquad, mul_le_mul_of_nonneg_left hsq hd.le]

/-- The numerator alone is integrable along every rightward decay ray. -/
theorem integrable_envelope_ray {t a : ℝ} (ht : 0 < t) (hcos : 0 < Real.cos (c * a)) :
    IntegrableOn (fun u => envelope t (ray a u)) (Ici (1 : ℝ)) := by
  refine (integrable_decay ht hcos 0).mono' (by unfold envelope ray; fun_prop) ?_
  exact ae_of_all _ fun u => by rw [norm_envelope_ray, zero_mul, add_zero, decay]

private theorem ray_integrable_majorant {t a : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hcos : 0 < Real.cos (c * a)) :
    Integrable (fun u => majorant (sheet (ray a u)) (pull t (ray a u))) tailMeasure := by
  refine ((integrable_decay ht hcos 0).div_const (π * a)).mono'
    (by
      apply Measurable.aestronglyMeasurable
      unfold majorant phase sheet pull ray
      fun_prop) (on_tail.mono ?_)
  intro u hu
  have hi : 0 < (ray a u).im := by rwa [ray_im]
  have hp := sheet_im_pos hi
  have hn : 0 ≤ majorant (sheet (ray a u)) (pull t (ray a u)) :=
    div_nonneg (norm_nonneg _) (sub_pos.mpr (geometric_ratio hp)).le
  rw [Real.norm_eq_abs, abs_of_nonneg hn, zero_mul, add_zero]
  refine (majorant_le hp _).trans ?_
  rw [norm_pull_ray, div_div]
  refine div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos Real.pi_pos ha) ?_
  have hv := height_bound hi
  rw [ray_im] at hv
  linarith only [mul_le_mul_of_nonneg_left hv Real.pi_pos.le]

private theorem ray_decay_bound {a u : ℝ} (ha : 0 < a) (hu : 1 ≤ u) (t : ℝ) :
    ‖pull t (ray a u)‖ ≤ Real.exp (decay t a u) / c := by
  rw [norm_pull_ray]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le hc
    (le_mul_of_one_le_right hc.le (ray_norm ha hu).1)

private theorem ray_integrable_exp {t a : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hcos : 0 < Real.cos (c * a)) :
    Integrable (fun u => ‖pull t (ray a u)‖ * Real.exp ‖sheet (ray a u)‖) tailMeasure := by
  refine ((integrable_decay ht hcos (growth a)).div_const c).mono'
    (by unfold pull sheet ray; fun_prop) (on_tail.mono ?_)
  intro u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le),
    Real.exp_add, ← div_mul_eq_mul_div]
  exact mul_le_mul (ray_decay_bound ha hu t) (Real.exp_le_exp.mpr (sheet_bound ha hu))
    (Real.exp_pos _).le (div_nonneg (Real.exp_pos _).le hc.le)

private theorem ray_integrable_moment {t a : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hcos : 0 < Real.cos (c * a)) :
    Integrable (fun u => ‖pull t (ray a u)‖ *
      (Real.exp ‖sheet (ray a u)‖ * ‖sheet (ray a u)‖)) tailMeasure := by
  refine ((integrable_decay ht hcos (growth a + growth a)).div_const c).mono'
    (by unfold pull sheet ray; fun_prop) (on_tail.mono ?_)
  intro u hu
  have hs := Real.exp_le_exp.mpr (sheet_bound ha hu)
  have hx : ‖sheet (ray a u)‖ ≤ Real.exp (growth a * u) := by
    linarith only [hs, Real.add_one_le_exp ‖sheet (ray a u)‖]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), add_mul, Real.exp_add,
    Real.exp_add, ← div_mul_eq_mul_div]
  exact mul_le_mul (ray_decay_bound ha hu t)
    (mul_le_mul hs hx (norm_nonneg _) (Real.exp_pos _).le) (by positivity)
    (div_nonneg (Real.exp_pos _).le hc.le)

/-- Ordinary residues of `F(s)/(1 + exp s)` at the upper odd frequencies sum to
the specified value. The limit also covers a removable singularity. -/
def ResidueExpansion (F : ℂ → ℂ) (value : ℂ) : Prop :=
  HasSum (fun m => -F (pole m)) value ∧
    ∀ m, AnalyticAt ℂ F (pole m) ∧
      Tendsto (fun s => (s - pole m) * (F s / (1 + exp s)))
        (𝓝[≠] (pole m)) (𝓝 (-F (pole m)))

private theorem expansion {μ : Measure ℝ} {z w : ℝ → ℂ}
    (hz : Measurable z) (hw : Measurable w)
    (hpos : ∀ᵐ u ∂μ, 0 < (z u).im)
    (hM : Integrable (fun u => majorant (z u) (w u)) μ)
    (h0 : Integrable (fun u => ‖w u‖ * Real.exp ‖z u‖) μ)
    (h1 : Integrable (fun u => ‖w u‖ * (Real.exp ‖z u‖ * ‖z u‖)) μ) :
    ResidueExpansion (transform μ z w) (∫ u, w u / (2 * I * sin (π * z u)) ∂μ) :=
  ⟨hasSum_cosecant hz hw hpos hM, fun m =>
    ⟨analyticAt_pole hz hw hpos h0 h1 m, residue_limit hz hw hpos h0 h1 m⟩⟩

private theorem ResidueExpansion.sub {F G : ℂ → ℂ} {A B : ℂ}
    (hF : ResidueExpansion F A) (hG : ResidueExpansion G B) :
    ResidueExpansion (F - G) (A - B) := by
  refine ⟨(hF.1.sub hG.1).congr_fun ?_, fun m => ⟨(hF.2 m).1.sub (hG.2 m).1, ?_⟩⟩
  · intro n
    rw [Pi.sub_apply, neg_sub, neg_sub_neg]
  · have h := (hF.2 m).2.sub (hG.2 m).2
    simpa only [Pi.sub_apply, neg_sub, neg_sub_neg, sub_div, mul_sub] using h

/-- Contribution of the ray traversed outwards, with the Jacobian included. -/
def rayIntegral (t a : ℝ) : ℂ :=
  ∫ u in Ici (1 : ℝ), pull t (ray a u) / (2 * I * sin (π * sheet (ray a u)))

/-- Unmodulated transform along one ray, before inserting the cosecant. -/
def rayTransform (t a : ℝ) : ℂ → ℂ :=
  transform tailMeasure (fun u => sheet (ray a u)) (fun u => pull t (ray a u))

theorem ray_expansion {t a : ℝ} (ht : 0 < t) (ha : 0 < a) (hcos : 0 < Real.cos (c * a)) :
    ResidueExpansion (rayTransform t a) (rayIntegral t a) := by
  have hp (u : ℝ) := sheet_im_pos (v := ray a u) (by rwa [ray_im])
  exact expansion (z := fun u => sheet (ray a u)) (w := fun u => pull t (ray a u))
    (by unfold sheet ray; fun_prop) (by unfold pull ray; fun_prop) (ae_of_all _ hp)
    (ray_integrable_majorant ht ha hcos) (ray_integrable_exp ht ha hcos)
    (ray_integrable_moment ht ha hcos)

/-- Contribution of the vertical connector oriented upwards. -/
def seamIntegral (t a b : ℝ) : ℂ :=
  ∫ u in Icc a b, I * pull t (seam u) / (2 * I * sin (π * sheet (seam u)))

def seamTransform (t a b : ℝ) : ℂ → ℂ :=
  transform (volume.restrict (Icc a b)) (fun u => sheet (seam u)) (fun u => I * pull t (seam u))

private theorem seam_expansion (t : ℝ) {a b : ℝ} (ha : 0 < a) :
    ResidueExpansion (seamTransform t a b) (seamIntegral t a b) := by
  let z (u : ℝ) := sheet (seam u)
  let w (u : ℝ) := I * pull t (seam u)
  have hv : Continuous seam := by unfold seam; fun_prop
  have hsl (u : ℝ) : seam u ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [seam_re]; norm_num))
  have hp (u : ℝ) (hu : u ∈ Icc a b) : 0 < (z u).im := by
    apply sheet_im_pos
    rw [seam_im]
    exact lt_of_lt_of_le ha hu.1
  have hz (u : ℝ) : ContinuousAt z u :=
    (hv.continuousAt.clog (hsl u)).div_const (c : ℂ)
  have hw (u : ℝ) : ContinuousAt w u := by
    have hd : (c : ℂ) * seam u ≠ 0 := mul_ne_zero hc' (Complex.slitPlane_ne_zero (hsl u))
    unfold w pull
    exact continuousAt_const.mul
      ((continuousAt_const.mul (continuousAt_const.mul hv.continuousAt).cexp).cexp.div
        (continuousAt_const.mul hv.continuousAt) hd)
  refine expansion (μ := volume.restrict (Icc a b)) (z := z) (w := w)
    (by unfold z sheet; fun_prop) (by unfold w pull; fun_prop)
    ((ae_restrict_mem measurableSet_Icc).mono hp) ?_ ?_ ?_
  · refine ContinuousOn.integrableOn_Icc ?_
    intro u hu
    have hφ : ContinuousAt (fun v => phase (z v)) u :=
      ((continuousAt_const.mul (hz u)).mul continuousAt_const).cexp
    exact (((hw u).mul hφ).norm.div (continuousAt_const.sub (hφ.pow 2).norm)
      (sub_ne_zero.mpr (geometric_ratio (hp u hu)).ne')).continuousWithinAt
  · refine ContinuousOn.integrableOn_Icc ?_
    intro u _
    exact ((hw u).norm.mul (Real.continuous_exp.continuousAt.comp (hz u).norm)).continuousWithinAt
  · refine ContinuousOn.integrableOn_Icc ?_
    intro u _
    exact ((hw u).norm.mul ((Real.continuous_exp.continuousAt.comp (hz u).norm).mul
      (hz u).norm)).continuousWithinAt

/-- Enter along the upper ray, descend on the connector and leave along the lower ray. -/
def contourIntegral (t a b : ℝ) := rayIntegral t a - rayIntegral t b - seamIntegral t a b

/-- The contour transform remembers both decay regions. -/
def contourTransform (t a b : ℝ) : ℂ → ℂ :=
  rayTransform t a - rayTransform t b - seamTransform t a b

/-- Each individual contour between upper decay regions has a convergent expansion
in ordinary residues, with no Cesàro prescription. -/
theorem contour_expansion {t a b : ℝ} (ht : 0 < t) (ha : 0 < a) (hab : a < b)
    (hA : 0 < Real.cos (Real.log 2 * a)) (hB : 0 < Real.cos (Real.log 2 * b)) :
    ResidueExpansion (contourTransform t a b) (contourIntegral t a b) :=
  ((ray_expansion ht ha hA).sub (ray_expansion ht (ha.trans hab) hB)).sub
    (seam_expansion t ha)

/-- A ray in the k-th upper decay region. The angle in the innermost exponential
is fixed modulo a full turn. -/
def channel (θ : ℝ) (k : ℕ) : ℝ := (θ + k * (2 * π)) / Real.log 2

/-- Consecutive channels give one oriented contour for every nonnegative index. -/
theorem adjacent_contour_expansion {t θ : ℝ} (ht : 0 < t) (hθ : 0 < θ) (hθ' : θ < π / 2)
    (k : ℕ) :
    ResidueExpansion (contourTransform t (channel θ k) (channel θ (k+1)))
      (contourIntegral t (channel θ k) (channel θ (k+1))) := by
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcos (m : ℕ) : 0 < Real.cos (Real.log 2 * channel θ m) := by
    rw [channel, mul_div_cancel₀ _ hL.ne', Real.cos_periodic.nat_mul m θ]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith only [Real.pi_pos, hθ], hθ'⟩
  refine contour_expansion ht ?_ ?_ (hcos k) (hcos (k+1))
  · unfold channel
    positivity
  · unfold channel
    refine div_lt_div_of_pos_right ?_ hL
    rw [Nat.cast_succ]
    linarith only [Real.pi_pos]

end ResiduesAtInfinity
end
end

/-!
## A Fourier integral for one contour coefficient

On the upper half-plane the rate `-i v` has positive real part. The
complex-rate Euler integral turns a principal power of `v` into a
superposition of `exp (i r v)` with positive real frequencies. The factor
coming from rotation of the logarithm matters for the orientation and size
of each term. A positive lower bound on the height gives absolute
integrability before interchanging the two integrals.
-/

section

open Complex Set MeasureTheory Filter
open scoped Real Topology
noncomputable section

namespace ResiduesAtInfinity

local notation "c" => Real.log 2

/-- The odd mode expressed on the logarithmic sheet. -/
def order (m : ℕ) : ℂ := pole m / c

/-- Fourier density of the principal power at positive frequency. -/
def twist (m : ℕ) (r : ℝ) : ℂ := (r : ℂ) ^ (-order m)

/-- Normalization for the clockwise rotation by a quarter turn. -/
def factor (m : ℕ) : ℂ :=
  exp ((π / 2 * I) * (order m - 1)) / (c * Gamma (1 - order m))

/-- Plane wave in the inner variable. -/
def oscillation (r : ℝ) (v : ℂ) : ℂ := exp (I * (r : ℂ) * v)

/-- Removing the logarithmic power leaves a product of two entire functions. -/
def wave (t r : ℝ) (v : ℂ) : ℂ := envelope t v * oscillation r v

theorem order_re (m : ℕ) : (order m).re = 0 := by
  rw [order, Complex.div_ofReal_re, pole, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
    zero_div]

private theorem one_sub_order (m : ℕ) : 0 < (1 - order m).re := by
  simp [order_re]

theorem norm_oscillation (r : ℝ) (v : ℂ) :
    ‖oscillation r v‖ = Real.exp (-(r * v.im)) := by
  rw [oscillation, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

private theorem log_rotate {v : ℂ} (hv : 0 < v.im) :
    log (-I * v) = log v - π / 2 * I := by
  have hv' : v ≠ 0 := by rintro rfl; exact lt_irrefl _ hv
  have harg : 0 ≤ v.arg := Complex.arg_nonneg_iff.mpr hv.le
  have h : exp (log v - π / 2 * I) = -I * v := by
    rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_log hv', Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, Complex.inv_I, mul_comm]
  rw [← h]
  apply Complex.log_exp
  · simp only [Complex.sub_im, Complex.log_im, Complex.mul_I_im, Complex.div_ofNat_re,
      Complex.ofReal_re]
    linarith only [harg, Real.pi_pos]
  · simp only [Complex.sub_im, Complex.log_im, Complex.mul_I_im, Complex.div_ofNat_re,
      Complex.ofReal_re]
    linarith only [Complex.arg_le_pi v, Real.pi_pos]

private theorem power_rotate (m : ℕ) {v : ℂ} (hv : 0 < v.im) :
    exp (π / 2 * I * (order m - 1)) * (-I * v) ^ (-(1 - order m)) =
      exp (pole m * sheet v) / v := by
  have hv' : v ≠ 0 := by rintro rfl; exact lt_irrefl _ hv
  have hrot : -I * v ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hv'
  rw [Complex.cpow_def_of_ne_zero hrot, log_rotate hv, ← Complex.exp_add]
  calc
    _ = exp (pole m * sheet v - log v) := by
      congr 1
      unfold order sheet
      ring
    _ = _ := by rw [Complex.exp_sub, Complex.exp_log hv']

/-- The coefficient kernel, including the Jacobian, is a one-sided Fourier integral. -/
theorem power_as_laplace (m : ℕ) {v : ℂ} (hv : 0 < v.im) :
    exp (pole m * sheet v) / (c * v) =
      factor m * ∫ r in Ioi (0 : ℝ), twist m r * oscillation r v := by
  have hw : 0 < (-I * v).re := by simpa using hv
  have h := Auxiliary.integral_cpow_mul_exp_neg_mul_Ioi (one_sub_order m) hw
  have ht : (∫ r in Ioi (0 : ℝ), twist m r * oscillation r v) =
      Gamma (1 - order m) * (-I * v) ^ (-(1 - order m)) := by
    refine Eq.trans ?_ h
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    rw [twist, oscillation, show 1 - order m - 1 = -order m by ring,
      show -(-I * v * (r : ℂ)) = I * r * v by ring]
  have hg := Complex.Gamma_ne_zero_of_re_pos (one_sub_order m)
  rw [ht, factor, div_mul_eq_mul_div, mul_left_comm (exp _),
    mul_comm (c : ℂ) (Gamma _), mul_div_mul_left _ _ hg,
    power_rotate m hv, div_div, mul_comm v]

private theorem twist_norm (m : ℕ) {r : ℝ} (hr : 0 < r) : ‖twist m r‖ = 1 := by
  rw [twist, Complex.norm_cpow_eq_rpow_re_of_pos hr, Complex.neg_re, order_re,
    neg_zero, Real.rpow_zero]

private abbrev freqMeasure : Measure ℝ := volume.restrict (Ioi 0)

variable {μ : Measure ℝ} [SFinite μ] {w v : ℝ → ℂ} {a : ℝ}

omit [SFinite μ] in
private theorem product_integrable (ha : 0 < a) (hv : Measurable v)
    (hi : ∀ᵐ u ∂μ, a ≤ (v u).im) (hw : Measurable w) (hW : Integrable w μ) (m : ℕ) :
    Integrable (fun p : ℝ × ℝ => w p.1 * (twist m p.2 * oscillation p.2 (v p.1)))
      (μ.prod freqMeasure) := by
  have hb : Integrable (fun r : ℝ => Real.exp (-a * r)) freqMeasure :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0
  have hp (r : ℝ) (hr : 0 < r) (u : ℝ) (hu : a ≤ (v u).im) :
      ‖w u * (twist m r * oscillation r (v u))‖ ≤ ‖w u‖ * Real.exp (-a * r) := by
    rw [norm_mul, norm_mul, twist_norm m hr, one_mul, norm_oscillation,
      mul_comm r (v u).im, neg_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right hu hr.le))) (norm_nonneg _)
  refine (hW.norm.mul_prod hb).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold twist oscillation
    fun_prop
  · have hr : ∀ᵐ r ∂freqMeasure, 0 < r := ae_restrict_mem measurableSet_Ioi
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hi,
      Measure.quasiMeasurePreserving_snd.ae hr] with p hu hp'
    exact hp p.2 hp' p.1 hu

private theorem segment (ha : 0 < a) (hv : Measurable v)
    (hi : ∀ᵐ u ∂μ, a ≤ (v u).im) (hw : Measurable w) (hW : Integrable w μ) (m : ℕ) :
    Integrable (fun r => twist m r * ∫ u, w u * oscillation r (v u) ∂μ) freqMeasure ∧
    transform μ (fun u => sheet (v u)) (fun u => w u / (c * v u)) (pole m) =
      factor m * ∫ r, twist m r * (∫ u, w u * oscillation r (v u) ∂μ) ∂freqMeasure := by
  have hp := product_integrable ha hv hi hw hW m
  have he (r : ℝ) : (∫ u, w u * (twist m r * oscillation r (v u)) ∂μ) =
      twist m r * ∫ u, w u * oscillation r (v u) ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun u => mul_left_comm _ _ _)
  refine ⟨hp.integral_prod_right.congr (ae_of_all _ he), ?_⟩
  rw [← integral_congr_ae (ae_of_all freqMeasure he), ← integral_integral_swap
    (f := fun u r => w u * (twist m r * oscillation r (v u))) hp,
    ← integral_const_mul]
  unfold transform
  refine integral_congr_ae (hi.mono ?_)
  intro u hu
  simp only [integral_const_mul]
  rw [div_mul_eq_mul_div, mul_div_assoc, power_as_laplace m (ha.trans_le hu), mul_left_comm]

/-- The original connector and rays with the logarithmic power replaced by a plane wave. -/
def waveIntegral (t a b r : ℝ) : ℂ :=
  (∫ u in Ici (1 : ℝ), wave t r (ray a u)) -
  (∫ u in Ici (1 : ℝ), wave t r (ray b u)) -
  (∫ y in Icc a b, I * wave t r (seam y))

private theorem ray_laplace {t a : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hc : 0 < Real.cos (c * a)) (m : ℕ) :
    Integrable (fun r => twist m r * ∫ u in Ici (1 : ℝ), wave t r (ray a u)) freqMeasure ∧
    rayTransform t a (pole m) = factor m *
      ∫ r, twist m r * (∫ u in Ici (1 : ℝ), wave t r (ray a u)) ∂freqMeasure := by
  refine segment (μ := volume.restrict (Ici 1)) (v := ray a)
    (w := fun u => envelope t (ray a u)) ha (by unfold ray; fun_prop)
    (ae_of_all _ fun u => by simp [ray]) (by unfold envelope ray; fun_prop)
    (integrable_envelope_ray ht hc) m

private theorem seam_laplace (t : ℝ) {a b : ℝ} (ha : 0 < a) (m : ℕ) :
    Integrable (fun r => twist m r * ∫ y in Icc a b, I * wave t r (seam y)) freqMeasure ∧
    seamTransform t a b (pole m) = factor m *
      ∫ r, twist m r * (∫ y in Icc a b, I * wave t r (seam y)) ∂freqMeasure := by
  have hi : ∀ᵐ y ∂volume.restrict (Icc a b), a ≤ (seam y).im :=
    (ae_restrict_mem measurableSet_Icc).mono fun y hy => by simpa [seam] using hy.1
  have hw : Continuous (fun y => I * envelope t (seam y)) := by unfold envelope seam; fun_prop
  have h := segment (μ := volume.restrict (Icc a b)) (v := seam) ha
    (by unfold seam; fun_prop) hi hw.measurable (hw.integrableOn_Icc) m
  simpa only [seamTransform, wave, pull, envelope, mul_div_assoc, mul_assoc] using h

/-- The transform at an odd mode is recovered from positive Fourier frequencies.
Absolute integrability holds before combining the two ends of the contour. -/
theorem contour_laplace {t a b : ℝ} (ht : 0 < t) (ha : 0 < a) (hab : a < b)
    (hA : 0 < Real.cos (c * a)) (hB : 0 < Real.cos (c * b)) (m : ℕ) :
    IntegrableOn (fun r => twist m r * waveIntegral t a b r) (Ioi 0) ∧
    contourTransform t a b (pole m) =
      factor m * ∫ r in Ioi (0 : ℝ), twist m r * waveIntegral t a b r := by
  obtain ⟨h1, e1⟩ := ray_laplace ht ha hA m
  obtain ⟨h2, e2⟩ := ray_laplace ht (ha.trans hab) hB m
  obtain ⟨h3, e3⟩ := seam_laplace t (b := b) ha m
  simp only [waveIntegral, mul_sub]
  refine ⟨(h1.sub h2).sub h3, ?_⟩
  have e4 := integral_sub (h1.sub h2) h3
  simp only [Pi.sub_apply] at e4
  rw [contourTransform, Pi.sub_apply, Pi.sub_apply, e1, e2, e3,
    e4, integral_sub h1 h2, mul_sub, mul_sub]

end ResiduesAtInfinity
end
end

/-!
## The Gamma integral on a horizontal logarithmic ray

With `c = log 2`, the map `v ↦ exp(c v)` sends a horizontal line of height
`(θ + 2πk)/c` to the ray of angle `θ`. The Euler integral at rate `t exp(iθ)`
cancels the angular part of the Fourier factor. Each full turn contributes
the real multiplier `exp(-2πr/c)`.
-/

section

namespace ResiduesAtInfinity

open Complex Set MeasureTheory
open scoped Real

noncomputable section

/-- Fourier-weighted exponential density in logarithmic coordinates. -/
def rayDensity (t r : ℝ) (v : ℂ) : ℂ :=
  (↑(Real.log 2) * ↑t * exp (↑(Real.log 2) * v)) *
    exp (-↑t * exp (↑(Real.log 2) * v)) * exp (I * ↑r * v)

/-- The Gamma transform of the density after `k` positive turns. -/
def gammaWave (t : ℝ) (k : ℕ) (r : ℝ) : ℂ :=
  exp (-(2 * (Real.pi : ℂ) * ↑k * ↑r / ↑(Real.log 2))) *
    Gamma (1 + I * ↑r / ↑(Real.log 2)) * (↑t : ℂ) ^ (-(I * ↑r / ↑(Real.log 2)))

private def logEuler (c : ℝ) (s w : ℂ) (u : ℝ) : ℂ :=
  (Real.exp (c * u) * c) •
    ((↑(Real.exp (c * u)) : ℂ) ^ (s - 1) * exp (-(w * ↑(Real.exp (c * u)))))

/-- Pull the complex-rate Euler integral back along `u ↦ exp(c u)`. -/
private theorem logEuler_integral {c : ℝ} {s w : ℂ}
    (hc : 0 < c) (hs : 0 < s.re) (hw : 0 < w.re) :
    Integrable (logEuler c s w) ∧
      (∫ u : ℝ, logEuler c s w u) = Gamma s * w ^ (-s) := by
  have hder : ∀ u ∈ (univ : Set ℝ),
      HasDerivWithinAt (fun v => Real.exp (c * v)) (Real.exp (c * u) * c) univ u := by
    intro u _
    simpa only [mul_one] using ((hasDerivAt_id' u).const_mul c).exp.hasDerivWithinAt
      (s := univ)
  have hmono : MonotoneOn (fun u => Real.exp (c * u)) univ :=
    fun _ _ _ _ huv => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huv hc.le)
  have himage : (fun u => Real.exp (c * u)) '' univ = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨u, _, rfl⟩
      exact Real.exp_pos _
    · intro hx
      refine ⟨Real.log x / c, mem_univ _, ?_⟩
      show Real.exp (c * (Real.log x / c)) = x
      rw [mul_div_cancel₀ _ hc.ne', Real.exp_log hx]
  have hu : MeasurableSet (univ : Set ℝ) := by simp
  have hi := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    hu hder hmono (fun x => (x : ℂ) ^ (s - 1) * exp (-(w * x)))
  have he := integral_image_eq_integral_deriv_smul_of_monotoneOn
    hu hder hmono (fun x => (x : ℂ) ^ (s - 1) * exp (-(w * x)))
  rw [himage, integrableOn_univ] at hi
  rw [himage, setIntegral_univ, Auxiliary.integral_cpow_mul_exp_neg_mul_Ioi hs hw] at he
  exact ⟨hi.mp (Auxiliary.integrableOn_cpow_mul_exp_neg_mul_Ioi hs hw), he.symm⟩

private theorem exp_ray {c : ℝ} (hc : 0 < c) (θ : ℝ) (k : ℕ) (u : ℝ) :
    exp ((c : ℂ) * (↑u + ↑((θ + k * (2 * π)) / c) * I)) =
      ↑(Real.exp (c * u)) * exp (↑θ * I) := by
  rw [mul_add, ← mul_assoc (c : ℂ) _ I, ← ofReal_mul c u, ← ofReal_mul c,
    mul_div_cancel₀ _ hc.ne', exp_add, ofReal_exp, ofReal_add, ofReal_mul (k : ℝ),
    ofReal_natCast, ofReal_mul 2 π, ofReal_ofNat, add_mul, mul_assoc (k : ℂ),
    exp_add, exp_nat_mul_two_pi_mul_I, mul_one]

private theorem exp_phase {c : ℝ} (hc : 0 < c) (r h u : ℝ) :
    exp (I * ↑r * (↑u + ↑h * I)) =
      exp (-(↑r * (h : ℂ))) *
        (↑(Real.exp (c * u)) : ℂ) ^ (1 + I * ↑r / ↑c - 1 : ℂ) := by
  have hrot : I * ↑r * (↑h * I) = -(↑r * (h : ℂ)) := by
    rw [mul_comm (h : ℂ) I, mul_mul_mul_comm, I_mul_I, neg_one_mul]
  rw [mul_add, hrot, exp_add, mul_comm, add_sub_cancel_left,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← ofReal_log (Real.exp_pos _).le, Real.log_exp, ofReal_mul,
    mul_comm (c : ℂ), mul_assoc (u : ℂ), mul_div_cancel₀ _ (ofReal_ne_zero.mpr hc.ne'),
    mul_comm (u : ℂ)]

/-- The Jacobian and the angular factor separate from the Euler integrand. -/
private theorem density_eq_logEuler (t θ : ℝ) (k : ℕ) (r : ℝ) :
    (fun u : ℝ => rayDensity t r (↑u + ↑((θ + k * (2 * π)) / Real.log 2) * I)) =
      (fun u : ℝ => (↑t * exp (↑θ * I) * exp (-(↑r * ↑((θ + k * (2 * π)) / Real.log 2)))) *
        logEuler (Real.log 2) (1 + I * ↑r / ↑(Real.log 2)) (↑t * exp (↑θ * I)) u) := by
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  funext u
  rw [rayDensity, exp_ray hc, exp_phase hc, logEuler, real_smul, ofReal_mul]
  rw [show -(t : ℂ) * (↑(Real.exp (Real.log 2 * u)) * exp (↑θ * I)) =
    -(↑t * exp (↑θ * I) * ↑(Real.exp (Real.log 2 * u))) by ring]
  ring

private theorem rate_cancel {w : ℂ} (hw : w ≠ 0) (q : ℂ) :
    w * w ^ (-(1 + q)) = exp (log w * (-q)) := by
  rw [cpow_def_of_ne_zero hw]
  calc
    _ = exp (log w) * exp (log w * (-(1 + q))) := by rw [exp_log hw]
    _ = _ := by rw [← exp_add]; congr 1; ring

/-- Only the principal angle enters the logarithm of the rate. -/
private theorem log_rate {t θ : ℝ} (ht : 0 < t) (hθ : 0 < θ) (hθ' : θ < π / 2) :
    log (↑t * exp (↑θ * I)) = log (t : ℂ) + ↑θ * I := by
  have him : (↑(Real.log t) + ↑θ * I : ℂ).im = θ := by simp
  have h := Complex.log_exp (x := ↑(Real.log t) + ↑θ * I)
    (by rw [him]; linarith only [hθ, Real.pi_pos])
    (by rw [him]; linarith only [hθ', Real.pi_pos])
  rw [exp_add, ← ofReal_exp, Real.exp_log ht, ofReal_log ht.le] at h
  exact h

private theorem rate_to_wave {t θ : ℝ} (ht : 0 < t) (hθ : 0 < θ)
    (hθ' : θ < π / 2) (k : ℕ) (r : ℝ) :
    (↑t * exp (↑θ * I) * exp (-(↑r * ↑((θ + k * (2 * π)) / Real.log 2)))) *
      (Gamma (1 + I * ↑r / ↑(Real.log 2)) *
        (↑t * exp (↑θ * I)) ^ (-(1 + I * ↑r / ↑(Real.log 2)))) = gammaWave t k r := by
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hw : ↑t * exp (↑θ * I) ≠ 0 := mul_ne_zero ht' (exp_ne_zero _)
  have hrot : ↑θ * I * (I * ↑r / ↑(Real.log 2)) =
      -((θ : ℂ) * ↑r) / ↑(Real.log 2) := by
    rw [← mul_div_assoc, mul_assoc, ← mul_assoc I I, I_mul_I]
    ring
  have hphase :
      -(↑r * ↑((θ + k * (2 * π)) / Real.log 2)) +
          log (↑t * exp (↑θ * I)) * (-(I * ↑r / ↑(Real.log 2))) =
        -(2 * (Real.pi : ℂ) * ↑k * ↑r / ↑(Real.log 2)) +
          log (t : ℂ) * (-(I * ↑r / ↑(Real.log 2))) := by
    rw [log_rate ht hθ hθ', add_mul, mul_neg (↑θ * I), hrot]
    push_cast
    ring
  rw [mul_comm (↑t * exp (↑θ * I)) _, mul_mul_mul_comm,
    mul_comm _ (Gamma _), mul_assoc (Gamma _), rate_cancel hw, ← exp_add,
    hphase, exp_add, gammaWave, cpow_def_of_ne_zero ht']
  ring

/-- Integrability and the exact Gamma transform along a ray's logarithmic lift. -/
theorem exponential_ray_gamma {t θ : ℝ} (ht : 0 < t) (hθ : 0 < θ) (hθ' : θ < π / 2)
    (k : ℕ) (r : ℝ) :
    Integrable (fun u : ℝ =>
      rayDensity t r (↑u + ↑((θ + k * (2 * π)) / Real.log 2) * I)) ∧
    (∫ u : ℝ, rayDensity t r (↑u + ↑((θ + k * (2 * π)) / Real.log 2) * I)) =
      gammaWave t k r := by
  have hs : 0 < (1 + I * ↑r / ↑(Real.log 2) : ℂ).re := by
    rw [add_re, one_re, div_ofReal_re, I_mul_re, ofReal_im]
    norm_num
  have hw : 0 < (↑t * exp (↑θ * I) : ℂ).re := by
    rw [re_ofReal_mul, exp_re, mul_I_im, ofReal_re]
    exact mul_pos ht (mul_pos (Real.exp_pos _)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith only [Real.pi_pos, hθ], hθ'⟩))
  obtain ⟨hi, he⟩ := logEuler_integral (Real.log_pos (by norm_num : (1 : ℝ) < 2)) hs hw
  rw [density_eq_logEuler, integral_const_mul, he, rate_to_wave ht hθ hθ']
  exact ⟨hi.const_mul _, rfl⟩

end

end ResiduesAtInfinity
end

/-!
## From two rightward rays to complete horizontal lines

For an entire function satisfying `F' = lam F - D`, integrate this identity along
the two rays and their vertical connector. Their endpoint terms cancel. Cauchy's
theorem then moves the connector for `D` to the left, where its integral vanishes.
-/

section

open Complex MeasureTheory Set Filter
open scoped Topology

namespace ResiduesAtInfinity

variable {F D : ℂ → ℂ} {lam : ℂ} {a b : ℝ}

/-- The contribution of the derivative on a ray is its negative initial value. -/
private theorem right_ray_derivative (y : ℝ)
    (hF : ∀ z, HasDerivAt F (lam * F z - D z) z)
    (hi : Integrable (fun u : ℝ => D (↑u + ↑y * I)))
    (hr : IntegrableOn (fun u : ℝ => F (↑u + ↑y * I)) (Ici 1))
    (hend : Tendsto (fun u : ℝ => F (↑u + ↑y * I)) atTop (𝓝 0)) :
    lam * (∫ u in Ici (1 : ℝ), F (↑u + ↑y * I)) -
      (∫ u in Ioi (1 : ℝ), D (↑u + ↑y * I)) = 0 - F (1 + ↑y * I) := by
  have hd (u : ℝ) : HasDerivAt (fun r : ℝ => F (↑r + ↑y * I))
      (lam * F (↑u + ↑y * I) - D (↑u + ↑y * I)) u := by
    simpa only [Function.comp_apply, Complex.ofReal_one, mul_one] using!
      ((hF (↑u + ↑y * I)).comp u ((hasDerivAt_id' u).ofReal_comp.add_const (↑y * I)))
  have hLam := (hr.mono_set Ioi_subset_Ici_self).integrable.const_mul lam
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 1)
    (f' := fun u : ℝ => lam * F (↑u + ↑y * I) - D (↑u + ↑y * I))
    (fun u _ => hd u) (hLam.sub hi.integrableOn) hend
  rw [integral_sub hLam hi.integrableOn, integral_const_mul, Complex.ofReal_one] at h
  rw [integral_Ici_eq_integral_Ioi]
  exact h

/-- Integration upwards at real part one gives the endpoint difference. -/
private theorem connector_derivative (hab : a < b)
    (hF : ∀ z, HasDerivAt F (lam * F z - D z) z) (hD : Differentiable ℂ D) :
    lam * (∫ y in Icc a b, I * F (1 + ↑y * I)) -
      (∫ y in Icc a b, I * D (1 + ↑y * I)) = F (1 + ↑b * I) - F (1 + ↑a * I) := by
  have hd (y : ℝ) : HasDerivAt (fun v : ℝ => F (1 + ↑v * I))
      (lam * (I * F (1 + ↑y * I)) - I * D (1 + ↑y * I)) y := by
    have h := (hF (1 + ↑y * I)).comp y
      (((hasDerivAt_id' y).ofReal_comp.mul_const I).const_add 1)
    rw [Complex.ofReal_one, one_mul, mul_comm _ I, mul_sub, mul_left_comm I lam] at h
    exact h
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun z => (hF z).continuousAt
  have hc := (Complex.continuous_ofReal.mul_const I).const_add 1
  have h₁ : IntervalIntegrable (fun y : ℝ => lam * (I * F (1 + ↑y * I))) volume a b :=
    (((hFc.comp hc).const_mul I).const_mul lam).intervalIntegrable a b
  have h₂ : IntervalIntegrable (fun y : ℝ => I * D (1 + ↑y * I)) volume a b :=
    ((hD.continuous.comp hc).const_mul I).intervalIntegrable a b
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => hd y) (h₁.sub h₂)
  rw [intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le] at h
  simp only [integral_Icc_eq_integral_Ioc]
  exact h

/-- Exhaust the left half-strip by rectangles and drop the far vertical edge. -/
private theorem left_half_strip (hab : a < b) (hD : Differentiable ℂ D)
    (ha : Integrable (fun u : ℝ => D (↑u + ↑a * I)))
    (hb : Integrable (fun u : ℝ => D (↑u + ↑b * I)))
    (hleft : Tendsto (fun u : ℝ => ∫ y in Icc a b, I * D (↑u + ↑y * I)) atBot (𝓝 0)) :
    (∫ u in Iic (1 : ℝ), D (↑u + ↑a * I)) - (∫ u in Iic (1 : ℝ), D (↑u + ↑b * I)) +
      (∫ y in Icc a b, I * D (1 + ↑y * I)) = 0 := by
  have hrect (u : ℝ) :
      (∫ x in u..1, D (↑x + ↑a * I)) - (∫ x in u..1, D (↑x + ↑b * I)) +
        (∫ y in Icc a b, I * D (1 + ↑y * I)) = ∫ y in Icc a b, I * D (↑u + ↑y * I) := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn D
      (↑u + ↑a * I) (1 + ↑b * I) hD.differentiableOn
    simpa only [Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_one, neg_zero, add_zero, zero_add, smul_eq_mul,
      intervalIntegral.integral_of_le hab.le, integral_Icc_eq_integral_Ioc,
      integral_const_mul] using sub_eq_zero.mp h
  have hA := intervalIntegral_tendsto_integral_Iic 1 ha.integrableOn tendsto_id
  have hB := intervalIntegral_tendsto_integral_Iic 1 hb.integrableOn tendsto_id
  exact tendsto_nhds_unique ((hA.sub hB).add tendsto_const_nhds)
    (hleft.congr fun u => (hrect u).symm)

/-- Integrating `F' = lam F - D` along the lower outward ray, the upper inward
ray and the downward connector converts the contour into two full integrals of `D`. -/
theorem horizontal_contour_shift (hab : a < b)
    (hF : ∀ z, HasDerivAt F (lam * F z - D z) z) (hD : Differentiable ℂ D)
    (hi : ∀ y ∈ ({a, b} : Set ℝ), Integrable (fun u : ℝ => D (↑u + ↑y * I)))
    (hr : ∀ y ∈ ({a, b} : Set ℝ), IntegrableOn (fun u : ℝ => F (↑u + ↑y * I)) (Ici 1))
    (hend : ∀ y ∈ ({a, b} : Set ℝ), Tendsto (fun u : ℝ => F (↑u + ↑y * I)) atTop (𝓝 0))
    (hleft : Tendsto (fun u : ℝ => ∫ y in Icc a b, I * D (↑u + ↑y * I)) atBot (𝓝 0)) :
    lam * ((∫ u in Ici (1 : ℝ), F (↑u + ↑a * I)) - (∫ u in Ici (1 : ℝ), F (↑u + ↑b * I)) -
      (∫ y in Icc a b, I * F (1 + ↑y * I))) =
      (∫ u : ℝ, D (↑u + ↑a * I)) - ∫ u : ℝ, D (↑u + ↑b * I) := by
  have ha : a ∈ ({a, b} : Set ℝ) := mem_insert _ _
  have hb : b ∈ ({a, b} : Set ℝ) := mem_insert_of_mem _ (mem_singleton b)
  have hA := right_ray_derivative a hF (hi a ha) (hr a ha) (hend a ha)
  have hB := right_ray_derivative b hF (hi b hb) (hr b hb) (hend b hb)
  have hV := connector_derivative hab hF hD
  have hL := left_half_strip hab hD (hi a ha) (hi b hb) hleft
  rw [← integral_add_compl (measurableSet_Iic (a := (1 : ℝ))) (hi a ha),
    ← integral_add_compl (measurableSet_Iic (a := (1 : ℝ))) (hi b hb), compl_Iic]
  linear_combination hA - hB - hV - hL

end ResiduesAtInfinity
end

/-!
## Real integrals for individual double exponential contours

Each odd coefficient is a Mellin integral of a difference of Gamma
transforms on the positive real axis. Consecutive turns give factors
differing by `exp (-2πr / log 2)`. This removes the apparent singularity
at zero. In particular the answer is independent of the choice of angle
inside the decay regions.
-/

section

open Complex Set MeasureTheory Filter
open scoped Real Topology
noncomputable section

namespace ResiduesAtInfinity

local notation "c" => Real.log 2

private theorem wave_deriv (t r : ℝ) (v : ℂ) :
    HasDerivAt (wave t r) (I * ↑r * wave t r v - rayDensity t r v) v := by
  have h := ((((hasDerivAt_id' v).const_mul (c : ℂ)).cexp.const_mul (-(t : ℂ))).cexp).mul
    (((hasDerivAt_id' v).const_mul (I * ↑r)).cexp)
  unfold wave envelope oscillation rayDensity
  convert! h using 1
  ring

private theorem wave_ray_integrable {t y : ℝ} (ht : 0 < t)
    (hy : 0 < Real.cos (c * y)) (r : ℝ) :
    IntegrableOn (fun u => wave t r (ray y u)) (Ici (1 : ℝ)) := by
  refine ((integrable_envelope_ray ht hy).norm.mul_const (Real.exp (-(r * y)))).mono'
    (by unfold wave envelope ray oscillation; fun_prop) (ae_of_all _ fun u => ?_)
  rw [wave, norm_mul, norm_oscillation, show (ray y u).im = y by simp [ray]]

private theorem wave_ray_limit {t y : ℝ} (ht : 0 < t)
    (hy : 0 < Real.cos (c * y)) (r : ℝ) :
    Tendsto (fun u => wave t r (ray y u)) atTop (𝓝 0) := by
  have hu : Tendsto (fun u : ℝ => c * u) atTop atTop := Tendsto.const_mul_atTop hc tendsto_id
  have hv := (Real.tendsto_exp_atTop.comp hu).const_mul_atTop_of_neg
    (neg_neg_of_pos (mul_pos ht hy))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [wave, norm_mul, norm_oscillation, norm_envelope_ray,
    show ∀ u, (ray y u).im = y from fun u => by simp [ray]]
  simpa only [zero_mul, Function.comp_apply] using (Real.tendsto_exp_atBot.comp hv).mul_const (Real.exp (-(r * y)))

private theorem rayDensity_bound {t a r : ℝ} (ht : 0 < t) (ha : 0 < a) (hr : 0 < r)
    {u y : ℝ} (huy : a ≤ y) :
    ‖I * rayDensity t r (ray y u)‖ ≤
      c * t * Real.exp (c * u) * Real.exp (t * Real.exp (c * u)) := by
  have hn : ‖exp ((c : ℂ) * ray y u)‖ = Real.exp (c * u) := by
    rw [Complex.norm_exp, Complex.re_ofReal_mul, show (ray y u).re = u by simp [ray]]
  have he : ‖envelope t (ray y u)‖ ≤ Real.exp (t * Real.exp (c * u)) := by
    rw [norm_envelope_ray, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by
      linarith only [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (c * y)) ht.le])
      (Real.exp_pos _).le
  have ho : ‖oscillation r (ray y u)‖ ≤ 1 := by
    rw [norm_oscillation, Real.exp_le_one_iff, show (ray y u).im = y by simp [ray]]
    exact neg_nonpos.mpr (mul_pos hr (ha.trans_le huy)).le
  rw [norm_mul, Complex.norm_I, one_mul]
  change ‖(↑c * ↑t * exp (↑c * ray y u)) * envelope t (ray y u) * oscillation r (ray y u)‖ ≤ _
  rw [norm_mul, norm_mul, norm_mul, norm_mul, hn, Complex.norm_of_nonneg hc.le,
    Complex.norm_of_nonneg ht.le]
  refine (mul_le_of_le_one_right ?_ ho).trans (mul_le_mul_of_nonneg_left he ?_)
  · exact mul_nonneg (mul_nonneg (mul_pos hc ht).le (Real.exp_pos _).le) (norm_nonneg _)
  · exact mul_nonneg (mul_pos hc ht).le (Real.exp_pos _).le

private theorem left_limit {t a r : ℝ} (ht : 0 < t) (ha : 0 < a) (hr : 0 < r)
    (b : ℝ) :
    Tendsto (fun u : ℝ => ∫ y in Icc a b, I * rayDensity t r (ray y u)) atBot (𝓝 0) := by
  have hx : Tendsto (fun u : ℝ => Real.exp (c * u)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hc)
  have h := ((hx.const_mul (c * t)).mul (Real.continuous_exp.continuousAt.tendsto.comp
    (hx.const_mul t))).mul_const (volume (Icc a b)).toReal
  refine squeeze_zero_norm (a := fun u => c * t * Real.exp (c * u) *
    Real.exp (t * Real.exp (c * u)) * (volume (Icc a b)).toReal) ?_ ?_
  · intro u
    refine norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top ?_
    intro y hy
    exact rayDensity_bound ht ha hr hy.1
  · simpa only [mul_zero, zero_mul, Function.comp_apply] using h

theorem channel_pos {θ : ℝ} (hθ : 0 < θ) (j : ℕ) : 0 < channel θ j := by
  unfold channel
  exact div_pos (by positivity) hc

theorem channel_step (θ : ℝ) (j : ℕ) : channel θ j < channel θ (j + 1) := by
  unfold channel
  refine div_lt_div_of_pos_right ?_ hc
  rw [Nat.cast_succ]
  linarith only [Real.pi_pos]

theorem channel_cos {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < π / 2) (j : ℕ) :
    0 < Real.cos (c * channel θ j) := by
  rw [channel, mul_div_cancel₀ _ hc.ne', Real.cos_periodic.nat_mul j θ]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith only [Real.pi_pos, hθ], hθ'⟩

/-- Difference of the two horizontal Gamma transforms, divided by the frequency. -/
def gammaDifference (t : ℝ) (k : ℕ) (r : ℝ) :=
  (gammaWave t k r - gammaWave t (k + 1) r) / (I * (r : ℂ))

private theorem differentiable_density (t r : ℝ) : Differentiable ℂ (rayDensity t r) := by
  unfold rayDensity
  fun_prop

private theorem at_ends {P : ℝ → Prop} {a b : ℝ} (ha : P a) (hb : P b) :
    ∀ y ∈ ({a, b} : Set ℝ), P y := by
  intro y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl
  · exact ha
  · exact hb

private theorem shift_rays {F D : ℂ → ℂ} {s : ℂ} {a b : ℝ} (hab : a < b)
    (hF : ∀ z, HasDerivAt F (s * F z - D z) z) (hD : Differentiable ℂ D)
    (hi : Integrable (fun u => D (ray a u))) (hj : Integrable (fun u => D (ray b u)))
    (hra : IntegrableOn (fun u => F (ray a u)) (Ici 1))
    (hrb : IntegrableOn (fun u => F (ray b u)) (Ici 1))
    (hea : Tendsto (fun u => F (ray a u)) atTop (𝓝 0))
    (heb : Tendsto (fun u => F (ray b u)) atTop (𝓝 0))
    (hl : Tendsto (fun u => ∫ y in Icc a b, I * D (ray y u)) atBot (𝓝 0)) :
    s * ((∫ u in Ici 1, F (ray a u)) - (∫ u in Ici 1, F (ray b u)) -
      (∫ y in Icc a b, I * F (seam y))) =
      (∫ u, D (ray a u)) - ∫ u, D (ray b u) :=
  horizontal_contour_shift hab hF hD
    (at_ends (a := a) (b := b) (P := fun y => Integrable (fun u : ℝ => D (ray y u)) volume) hi hj)
    (at_ends (a := a) (b := b)
      (P := fun y => IntegrableOn (fun u : ℝ => F (ray y u)) (Ici 1) volume) hra hrb)
    (at_ends (a := a) (b := b) (P := fun y => Tendsto (fun u => F (ray y u)) atTop (𝓝 0)) hea heb)
    hl

/-- Specialize the rectangle identity to the entire wave before imposing the decay estimates. -/
private theorem wave_shift_core (t r : ℝ) {a b : ℝ} (hab : a < b) :
    Integrable (fun u : ℝ => rayDensity t r (ray a u)) →
    Integrable (fun u : ℝ => rayDensity t r (ray b u)) →
    IntegrableOn (fun u : ℝ => wave t r (ray a u)) (Ici 1) →
    IntegrableOn (fun u : ℝ => wave t r (ray b u)) (Ici 1) →
    Tendsto (fun u : ℝ => wave t r (ray a u)) atTop (𝓝 0) →
    Tendsto (fun u : ℝ => wave t r (ray b u)) atTop (𝓝 0) →
    Tendsto (fun u : ℝ => ∫ y in Icc a b, I * rayDensity t r (ray y u)) atBot (𝓝 0) →
    I * (r : ℂ) * waveIntegral t a b r =
      (∫ u : ℝ, rayDensity t r (ray a u)) - ∫ u : ℝ, rayDensity t r (ray b u) :=
  shift_rays (F := wave t r) (D := rayDensity t r) (s := I * (r : ℂ)) (a := a) (b := b)
    hab (wave_deriv t r) (differentiable_density t r)

private theorem density_shift {t a b r : ℝ} (ht : 0 < t) (ha : 0 < a) (hab : a < b)
    (hr : 0 < r) (hA : 0 < Real.cos (c * a)) (hB : 0 < Real.cos (c * b))
    (hi : Integrable (fun u : ℝ => rayDensity t r (ray a u)))
    (hj : Integrable (fun u : ℝ => rayDensity t r (ray b u))) :
    I * (r : ℂ) * waveIntegral t a b r =
      (∫ u : ℝ, rayDensity t r (ray a u)) - ∫ u : ℝ, rayDensity t r (ray b u) :=
  wave_shift_core t r hab hi hj (wave_ray_integrable ht hA r) (wave_ray_integrable ht hB r)
    (wave_ray_limit ht hA r) (wave_ray_limit ht hB r) (left_limit ht ha hr b)

private theorem channel_integral {t θ : ℝ} (ht : 0 < t) (hθ : 0 < θ) (hθ' : θ < π / 2)
    (k : ℕ) (r : ℝ) :
    Integrable (fun u : ℝ => rayDensity t r (ray (channel θ k) u)) ∧
    (∫ u : ℝ, rayDensity t r (ray (channel θ k) u)) = gammaWave t k r :=
  exponential_ray_gamma ht hθ hθ' k r

/-- The connector disappears on shifting the differentiated integrand to the left. -/
theorem waveIntegral_eq {t θ r : ℝ} (ht : 0 < t) (hθ : 0 < θ) (hθ' : θ < π / 2)
    (hr : 0 < r) (k : ℕ) :
    waveIntegral t (channel θ k) (channel θ (k + 1)) r = gammaDifference t k r := by
  obtain ⟨hi, ei⟩ := channel_integral ht hθ hθ' k r
  obtain ⟨hj, ej⟩ := channel_integral ht hθ hθ' (k + 1) r
  rw [gammaDifference, eq_div_iff (mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')),
    mul_comm, density_shift ht (channel_pos hθ k) (channel_step θ k) hr
      (channel_cos hθ hθ' k) (channel_cos hθ hθ' (k + 1)) hi hj, ei, ej]

/-- One mode, given entirely by an integral on the positive real axis. -/
def gammaCoefficient (t : ℝ) (k m : ℕ) :=
  -(factor m * ∫ r in Ioi (0 : ℝ), twist m r * gammaDifference t k r)

/-- Absolute convergence of each real integral and identification with the residue. -/
theorem gammaCoefficient_eq {t θ : ℝ} (ht : 0 < t) (hθ : 0 < θ) (hθ' : θ < π / 2)
    (k m : ℕ) :
    IntegrableOn (fun r => twist m r * gammaDifference t k r) (Ioi 0) ∧
    gammaCoefficient t k m =
      -contourTransform t (channel θ k) (channel θ (k + 1)) (pole m) := by
  obtain ⟨hi, he⟩ := contour_laplace ht (channel_pos hθ k) (channel_step θ k)
    (channel_cos hθ hθ' k) (channel_cos hθ hθ' (k + 1)) m
  have h : EqOn (fun r => twist m r * waveIntegral t (channel θ k) (channel θ (k + 1)) r)
      (fun r => twist m r * gammaDifference t k r) (Ioi (0 : ℝ)) :=
    fun r hr => congrArg (twist m r * ·) (waveIntegral_eq ht hθ hθ' hr k)
  refine ⟨hi.congr_fun h measurableSet_Ioi, ?_⟩
  rw [he, setIntegral_congr_fun measurableSet_Ioi h]
  rfl

/-- Convergent formula for one individual contour, with no contour integral on
the coefficient side. -/
theorem hasSum_gammaCoefficient {t θ : ℝ} (ht : 0 < t) (hθ : 0 < θ) (hθ' : θ < π / 2)
    (k : ℕ) :
    HasSum (gammaCoefficient t k)
      (contourIntegral t (channel θ k) (channel θ (k + 1))) :=
  (adjacent_contour_expansion ht hθ hθ' k).1.congr_fun fun m =>
    (gammaCoefficient_eq ht hθ hθ' k m).2

/-- The value depends only on the two decay regions. -/
theorem angle_independent {t θ φ : ℝ} (ht : 0 < t) (hθ : 0 < θ) (hθ' : θ < π / 2)
    (hφ : 0 < φ) (hφ' : φ < π / 2) (k : ℕ) :
    contourIntegral t (channel θ k) (channel θ (k + 1)) =
      contourIntegral t (channel φ k) (channel φ (k + 1)) :=
  (hasSum_gammaCoefficient ht hθ hθ' k).unique (hasSum_gammaCoefficient ht hφ hφ' k)

end ResiduesAtInfinity
end
end

/-!
## Cauchy-dominated holomorphy under an integral

A local integrable bound on a holomorphic family also bounds its parameter derivative on a
half-sized ball, by Cauchy's estimate.  This turns ordinary domination of the family into the
derivative domination needed to differentiate its Bochner integral.
-/

section

open Complex Filter MeasureTheory Metric Set Topology

namespace ResiduesAtInfinity.Auxiliary

/-- **Cauchy derivative bound on the half-ball.** If `f` is holomorphic on `ball c R` and `‖f‖ ≤ C`
there, then `‖f'‖ ≤ 2C/R` on `ball c (R/2)`. -/
theorem norm_deriv_le_of_bounded_on_ball {f : ℂ → ℂ} {c : ℂ} {R C : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball c R)) (hbd : ∀ z ∈ ball c R, ‖f z‖ ≤ C) :
    ∀ z ∈ ball c (R / 2), ‖deriv f z‖ ≤ 2 * C / R := by
  intro z hz
  rw [mem_ball] at hz
  have hRhalf : 0 < R / 2 := by linarith
  have hcball : closedBall z (R / 2) ⊆ ball c R := by
    intro w hw
    rw [mem_closedBall] at hw
    rw [mem_ball]
    calc dist w c ≤ dist w z + dist z c := dist_triangle _ _ _
      _ < R / 2 + R / 2 := by linarith
      _ = R := by ring
  have hd : DiffContOnCl ℂ f (ball z (R / 2)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball z (ne_of_gt hRhalf)]
    exact hf.mono hcball
  have hsphere : ∀ w ∈ sphere z (R / 2), ‖f w‖ ≤ C := by
    intro w hw
    exact hbd w (hcball (sphere_subset_closedBall hw))
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hRhalf hd hsphere
  calc ‖deriv f z‖ ≤ C / (R / 2) := hcauchy
    _ = 2 * C / R := by field_simp

/-- The parameter derivative of a measurable complex family is measurable.  It is the pointwise
limit of measurable difference quotients. -/
theorem aestronglyMeasurable_deriv_param_complex
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℂ → α → ℂ} {z₀ : ℂ} {R : ℝ}
    (hR : 0 < R)
    (hmeas : ∀ z ∈ ball z₀ R, AEStronglyMeasurable (F z) μ)
    (hdiff : ∀ a : α, DifferentiableAt ℂ (fun z : ℂ => F z a) z₀) :
    AEStronglyMeasurable (fun a : α => deriv (fun z : ℂ => F z a) z₀) μ := by
  let q : ℕ → ℂ := fun n => (((R / 2) * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ)
  have hqmem : ∀ n : ℕ, z₀ + q n ∈ ball z₀ R := by
    intro n
    rw [mem_ball, dist_self_add_left, norm_real, Real.norm_of_nonneg]
    · have hone : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        norm_num
      nlinarith
    · positivity
  have hzmem : z₀ ∈ ball z₀ R := mem_ball_self hR
  have hstep : ∀ n : ℕ, AEStronglyMeasurable
      (fun a : α => slope (fun z : ℂ => F z a) z₀ (z₀ + q n)) μ := by
    intro n
    have hfun : (fun a : α => slope (fun z : ℂ => F z a) z₀ (z₀ + q n)) =
        fun a : α => (q n)⁻¹ * (F (z₀ + q n) a - F z₀ a) := by
      funext a
      simp only [slope, vsub_eq_sub, add_sub_cancel_left, smul_eq_mul]
    rw [hfun]
    exact ((hmeas _ (hqmem n)).sub (hmeas _ hzmem)).const_mul _
  refine aestronglyMeasurable_of_tendsto_ae (u := atTop) hstep ?_
  filter_upwards with a
  have hslope := (hdiff a).hasDerivAt.tendsto_slope
  have hreal : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (nhds (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hscaled : Tendsto (fun n : ℕ => (R / 2) * (1 / ((n : ℝ) + 1)))
      atTop (nhds (0 : ℝ)) := by
    simpa using hreal.const_mul (R / 2)
  have hq : Tendsto q atTop (nhds (0 : ℂ)) := by
    exact (Complex.continuous_ofReal.tendsto 0).comp hscaled
  have hbase : Tendsto (fun n : ℕ => z₀ + q n) atTop (nhds z₀) := by
    simpa using hq.const_add z₀
  have hne : ∀ᶠ n : ℕ in atTop, z₀ + q n ∈ ({z₀}ᶜ : Set ℂ) := by
    filter_upwards with n
    have hpos : (0 : ℝ) < (R / 2) * (1 / ((n : ℝ) + 1)) := by positivity
    simp only [mem_compl_iff, mem_singleton_iff]
    intro hcontra
    have hzero : q n = 0 := by
      apply add_left_cancel (a := z₀)
      simpa using hcontra
    have : (R / 2) * (1 / ((n : ℝ) + 1)) = 0 := Complex.ofReal_injective hzero
    linarith
  exact hslope.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hbase hne)

/-- A locally uniformly bounded holomorphic family has a holomorphic Bochner integral.  Unlike the
standard dominated-derivative theorem, callers only supply a bound for the family itself. -/
theorem differentiableAt_integral_of_cauchy_dominated
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℂ → α → ℂ} {z₀ : ℂ} {R : ℝ} {bound : α → ℝ}
    (hR : 0 < R)
    (hmeas : ∀ z ∈ ball z₀ R, AEStronglyMeasurable (F z) μ)
    (hdiff : ∀ a : α, DifferentiableOn ℂ (fun z : ℂ => F z a) (ball z₀ R))
    (hbound : ∀ a : α, ∀ z ∈ ball z₀ R, ‖F z a‖ ≤ bound a)
    (hboundInt : Integrable bound μ) :
    DifferentiableAt ℂ (fun z : ℂ => ∫ a : α, F z a ∂μ) z₀ := by
  have hzmem : z₀ ∈ ball z₀ R := mem_ball_self hR
  have hFint : Integrable (F z₀) μ := by
    exact Integrable.mono' hboundInt (hmeas z₀ hzmem)
      (Filter.Eventually.of_forall fun a => hbound a z₀ hzmem)
  have hderivMeas : AEStronglyMeasurable
      (fun a : α => deriv (fun z : ℂ => F z a) z₀) μ :=
    aestronglyMeasurable_deriv_param_complex hR hmeas
      (fun a => (hdiff a).differentiableAt (isOpen_ball.mem_nhds hzmem))
  have hderivBound : ∀ a : α, ∀ z ∈ ball z₀ (R / 2),
      ‖deriv (fun w : ℂ => F w a) z‖ ≤ (2 / R) * bound a := by
    intro a z hz
    have hc := norm_deriv_le_of_bounded_on_ball hR (hdiff a) (hbound a) z hz
    calc
      ‖deriv (fun w : ℂ => F w a) z‖ ≤ 2 * bound a / R := hc
      _ = (2 / R) * bound a := by ring
  have hboundInt' : Integrable (fun a => (2 / R) * bound a) μ :=
    hboundInt.const_mul (2 / R)
  have hdiff' : ∀ᵐ a : α ∂μ, ∀ z ∈ ball z₀ (R / 2),
      HasDerivAt (fun w : ℂ => F w a) (deriv (fun w : ℂ => F w a) z) z := by
    filter_upwards with a
    intro z hz
    exact ((hdiff a).differentiableAt
      (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hz))).hasDerivAt
  have hFmeas : ∀ᶠ z : ℂ in nhds z₀, AEStronglyMeasurable (F z) μ := by
    filter_upwards [ball_mem_nhds z₀ (by positivity : 0 < R / 2)] with z hz
    exact hmeas z (ball_subset_ball (by linarith) hz)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F)
    (F' := fun z a => deriv (fun w : ℂ => F w a) z)
    (bound := fun a => (2 / R) * bound a)
    (ball_mem_nhds z₀ (by positivity : 0 < R / 2))
    hFmeas hFint hderivMeas
    (Filter.Eventually.of_forall fun a z hz => hderivBound a z hz)
    hboundInt' hdiff').2.differentiableAt

end ResiduesAtInfinity.Auxiliary
end

/-!
## One ordinary pole location for each double exponential contour

Keep the exponential weight on a fixed contour and translate only the
remaining kernel. The apparent loss as the logarithmic sheet approaches
the real axis is offset by the Jacobian. This gives a bound uniform on
each closed upper half-plane of positive height. At the periods of the
weight, translation recovers the successive contours. Composing with the
inner exponential gives the denominator `1 + 2 ^ (2 ^ z)`.
-/

section

open Complex Set MeasureTheory Filter Metric
open scoped Real Topology
noncomputable section

namespace ResiduesAtInfinity

local notation "c" => Real.log 2

/-- Jacobian times the cosecant on the principal logarithmic sheet. -/
def kernel (v : ℂ) : ℂ := (c * v * (2 * I * sin (π * sheet v)))⁻¹

private theorem sine_identity (z : ℂ) :
    2 * I * sin (π * z) = exp (π * z * I) - exp (-(π * z) * I) := by
  rw [Complex.sin]
  calc
    _ = (exp (-(π * z) * I) - exp (π * z * I)) * I ^ 2 := by ring
    _ = _ := by rw [Complex.I_sq]; ring

private theorem sine_lower (z : ℂ) (hz : 0 ≤ z.im) :
    π * z.im ≤ ‖2 * I * sin (π * z)‖ := by
  rw [sine_identity, norm_sub_rev]
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [Complex.norm_exp, Complex.norm_exp, Complex.mul_I_re, Complex.neg_im, neg_neg,
    Complex.mul_I_re, Complex.im_ofReal_mul]
  linarith only [Real.add_one_le_exp (π * z.im),
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg Real.pi_pos.le hz))]

private theorem denominator_lower {v : ℂ} (hv : 0 < v.im) :
    π * v.im ≤ ‖c * v * (2 * I * sin (π * sheet v))‖ := by
  have harg := Complex.arg_nonneg_iff.mpr hv.le
  have hpos : 0 ≤ (sheet v).im := by
    rw [sheet, Complex.div_ofReal_im, Complex.log_im]
    exact div_nonneg harg hc.le
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg hc.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sine_lower _ hpos)
    (mul_nonneg hc.le (norm_nonneg v)))
  have h : v.im ≤ ‖v‖ * v.arg := by
    exact (Complex.norm_mul_sin_arg v).symm.le.trans
      (mul_le_mul_of_nonneg_left (Real.sin_le harg) (norm_nonneg v))
  rw [sheet, Complex.div_ofReal_im, Complex.log_im]
  calc
    _ ≤ π * (‖v‖ * v.arg) := mul_le_mul_of_nonneg_left h Real.pi_pos.le
    _ = _ := by have h0 := hc; field_simp

/-- Translation costs at most the reciprocal of the height in the inner plane. -/
theorem kernel_bound {v : ℂ} (hv : 0 < v.im) : ‖kernel v‖ ≤ (π * v.im)⁻¹ := by
  rw [kernel, norm_inv]
  exact inv_anti₀ (mul_pos Real.pi_pos hv) (denominator_lower hv)

theorem differentiableAt_kernel {v : ℂ} (hv : 0 < v.im) :
    DifferentiableAt ℂ kernel v := by
  have hd : c * v * (2 * I * sin (π * sheet v)) ≠ 0 :=
    norm_pos_iff.mp ((mul_pos Real.pi_pos hv).trans_le (denominator_lower hv))
  have hsl : v ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr hv.ne')
  have hs : DifferentiableAt ℂ sheet v :=
    (differentiableAt_id.clog hsl).div_const (c : ℂ)
  have hf : DifferentiableAt ℂ (fun u => c * u * (2 * I * sin (π * sheet u))) v := by
    fun_prop
  exact hf.inv hd

/-- Translate the kernel while keeping the weight on the original curve. -/
def translate (μ : Measure ℝ) (v w : ℝ → ℂ) (z : ℂ) :=
  ∫ u, w u * kernel (v u + z) ∂μ

private theorem move_height {a : ℝ} {v x z : ℂ} (hv : a ≤ v.im)
    (hz : z ∈ ball x ((a + x.im) / 2)) :
    (a + x.im) / 2 < (v + z).im := by
  rw [Metric.mem_ball, dist_eq_norm] at hz
  rw [Complex.add_im]
  have h := (neg_le_abs (z - x).im).trans (Complex.abs_im_le_norm _)
  rw [Complex.sub_im] at h
  linarith only [hz, h, hv]

private theorem diff_translate {μ : Measure ℝ} {v w : ℝ → ℂ} {a : ℝ}
    (hv : Measurable v) (h : ∀ u, a ≤ (v u).im)
    (hw : Measurable w) (hi : Integrable w μ) {x : ℂ} (hx : -a < x.im) :
    DifferentiableAt ℂ (translate μ v w) x := by
  have hr : 0 < (a + x.im) / 2 := by linarith only [hx]
  refine Auxiliary.differentiableAt_integral_of_cauchy_dominated
    (μ := μ) (F := fun z u => w u * kernel (v u + z))
    hr ?_ ?_ ?_ (hi.norm.mul_const (π * ((a + x.im) / 2))⁻¹)
  · intro z _
    apply Measurable.aestronglyMeasurable
    unfold kernel sheet
    fun_prop
  · intro u z hz
    have hpos := hr.trans (move_height (h u) hz)
    have hA : DifferentiableAt ℂ (fun y => v u + y) z := by fun_prop
    exact (((differentiableAt_kernel hpos).comp z hA).const_mul (w u)).differentiableWithinAt
  · intro u z hz
    have hp := move_height (h u) hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      ((kernel_bound (hr.trans hp)).trans (inv_anti₀ (mul_pos Real.pi_pos hr)
        (mul_le_mul_of_nonneg_left hp.le Real.pi_pos.le))) (norm_nonneg _)

/-- A fixed positive lower bound for the height allows analytic translation
down to that distance below the real axis. -/
theorem analyticAt_translate {μ : Measure ℝ} {v w : ℝ → ℂ} {a : ℝ}
    (hv : Measurable v) (h : ∀ u, a ≤ (v u).im)
    (hw : Measurable w) (hi : Integrable w μ) {x : ℂ} (hx : -a < x.im) :
    AnalyticAt ℂ (translate μ v w) x := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have hs : ∀ᶠ z in 𝓝 x, -a < z.im :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hx
  exact hs.mono fun _ hz => diff_translate hv h hw hi hz

private def rayShift (t a : ℝ) : ℂ → ℂ :=
  translate (volume.restrict (Ici 1)) (ray a) (fun u => envelope t (ray a u))

private def seamShift (t a b : ℝ) : ℂ → ℂ :=
  translate (volume.restrict (Icc a b)) (fun y => seam (max a y)) (fun y => I * envelope t (seam y))

/-- Keep the weight on the path from the second channel to the first.
Only the kernel is translated by the complex parameter. -/
def shiftedIntegral (t θ : ℝ) : ℂ → ℂ :=
  rayShift t (channel θ 0) - rayShift t (channel θ 1) -
    seamShift t (channel θ 0) (channel θ 1)

private theorem analyticAt_rayShift {t a : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hcos : 0 < Real.cos (c * a)) {z : ℂ} (hz : 0 ≤ z.im) :
    AnalyticAt ℂ (rayShift t a) z :=
  analyticAt_translate (a := a) (v := ray a) (w := fun u => envelope t (ray a u))
    (by unfold ray; fun_prop) (fun _ => by simp [ray]) (by unfold envelope ray; fun_prop)
    (integrable_envelope_ray ht hcos) ((neg_neg_of_pos ha).trans_le hz)

private theorem analyticAt_seamShift (t : ℝ) {a b : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 ≤ z.im) :
    AnalyticAt ℂ (seamShift t a b) z := by
  have h : Continuous (fun y => I * envelope t (seam y)) := by unfold envelope seam; fun_prop
  exact analyticAt_translate (μ := volume.restrict (Icc a b)) (a := a)
    (v := fun y => seam (max a y)) (by unfold seam; fun_prop) (fun _ => by simp [seam])
    h.measurable h.integrableOn_Icc ((neg_neg_of_pos ha).trans_le hz)

theorem analyticAt_shiftedIntegral {t θ : ℝ} (ht : 0 < t) (hθ : 0 < θ) (hθ' : θ < π / 2)
    {z : ℂ} (hz : 0 ≤ z.im) : AnalyticAt ℂ (shiftedIntegral t θ) z :=
  ((analyticAt_rayShift ht (channel_pos hθ 0) (channel_cos hθ hθ' 0) hz).sub
    (analyticAt_rayShift ht (channel_pos hθ 1) (channel_cos hθ hθ' 1) hz)).sub
    (analyticAt_seamShift t (channel_pos hθ 0) hz)

/-- The k-th purely imaginary period of the weight. -/
def height (k : ℕ) := (k : ℝ) * (2 * π) / c

theorem envelope_period (t : ℝ) (v : ℂ) (k : ℕ) :
    envelope t (v + height k * I) = envelope t v := by
  have e : (c : ℂ) * (height k * I) = (k : ℂ) * (2 * π * I) := by
    rw [← mul_assoc, ← Complex.ofReal_mul, height, mul_div_cancel₀ _ hc.ne']
    push_cast
    rw [mul_assoc]
  rw [envelope, envelope, mul_add, e, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private theorem kernel_mul (t : ℝ) (v : ℂ) :
    envelope t v * kernel v = pull t v / (2 * I * sin (π * sheet v)) := by
  rw [kernel, pull, envelope, div_div, div_eq_mul_inv]

private theorem shifted_ray (t a : ℝ) (k : ℕ) :
    rayShift t a (height k * I) = rayIntegral t (a + height k) := by
  unfold rayShift translate rayIntegral
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have he : ray (a + height k) u = ray a u + height k * I := by
    rw [ray, ray, Complex.ofReal_add, add_mul, add_assoc]
  dsimp only
  rw [he, ← kernel_mul, envelope_period]

private theorem shifted_seam (t : ℝ) {a b : ℝ} (hab : a ≤ b) (k : ℕ) :
    seamShift t a b (height k * I) = seamIntegral t (a + height k) (b + height k) := by
  let f (y : ℝ) := I * pull t (seam y) / (2 * I * sin (π * sheet (seam y)))
  have he : (∫ y in Icc a b, f (y + height k)) =
      ∫ y in Icc (a + height k) (b + height k), f y := by
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab,
      ← intervalIntegral.integral_of_le (add_le_add_left hab (height k))]
    exact intervalIntegral.integral_comp_add_right f (height k)
  refine Eq.trans ?_ he
  unfold seamShift translate
  refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
  have hs : seam (y + height k) = seam y + height k * I := by
    rw [seam, seam, Complex.ofReal_add, add_mul, add_assoc]
  dsimp only [f]
  rw [max_eq_right hy.1, hs, mul_div_assoc, ← kernel_mul, envelope_period, mul_assoc]

/-- Integer translates of the single fixed path recover the successive contours. -/
theorem shiftedIntegral_eq (t θ : ℝ) (k : ℕ) :
    shiftedIntegral t θ (height k * I) =
      contourIntegral t (channel θ k) (channel θ (k + 1)) := by
  have h₀ : channel θ 0 + height k = channel θ k := by
    rw [channel, channel, height, Nat.cast_zero, zero_mul, add_zero, ← add_div]
  have h₁ : channel θ 1 + height k = channel θ (k + 1) := by
    rw [channel, channel, height, Nat.cast_one, Nat.cast_succ, ← add_div]
    ring
  rw [shiftedIntegral, Pi.sub_apply, Pi.sub_apply, shifted_ray, shifted_ray,
    shifted_seam t (channel_step θ 0).le, h₀, h₁, contourIntegral]

/-- Principal location above the k-th positive odd multiple of πi. -/
def location (k : ℕ) := sheet (order k)

/-- The inner exponential, with base two. -/
def inner (z : ℂ) := exp (c * z)

/-- Denominator whose simple zeros encode the different decay regions. -/
def divisor (z : ℂ) : ℂ := 1 + exp (c * inner z)

/-- The translation parameter vanishes at the first location. -/
def displacement (z : ℂ) := inner z - order 0

/-- Multiplication by the derivative of the denominator at its zeros gives
unit residue normalization. -/
def numerator (t θ : ℝ) (z : ℂ) :=
  -(c : ℂ)^2 * inner z * shiftedIntegral t θ (displacement z)

private theorem logTwo_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'

theorem divisor_eq (z : ℂ) : divisor z = 1 + (2 : ℂ) ^ ((2 : ℂ) ^ z) := by
  have h : log (2 : ℂ) = (c : ℂ) := by
    simpa only [Complex.ofReal_ofNat] using
      (Complex.ofReal_log (show (0 : ℝ) ≤ 2 by norm_num)).symm
  rw [divisor, inner, Complex.cpow_def_of_ne_zero two_ne_zero,
    Complex.cpow_def_of_ne_zero two_ne_zero, h]

private theorem order_ne (k : ℕ) : order k ≠ 0 := by
  have h : 0 < (2 * (k : ℝ) + 1) * π := by positivity
  exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr h.ne') I_ne_zero) logTwo_ne

theorem inner_location (k : ℕ) : inner (location k) = order k := by
  rw [inner, location, sheet, mul_div_cancel₀ _ logTwo_ne, Complex.exp_log (order_ne k)]

theorem displacement_location (k : ℕ) : displacement (location k) = height k * I := by
  rw [displacement, inner_location, order, order, pole, pole, height]
  push_cast
  ring

private theorem outer_exp (k : ℕ) : exp (c * inner (location k)) = -1 := by
  rw [inner_location, order, mul_div_cancel₀ _ logTwo_ne, exp_pole]

theorem divisor_zero (k : ℕ) : divisor (location k) = 0 := by
  rw [divisor, outer_exp, add_neg_cancel]

theorem divisor_deriv (k : ℕ) :
    HasDerivAt divisor (-(c : ℂ)^2 * order k) (location k) := by
  have h : HasDerivAt inner (inner (location k) * c) (location k) := by
    simpa only [inner, mul_one] using! (((hasDerivAt_id' (location k)).const_mul (c : ℂ)).cexp)
  have hd := ((h.const_mul (c : ℂ)).cexp).const_add 1
  rw [outer_exp, inner_location] at hd
  convert! hd using 1
  ring

private theorem analyticAt_inner (z : ℂ) : AnalyticAt ℂ inner z := by
  exact (analyticAt_const.fun_mul analyticAt_id).cexp

theorem analyticAt_numerator {t θ : ℝ} (ht : 0 < t) (hθ : 0 < θ) (hθ' : θ < π / 2)
    (k : ℕ) : AnalyticAt ℂ (numerator t θ) (location k) := by
  have hp : 0 ≤ (displacement (location k)).im := by
    rw [displacement_location, Complex.mul_I_im, Complex.ofReal_re, height]
    exact div_nonneg (by positivity) hc.le
  have hi := analyticAt_inner (location k)
  have hd : AnalyticAt ℂ displacement (location k) := hi.fun_sub analyticAt_const
  exact (analyticAt_const.fun_mul hi).fun_mul
    ((analyticAt_shiftedIntegral ht hθ hθ' hp).comp hd)

/-- One pole location for each individual contour. If the integral vanishes,
the quotient has a removable singularity instead. -/
theorem individual_residue {t θ : ℝ} (ht : 0 < t) (hθ : 0 < θ) (hθ' : θ < π / 2)
    (k : ℕ) :
    Tendsto (fun z => (z - location k) * (numerator t θ z / (1 + (2 : ℂ) ^ ((2 : ℂ) ^ z))))
      (𝓝[≠] (location k)) (𝓝 (contourIntegral t (channel θ k) (channel θ (k+1)))) := by
  have hd : -(c : ℂ)^2 * order k ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ logTwo_ne)) (order_ne k)
  have hn := (analyticAt_numerator ht hθ hθ' k).continuousAt
  have h := (hn.tendsto.mono_left (nhdsWithin_le_nhds (s := {location k}ᶜ))).div
    (divisor_deriv k).tendsto_slope hd
  have he : numerator t θ (location k) / (-(c : ℂ)^2 * order k) =
      contourIntegral t (channel θ k) (channel θ (k+1)) := by
    rw [numerator, displacement_location, inner_location, shiftedIntegral_eq, mul_div_cancel_left₀ _ hd]
  rw [he] at h
  refine h.congr' (Eventually.of_forall ?_)
  intro z
  rw [Pi.div_apply, slope_def_field, divisor_zero, sub_zero, divisor_eq, div_div_eq_mul_div]
  ring

/-- At each location the denominator has a simple zero, the numerator is analytic,
and the residue is both the individual contour and the sum of real integrals. -/
theorem individual_contour_formula {x θ : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hθ : 0 < θ) (hθ' : θ < π / 2) (k : ℕ) :
    let t := -Real.log x
    let value := contourIntegral t (channel θ k) (channel θ (k+1))
    Real.exp (-t) = x ∧ AnalyticAt ℂ (numerator t θ) (location k) ∧
      divisor (location k) = 0 ∧ HasDerivAt divisor (-(c : ℂ)^2 * order k) (location k) ∧
      -(c : ℂ)^2 * order k ≠ 0 ∧
      Tendsto (fun z => (z - location k) *
          (numerator t θ z / (1 + (2 : ℂ) ^ ((2 : ℂ) ^ z))))
        (𝓝[≠] (location k)) (𝓝 value) ∧
      HasSum (gammaCoefficient t k) value := by
  have ht := neg_pos.mpr (Real.log_neg hx hx')
  exact ⟨by rw [neg_neg, Real.exp_log hx], analyticAt_numerator ht hθ hθ' k,
    divisor_zero k, divisor_deriv k,
    mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ logTwo_ne)) (order_ne k),
    individual_residue ht hθ hθ' k, hasSum_gammaCoefficient ht hθ hθ' k⟩

end ResiduesAtInfinity
end
end

/-!
## Primitives on a right half-plane

A holomorphic function on `{Re s > a}` has a primitive there (`isExactOn_rightHalfPlane`).

**Proof.**  The half-plane is the increasing union of the discs `B(a + k, k)`, `k ≥ 1`, all of
which contain `a + 1`.  The primitives on these discs normalized to vanish at `a + 1` agree on
overlaps (identity theorem for functions with equal derivatives on a disc), so they glue.
-/

section

open Complex Metric Set

namespace ResiduesAtInfinity.Auxiliary

theorem halfPlaneDisc_subset (a : ℝ) (k : ℕ) : ball (((a + k : ℝ)) : ℂ) k ⊆ {s : ℂ | a < s.re} := by
  intro s hs
  rw [mem_ball_iff_norm] at hs
  have h := Complex.abs_re_le_norm (s - ((a + k : ℝ) : ℂ))
  rw [Complex.sub_re, Complex.ofReal_re] at h
  have := neg_abs_le (s.re - (a + k))
  show a < s.re
  linarith

theorem halfPlaneDisc_mono (a : ℝ) {k m : ℕ} (h : k ≤ m) :
    ball (((a + k : ℝ)) : ℂ) k ⊆ ball (((a + m : ℝ)) : ℂ) m := by
  intro s hs
  rw [mem_ball_iff_norm] at hs ⊢
  have hkm : (k : ℝ) ≤ m := by exact_mod_cast h
  have hc : ‖(((a + k : ℝ)) : ℂ) - ((a + m : ℝ) : ℂ)‖ = m - k := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show a + k - (a + m) = -((m : ℝ) - k) by ring, abs_neg, abs_of_nonneg (by linarith)]
  calc ‖s - ((a + m : ℝ) : ℂ)‖
      ≤ ‖s - ((a + k : ℝ) : ℂ)‖ + ‖(((a + k : ℝ)) : ℂ) - ((a + m : ℝ) : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < k + (m - k) := by rw [hc]; linarith
    _ = m := by ring

theorem base_mem_halfPlaneDisc (a : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (((a + 1 : ℝ)) : ℂ) ∈ ball (((a + k : ℝ)) : ℂ) k := by
  rw [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    show a + 1 - (a + k) = -((k : ℝ) - 1) by ring, abs_neg]
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [abs_of_nonneg (by linarith)]
  linarith

theorem exists_mem_halfPlaneDisc {a : ℝ} {s : ℂ} (hs : a < s.re) :
    ∃ k : ℕ, 1 ≤ k ∧ s ∈ ball (((a + k : ℝ)) : ℂ) k := by
  set x := s.re - a with hx
  have hx0 : 0 < x := by rw [hx]; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 ((x ^ 2 + s.im ^ 2) / (2 * x)))
  refine ⟨k, by exact_mod_cast (le_max_left _ _).trans hk.le, ?_⟩
  rw [mem_ball_iff_norm]
  have hk2 : (x ^ 2 + s.im ^ 2) / (2 * x) < k := (le_max_right _ _).trans_lt hk
  rw [div_lt_iff₀ (by positivity)] at hk2
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hk.le)
  have hsq : ‖s - ((a + k : ℝ) : ℂ)‖ ^ 2 < (k : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    have : s.re - (a + k) = x - k := by rw [hx]; ring
    rw [this]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 hk0.le hsq

/-- **Primitives on a right half-plane.** -/
theorem isExactOn_rightHalfPlane {f : ℂ → ℂ} {a : ℝ}
    (hf : DifferentiableOn ℂ f {s : ℂ | a < s.re}) : IsExactOn f {s : ℂ | a < s.re} := by
  have hP : ∀ k : ℕ, ∃ g : ℂ → ℂ, g ((a + 1 : ℝ) : ℂ) = 0 ∧
      ∀ x ∈ ball (((a + k : ℝ)) : ℂ) k, HasDerivAt g (f x) x := fun k =>
    ((hf.mono (halfPlaneDisc_subset a k)).isExactOn_ball).with_val_at _ 0
  choose P hP0 hPd using hP
  have hcompat : ∀ k m : ℕ, 1 ≤ k → k ≤ m →
      EqOn (P k) (P m) (ball (((a + k : ℝ)) : ℂ) k) := by
    intro k m hk hkm
    have hsub := halfPlaneDisc_mono a hkm
    exact isOpen_ball.eqOn_of_deriv_eq (convex_ball _ _).isPreconnected
      (fun x hx => (hPd k x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hPd m x (hsub hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hPd k x hx).deriv, (hPd m x (hsub hx)).deriv])
      (base_mem_halfPlaneDisc a hk) (by rw [hP0 k, hP0 m])
  classical
  set K : ℂ → ℕ := fun s => if h : a < s.re then Classical.choose (exists_mem_halfPlaneDisc h)
    else 0 with hK
  refine ⟨fun s => P (K s) s, fun s hs => ?_⟩
  have hs' : a < s.re := hs
  have hKs := Classical.choose_spec (exists_mem_halfPlaneDisc hs')
  have hKdef : K s = Classical.choose (exists_mem_halfPlaneDisc hs') := by rw [hK]; simp [hs']
  rw [← hKdef] at hKs
  refine (hPd (K s) s hKs.2).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hKs.2] with y hy
  have hy' : a < y.re := halfPlaneDisc_subset a (K s) hy
  have hKy := Classical.choose_spec (exists_mem_halfPlaneDisc hy')
  have hKydef : K y = Classical.choose (exists_mem_halfPlaneDisc hy') := by rw [hK]; simp [hy']
  rw [← hKydef] at hKy
  show P (K y) y = P (K s) y
  rcases le_total (K y) (K s) with h | h
  · exact hcompat _ _ hKy.1 h hKy.2
  · exact (hcompat _ _ hKs.1 h hy).symm

end ResiduesAtInfinity.Auxiliary
end

/-!
## Dependence of a double exponential contour on its two ends

In the upper half-plane the transformed integrand has a primitive. Within
a closed strip of uniform decay the vertical oscillation of this primitive
vanishes at the right end. Thus the two limiting values depend only on
the decay regions, even for paths of unbounded speed.
-/

section

open Complex Set MeasureTheory Filter
open scoped Real Topology
noncomputable section

namespace ResiduesAtInfinity

local notation "c" => Real.log 2

/-- The path escapes to the right in a closed strip of uniform decay containing
the horizontal ray of height `a`. The strip stays above the real axis. -/
def EndsIn (g : ℝ → ℂ) (a : ℝ) : Prop :=
  Tendsto (fun u => (g u).re) atTop atTop ∧
    ∃ l h δ : ℝ, 0 < l ∧ a ∈ Icc l h ∧ 0 < δ ∧
      (∀ y ∈ Icc l h, δ ≤ Real.cos (c * y)) ∧
      ∀ᶠ u in atTop, (g u).im ∈ Icc l h

private def integrand (t : ℝ) (z : ℂ) := envelope t z * kernel z

private theorem integrand_eq (t : ℝ) (z : ℂ) :
    integrand t z = pull t z / (2 * I * sin (π * sheet z)) := by
  rw [integrand, kernel, pull, envelope, div_div, div_eq_mul_inv]

private theorem diff_integrand (t : ℝ) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (integrand t) z := by
  have he : DifferentiableAt ℂ (envelope t) z := by unfold envelope; fun_prop
  exact he.mul (differentiableAt_kernel hz)

/-- Rotate the right half-plane primitive back through a quarter turn. -/
private theorem upper_primitive (t : ℝ) :
    ∃ F : ℂ → ℂ, ∀ z : ℂ, 0 < z.im → HasDerivAt F (integrand t z) z := by
  let w : ℂ → ℂ := fun s => integrand t (s * I) * I
  have hw : DifferentiableOn ℂ w {s : ℂ | 0 < s.re} := by
    intro s hs
    have hp : 0 < (s * I).im := by rw [Complex.mul_I_im]; exact hs
    have hr : DifferentiableAt ℂ (fun z => z * I) s := by fun_prop
    exact (((diff_integrand t hp).comp s hr).mul_const I).differentiableWithinAt
  obtain ⟨P, hP⟩ := Auxiliary.isExactOn_rightHalfPlane hw
  refine ⟨fun z => P (z * -I), fun z hz => ?_⟩
  have hp : 0 < (z * -I).re := by
    simpa only [mul_neg, Complex.neg_re, Complex.mul_I_re, neg_neg] using hz
  have hd := (hP (z * -I) hp).comp z ((hasDerivAt_id' z).mul_const (-I))
  simpa only [w, Function.comp_def, one_mul, mul_assoc, neg_mul, mul_neg, Complex.I_mul_I,
    neg_neg, mul_one] using hd

private theorem path_increment {t : ℝ} {F : ℂ → ℂ}
    (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (integrand t z) z)
    {g g' : ℝ → ℂ} (hd : ∀ r, HasDerivAt g (g' r) r) (hc : Continuous g')
    {a b : ℝ} (hp : ∀ r ∈ uIcc a b, 0 < (g r).im) :
    (∫ r in a..b, integrand t (g r) * g' r) = F (g b) - F (g a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F ∘ g)
    (fun r hr => (hF _ (hp r hr)).comp r (hd r)) ?_
  apply ContinuousOn.intervalIntegrable
  intro r hr
  have hw := (diff_integrand t (hp r hr)).continuousAt.comp (hd r).continuousAt
  exact (hw.mul hc.continuousAt).continuousWithinAt

private theorem horizontal_deriv (a u : ℝ) : HasDerivAt (ray a) 1 u := by
  simpa only [ray, Complex.ofReal_one] using!
    ((hasDerivAt_id' u).ofReal_comp.add_const ((a : ℂ) * I))

private theorem vertical_deriv (x y : ℝ) : HasDerivAt (fun r => ray r x) I y := by
  simpa only [ray, Complex.ofReal_one, one_mul] using!
    (((hasDerivAt_id' y).ofReal_comp.mul_const I).const_add (x : ℂ))

private theorem seam_increment {t a b : ℝ} {F : ℂ → ℂ}
    (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (integrand t z) z)
    (ha : 0 < a) (hab : a ≤ b) :
    seamIntegral t a b = F (seam b) - F (seam a) := by
  have hd (r : ℝ) : HasDerivAt seam I r := by
    simpa only [ray, seam, Complex.ofReal_one] using! vertical_deriv 1 r
  have hp (r : ℝ) (hr : r ∈ uIcc a b) : 0 < (seam r).im := by
    rw [uIcc_of_le hab] at hr
    simpa [seam] using ha.trans_le hr.1
  rw [← path_increment hF (g' := fun _ => I) hd continuous_const hp,
    intervalIntegral.integral_of_le hab, seamIntegral, integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
  rw [integrand_eq, mul_div_assoc, mul_comm I]

/-- Integrate the primitive derivative along the reference ray out to infinity. -/
private theorem primitive_ray {t a : ℝ} {F : ℂ → ℂ}
    (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (integrand t z) z)
    (ht : 0 < t) (ha : 0 < a) (hcos : 0 < Real.cos (c * a)) :
    Tendsto (fun u => F (ray a u)) atTop (𝓝 (rayIntegral t a + F (seam a))) := by
  have hp (u : ℝ) : 0 < (ray a u).im := by simpa [ray] using ha
  have hi : IntegrableOn (fun u => integrand t (ray a u)) (Ici (1 : ℝ)) := by
    have hm : Measurable (fun u => integrand t (ray a u)) := by
      unfold integrand envelope kernel ray sheet
      fun_prop
    refine ((Integrable.norm (integrable_envelope_ray ht hcos)).mul_const (π * a)⁻¹).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun u => ?_)
    rw [integrand, norm_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [ray] using kernel_bound (hp u)) (norm_nonneg _)
  have hv : (∫ u in Ioi (1 : ℝ), integrand t (ray a u)) = rayIntegral t a := by
    rw [← integral_Ici_eq_integral_Ioi, rayIntegral]
    exact setIntegral_congr_fun measurableSet_Ici fun u _ => integrand_eq t (ray a u)
  have h := intervalIntegral_tendsto_integral_Ioi 1 (hi.mono_set Ioi_subset_Ici_self)
    (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)
  rw [hv] at h
  refine (h.add_const (F (seam a))).congr' (Eventually.of_forall fun u => ?_)
  have he := path_increment hF (g' := fun _ => 1) (horizontal_deriv a) continuous_const
    (a := 1) (b := u) (fun r _ => hp r)
  have hs : ray a 1 = seam a := by simp [ray, seam]
  simpa only [mul_one, hs, sub_add_cancel] using congrArg (· + F (seam a)) he

/-- The decay estimate is uniform along the whole vertical comparison segment. -/
private theorem strip_bound {t l δ y : ℝ} (ht : 0 < t) (hl : 0 < l)
    (hy : l ≤ y) (hcos : δ ≤ Real.cos (c * y)) (x : ℝ) :
    ‖integrand t (ray y x) * I‖ ≤
      Real.exp (-(t * δ) * Real.exp (c * x)) * (π * l)⁻¹ := by
  have hp : 0 < (ray y x).im := by simpa [ray] using hl.trans_le hy
  have him : l ≤ (ray y x).im := by simpa [ray] using hy
  rw [norm_mul, Complex.norm_I, mul_one, integrand, norm_mul, norm_envelope_ray]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) ((kernel_bound hp).trans ?_)
    (norm_nonneg _) (Real.exp_pos _).le
  · exact mul_le_mul_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left hcos ht.le))
      (Real.exp_pos _).le
  · exact inv_anti₀ (mul_pos Real.pi_pos hl) (mul_le_mul_of_nonneg_left him Real.pi_pos.le)

private theorem strip_increment {t l h δ a : ℝ} {F : ℂ → ℂ}
    (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (integrand t z) z)
    (ht : 0 < t) (hl : 0 < l) (ha : a ∈ Icc l h)
    (hcos : ∀ y ∈ Icc l h, δ ≤ Real.cos (c * y))
    {z : ℂ} (hz : z.im ∈ Icc l h) :
    ‖F z - F (ray a z.re)‖ ≤
      Real.exp (-(t * δ) * Real.exp (c * z.re)) * (π * l)⁻¹ * (h - l) := by
  have hd (y : ℝ) (hy : y ∈ Icc l h) :
      HasDerivWithinAt (fun r => F (ray r z.re)) (integrand t (ray y z.re) * I) (Icc l h) y := by
    have hp : 0 < (ray y z.re).im := by simpa [ray] using hl.trans_le hy.1
    exact ((hF _ hp).comp y (vertical_deriv z.re y)).hasDerivWithinAt
  have hb := (convex_Icc l h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => F (ray r z.re)) (f' := fun y => integrand t (ray y z.re) * I)
    hd (fun y hy => strip_bound ht hl hy.1 (hcos y hy) z.re) ha hz
  rw [show ray z.im z.re = z from Complex.re_add_im z] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  exact ⟨sub_le_sub hz.2 ha.1, sub_le_sub ha.2 hz.1⟩

/-- An arbitrary end and its reference ray have the same limiting primitive. -/
private theorem primitive_end {t a : ℝ} {F : ℂ → ℂ} {g : ℝ → ℂ}
    (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (integrand t z) z)
    (ht : 0 < t) (ha : 0 < a) (hcos : 0 < Real.cos (c * a)) (hg : EndsIn g a) :
    Tendsto (fun u => F (g u)) atTop (𝓝 (rayIntegral t a + F (seam a))) := by
  obtain ⟨hx, l, h, δ, hl, ha', hδ, hstrip, hy⟩ := hg
  have he := Real.tendsto_exp_atTop.comp (hx.const_mul_atTop (Real.log_pos one_lt_two))
  have he' := Real.tendsto_exp_atBot.comp
    (he.const_mul_atTop_of_neg (neg_neg_of_pos (mul_pos ht hδ)))
  have hz : Tendsto (fun u => F (g u) - F (ray a (g u).re)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun u => Real.exp (-(t * δ) * Real.exp (c * (g u).re)) *
      (π * l)⁻¹ * (h - l)) (hy.mono fun _ hu => strip_increment hF ht hl ha' hstrip hu) ?_
    simpa only [zero_mul, Function.comp_apply] using
      (he'.mul_const (π * l)⁻¹).mul_const (h - l)
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using
    hz.add ((primitive_ray hF ht ha hcos).comp hx)

/-- The two endpoints can go to infinity independently. The improper integral
depends only on the ordered pair of decay regions. -/
theorem contour_limit_of_ends_independent {t θ : ℝ}
    (ht : 0 < t) (hθ : 0 < θ) (hθ' : θ < π / 2)
    (k : ℕ) {g g' : ℝ → ℂ} (hp : ∀ r, 0 < (g r).im)
    (hd : ∀ r, HasDerivAt g (g' r) r) (hc : Continuous g')
    (hin : EndsIn (fun u => g (-u)) (channel θ (k + 1))) (hout : EndsIn g (channel θ k))
    {α : Type*} {l : Filter α} {R S : α → ℝ} (hR : Tendsto R l atTop) (hS : Tendsto S l atTop) :
    Tendsto (fun u => ∫ r in -(R u)..S u, (envelope t (g r) * kernel (g r)) * g' r)
      l (𝓝 (contourIntegral t (channel θ k) (channel θ (k + 1)))) := by
  obtain ⟨F, hF⟩ := upper_primitive t
  have h₁ := primitive_end hF ht (channel_pos hθ k) (channel_cos hθ hθ' k) hout
  have h₂ := primitive_end hF ht (channel_pos hθ (k + 1)) (channel_cos hθ hθ' (k + 1)) hin
  have he : contourIntegral t (channel θ k) (channel θ (k + 1)) =
      (rayIntegral t (channel θ k) + F (seam (channel θ k))) -
      (rayIntegral t (channel θ (k + 1)) + F (seam (channel θ (k + 1)))) := by
    rw [contourIntegral, seam_increment hF (channel_pos hθ k) (channel_step θ k).le]
    ring
  rw [he]
  refine ((h₁.comp hS).sub (h₂.comp hR)).congr' (Eventually.of_forall fun u => ?_)
  exact (path_increment hF hd hc (a := -(R u)) (b := S u) (fun r _ => hp r)).symm

/-- Every continuously differentiable path in the upper half-plane entering
from the higher channel and leaving by the lower one has the same improper
integral as the representative with horizontal rays and a vertical seam. -/
theorem contour_limit_of_ends {t θ : ℝ} (ht : 0 < t) (hθ : 0 < θ) (hθ' : θ < π / 2)
    (k : ℕ) {g g' : ℝ → ℂ} (hp : ∀ r, 0 < (g r).im)
    (hd : ∀ r, HasDerivAt g (g' r) r) (hc : Continuous g')
    (hin : EndsIn (fun u => g (-u)) (channel θ (k + 1))) (hout : EndsIn g (channel θ k)) :
    Tendsto (fun R : ℝ => ∫ r in -R..R, (envelope t (g r) * kernel (g r)) * g' r)
      atTop (𝓝 (contourIntegral t (channel θ k) (channel θ (k + 1)))) :=
  contour_limit_of_ends_independent ht hθ hθ' k hp hd hc hin hout tendsto_id tendsto_id

end ResiduesAtInfinity
end
end

/-!
## Normalizing the translated cosecant kernel

The logarithmic sheet has constant imaginary part on the positive imaginary
axis. The reciprocal kernel there therefore grows at most linearly in the
height. After normalization the kernel stays bounded on the disk of half
that height. Schwarz's lemma makes its oscillation over fixed displacements
tend to zero.
-/

section

open Complex Filter Metric Set
open scoped Real Topology
noncomputable section

namespace ResiduesAtInfinity

local notation "c" => Real.log 2

theorem height_pos {k : ℕ} (hk : 0 < k) : 0 < height k :=
  div_pos (mul_pos (Nat.cast_pos.mpr hk) (mul_pos two_pos Real.pi_pos)) hc

/-- Normalize at the imaginary translate corresponding to the `k`th period. -/
def scale (k : ℕ) : ℂ := (kernel (height k * I))⁻¹

private theorem sheet_angle {h : ℝ} (hh : 0 < h) :
    (π * sheet (h * I)).im = π * ((π / 2) / c) := by
  rw [Complex.im_ofReal_mul, sheet, Complex.div_ofReal_im, Complex.log_im,
    Complex.arg_real_mul _ hh, Complex.arg_I]

private theorem scale_mul_kernel {k : ℕ} (hk : 0 < k) :
    scale k * kernel (height k * I) = 1 := by
  have hh := height_pos hk
  have hs : sin (π * sheet (height k * I)) ≠ 0 := by
    refine Complex.sin_ne_zero_iff.mpr ?_
    intro m hm
    have hp : 0 < (π * sheet (height k * I)).im := by
      rw [sheet_angle hh]
      exact mul_pos Real.pi_pos (div_pos Real.pi_div_two_pos hc)
    rw [hm] at hp
    simp at hp
  apply inv_mul_cancel₀
  exact inv_ne_zero (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne')
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hh.ne') Complex.I_ne_zero))
    (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hs))

private theorem sine_upper (z : ℂ) :
    ‖2 * I * sin z‖ ≤ Real.exp z.im + Real.exp (-z.im) := by
  rw [show 2 * I * sin z = 2 * sin z * I by ring, Complex.two_sin, norm_mul,
    Complex.norm_I, mul_one, norm_mul, Complex.norm_I, mul_one]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_exp, Complex.norm_exp, Complex.mul_I_re, Complex.neg_im,
    neg_neg, Complex.mul_I_re]

/-- Only the Jacobian can grow along the positive imaginary axis. -/
theorem scale_bound : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k → ‖scale k‖ ≤ C * height k := by
  refine ⟨c * (Real.exp (π * ((π / 2) / c)) + Real.exp (-(π * ((π / 2) / c)))),
    mul_pos hc (add_pos (Real.exp_pos _) (Real.exp_pos _)), ?_⟩
  intro k hk
  have hh := height_pos hk
  have hs := sine_upper (π * sheet (height k * I))
  rw [sheet_angle hh] at hs
  rw [scale, kernel, inv_inv, norm_mul, norm_mul, Complex.norm_of_nonneg hc.le,
    norm_mul, Complex.norm_of_nonneg hh.le, Complex.norm_I, mul_one]
  refine (mul_le_mul_of_nonneg_left hs (mul_nonneg hc.le hh.le)).trans ?_
  exact le_of_eq (by ring)

/-- The disk of radius half the height stays uniformly above the real axis. -/
private theorem im_lower {h : ℝ} {z : ℂ} (hz : z ∈ ball (h * I) (h / 2)) :
    h / 2 < z.im := by
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hd := (neg_le_abs (z - h * I).im).trans (Complex.abs_im_le_norm _)
  rw [Complex.sub_im, Complex.mul_I_im, Complex.ofReal_re] at hd
  linarith only [hd, hz]

private theorem scaled_kernel_dist {k : ℕ} (hk : 0 < k) {C : ℝ}
    (hs : ‖scale k‖ ≤ C * height k) {v : ℂ} (hv : ‖v‖ < height k / 2) :
    dist (scale k * kernel (v + height k * I)) 1 ≤ (2 * C / π + 1) / (height k / 2) * ‖v‖ := by
  have hh := height_pos hk
  have hr := half_pos hh
  have hd : DifferentiableOn ℂ (fun z => scale k * kernel z)
      (ball (height k * I) (height k / 2)) := by
    intro z hz
    exact ((differentiableAt_kernel (hr.trans (im_lower hz))).const_mul _).differentiableWithinAt
  have hm : MapsTo (fun z => scale k * kernel z) (ball (height k * I) (height k / 2))
      (closedBall (scale k * kernel (height k * I)) (2 * C / π + 1)) := by
    intro z hz
    have hi := im_lower hz
    rw [Metric.mem_closedBall, dist_eq_norm, scale_mul_kernel hk]
    refine (norm_sub_le _ _).trans (add_le_add ?_ norm_one.le)
    rw [norm_mul]
    have hb := (kernel_bound (hr.trans hi)).trans (inv_anti₀ (mul_pos Real.pi_pos hr)
      (mul_le_mul_of_nonneg_left hi.le Real.pi_pos.le))
    refine (mul_le_mul hs hb (norm_nonneg _) ((norm_nonneg _).trans hs)).trans ?_
    exact le_of_eq (by field_simp)
  have hz : v + height k * I ∈ ball (height k * I) (height k / 2) := by
    rwa [Metric.mem_ball, dist_add_self_left]
  have hb := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm hz
  rwa [scale_mul_kernel hk, dist_add_self_left] at hb

/-- At any fixed displacement the normalized translated kernel tends to
one as the period tends to infinity. -/
theorem scaled_kernel_limit (v : ℂ) :
    Tendsto (fun k : ℕ => scale k * kernel (v + height k * I)) atTop (𝓝 1) := by
  obtain ⟨C, _, hs⟩ := scale_bound
  have hr : Tendsto (fun k : ℕ => height k / 2) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.atTop_mul_const
      (mul_pos two_pos Real.pi_pos)).atTop_div_const hc).atTop_div_const two_pos
  have hlim := ((tendsto_const_nhds (x := 2 * C / π + 1)).div_atTop hr).mul_const ‖v‖
  rw [zero_mul] at hlim
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hr.eventually (eventually_gt_atTop ‖v‖)]
    with k hk hkv
  exact scaled_kernel_dist hk (hs k hk) hkv

end ResiduesAtInfinity
end
end

/-!
## The zero-frequency integral over one period

The two horizontal rays have identical exponential densities. On the vertical
segment the inner exponential traces one circle, so the mean value property
evaluates the remaining integral at the center of that circle.
-/

section

open Complex Set MeasureTheory
open scoped Real
noncomputable section

namespace ResiduesAtInfinity

local notation "c" => Real.log 2

private theorem log_two_pos : 0 < c := Real.log_pos one_lt_two

private theorem horizontal_period (t θ u : ℝ) :
    envelope t (ray (channel θ 1) u) = envelope t (ray (channel θ 0) u) := by
  have h : (c : ℂ) * ray (channel θ 1) u =
      (c : ℂ) * ray (channel θ 0) u + 2 * π * I := by
    simp only [ray, mul_add, ← mul_assoc (c : ℂ) _ I, ← ofReal_mul, channel,
      mul_div_cancel₀ _ log_two_pos.ne', Nat.cast_one, Nat.cast_zero, one_mul,
      zero_mul, add_zero]
    rw [ofReal_add, ofReal_mul 2 π, ofReal_ofNat]
    ring
  rw [envelope, envelope, h, exp_add, exp_two_pi_mul_I, mul_one]

/-- Unnormalized angular mean over a full turn starting at an arbitrary angle. -/
private theorem angular_mean {f : ℂ → ℂ} (hf : Differentiable ℂ f) (θ : ℝ) :
    (∫ x in θ..θ + 2 * π, f (exp (↑x * I))) = (2 * π : ℝ) • f 0 := by
  have h : Real.circleAverage f 0 1 = f 0 := hf.diffContOnCl.circleAverage
  rw [← h, Real.circleAverage_eq_integral_add θ,
    intervalIntegral.integral_comp_add_right (fun x => f (circleMap 0 1 x)),
    zero_add, add_comm (2 * π : ℝ), smul_inv_smul₀ (by positivity : (2 * π : ℝ) ≠ 0)]
  simp only [circleMap, ofReal_one, one_mul, zero_add]

private theorem seam_period (t θ : ℝ) :
    (∫ y in Icc (channel θ 0) (channel θ 1), I * envelope t (seam y)) =
      ↑(2 * π / c : ℝ) * I := by
  let f : ℂ → ℂ := fun z => I * exp (-(t : ℂ) * (exp (c : ℂ) * z))
  have hf : Differentiable ℂ f := by unfold f; fun_prop
  have hseam : (fun y : ℝ => I * envelope t (seam y)) =
      (fun y : ℝ => f (exp (↑(c * y) * I))) := by
    funext y
    rw [envelope, seam, mul_add, mul_one, ← mul_assoc (c : ℂ) (y : ℂ) I,
      exp_add, ofReal_mul]
  have ha : c * channel θ 0 = θ := by
    rw [channel, mul_div_cancel₀ _ log_two_pos.ne', Nat.cast_zero, zero_mul, add_zero]
  have hb : c * channel θ 1 = θ + 2 * π := by
    rw [channel, mul_div_cancel₀ _ log_two_pos.ne', Nat.cast_one, one_mul]
  rw [hseam, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (channel_step θ 0).le,
    intervalIntegral.integral_comp_mul_left (fun x => f (exp (↑x * I))) log_two_pos.ne',
    ha, hb, angular_mean hf, show f 0 = I by simp [f], real_smul, real_smul,
    ← mul_assoc, ← ofReal_mul, ← div_eq_inv_mul]

/-- The downward orientation contributes the negative imaginary period. -/
theorem envelope_period_integral {t θ : ℝ} (ht : 0 < t) (hθ : 0 < θ) (hθ' : θ < π / 2) :
    waveIntegral t (channel θ 0) (channel θ 1) 0 =
      -(↑(2 * Real.pi / Real.log 2 : ℝ) * I) := by
  have hi := integrable_envelope_ray ht (channel_cos hθ hθ' 0)
  have hj := integrable_envelope_ray ht (channel_cos hθ hθ' 1)
  simp only [waveIntegral, wave, oscillation, ofReal_zero, mul_zero, zero_mul, exp_zero, mul_one]
  rw [← integral_sub hi hj, seam_period]
  simp [horizontal_period]

end ResiduesAtInfinity
end
end

/-!
## Nonzero residues in high decay regions

The translated kernel is asymptotically constant relative to its value on
the imaginary axis. The resulting normalized contour integrals tend to the
nonzero period integral of the envelope. Thus the simple zeros of the
denominator produce genuine poles at all sufficiently large indices. The
series across indices is not absolutely convergent, even though each
individual value has an absolutely convergent mode expansion.
-/

section

open Complex Set MeasureTheory Filter
open scoped Real Topology
noncomputable section

namespace ResiduesAtInfinity

local notation "c" => Real.log 2

private theorem scaled_majorant {C : ℝ} (hC : 0 < C)
    (hb : ∀ k : ℕ, 0 < k → ‖scale k‖ ≤ C * height k)
    {k : ℕ} (hk : 0 < k) {v : ℂ} (hv : 0 < v.im) :
    ‖scale k * kernel (v + height k * I)‖ ≤ C / π := by
  have hh := height_pos hk
  have hy : height k ≤ (v + height k * I).im := by
    rw [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re]
    exact le_add_of_nonneg_left hv.le
  rw [norm_mul]
  have hb' := (kernel_bound (hh.trans_le hy)).trans
    (inv_anti₀ (mul_pos Real.pi_pos hh) (mul_le_mul_of_nonneg_left hy Real.pi_pos.le))
  refine (mul_le_mul (hb k hk) hb' (norm_nonneg _) (mul_pos hC hh).le).trans ?_
  rw [← div_eq_mul_inv, mul_div_mul_right _ _ hh.ne']

private theorem translate_limit {μ : Measure ℝ} {v w : ℝ → ℂ}
    (hv : Measurable v) (hp : ∀ u, 0 < (v u).im)
    (hw : Measurable w) (hi : Integrable w μ) :
    Tendsto (fun k : ℕ => scale k * translate μ v w (height k * I)) atTop
      (𝓝 (∫ u, w u ∂μ)) := by
  obtain ⟨C, hC, hb⟩ := scale_bound
  let f (k : ℕ) (u : ℝ) := scale k * (w u * kernel (v u + height k * I))
  have hm : ∀ k, AEStronglyMeasurable (f k) μ := by
    intro k
    apply Measurable.aestronglyMeasurable
    unfold f kernel sheet
    fun_prop
  have hbound : ∀ᶠ k in atTop, ∀ᵐ u ∂μ, ‖f k u‖ ≤ ‖w u‖ * (C / π) := by
    refine (eventually_gt_atTop 0).mono fun k hk => ae_of_all _ fun u => ?_
    dsimp only [f]
    rw [mul_left_comm, norm_mul]
    exact mul_le_mul_of_nonneg_left (scaled_majorant hC hb hk (hp u)) (norm_nonneg _)
  have hlim : ∀ᵐ u ∂μ, Tendsto (fun k => f k u) atTop (𝓝 (w u)) := by
    refine ae_of_all _ fun u => ?_
    have h := (scaled_kernel_limit (v u)).const_mul (w u)
    rw [mul_one] at h
    exact h.congr (fun k => mul_left_comm _ _ _)
  have h := tendsto_integral_filter_of_dominated_convergence
    (fun u => ‖w u‖ * (C / π)) (Eventually.of_forall hm) hbound (hi.norm.mul_const _) hlim
  exact h.congr fun k => integral_const_mul _ _

private theorem ray_limit {t a : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hcos : 0 < Real.cos (c * a)) :
    Tendsto (fun k : ℕ => scale k * translate (volume.restrict (Ici 1)) (ray a)
      (fun u => envelope t (ray a u)) (height k * I)) atTop
      (𝓝 (∫ u in Ici (1 : ℝ), envelope t (ray a u))) := by
  exact translate_limit (v := ray a) (w := fun u => envelope t (ray a u))
    (by unfold ray; fun_prop) (fun _ => by simpa [ray] using ha)
    (by unfold envelope ray; fun_prop) (integrable_envelope_ray ht hcos)

private theorem seam_limit (t : ℝ) {a b : ℝ} (ha : 0 < a) :
    Tendsto (fun k : ℕ => scale k * translate (volume.restrict (Icc a b))
      (fun y => seam (max a y)) (fun y => I * envelope t (seam y)) (height k * I)) atTop
      (𝓝 (∫ y in Icc a b, I * envelope t (seam y))) := by
  have hw : Continuous (fun y => I * envelope t (seam y)) := by unfold envelope seam; fun_prop
  refine translate_limit (μ := volume.restrict (Icc a b)) (v := fun y => seam (max a y))
    (by unfold seam; fun_prop) ?_ hw.measurable hw.integrableOn_Icc
  intro y
  have h : 0 < max a y := ha.trans_le (le_max_left _ _)
  simpa only [seam, Complex.add_im, Complex.one_im, zero_add, Complex.mul_I_im,
    Complex.ofReal_re] using h

/-- After normalization by the kernel at the k-th imaginary period, the contour
value tends to the integral of the envelope alone. -/
theorem scaled_contour_limit {t θ : ℝ} (ht : 0 < t) (hθ : 0 < θ) (hθ' : θ < π / 2) :
    Tendsto (fun k : ℕ => scale k * contourIntegral t (channel θ k) (channel θ (k+1))) atTop
      (𝓝 (-(↑(2 * π / c : ℝ) * I))) := by
  have h0 := ray_limit ht (channel_pos hθ 0) (channel_cos hθ hθ' 0)
  have h1 := ray_limit ht (channel_pos hθ 1) (channel_cos hθ hθ' 1)
  have h2 := seam_limit t (b := channel θ 1) (channel_pos hθ 0)
  rw [← envelope_period_integral ht hθ hθ']
  simp only [waveIntegral, wave, oscillation, Complex.ofReal_zero, mul_zero, zero_mul,
    Complex.exp_zero, mul_one]
  refine ((h0.sub h1).sub h2).congr fun k => ?_
  rw [← shiftedIntegral_eq, shiftedIntegral, Pi.sub_apply, Pi.sub_apply, mul_sub, mul_sub]
  rfl

private def periodLength : ℝ := 2 * π / c

private theorem period_pos : 0 < periodLength :=
  div_pos (mul_pos zero_lt_two Real.pi_pos) (Real.log_pos one_lt_two)

/-- A comparison with the harmonic series records the size of the high contours. -/
private theorem harmonic_lower {u : ℕ → ℂ}
    (hu : Tendsto (fun k => scale k * u k) atTop (𝓝 (-(↑periodLength * I)))) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k : ℕ in atTop, 1 / (k : ℝ) ≤ B * ‖u k‖ := by
  obtain ⟨C, hC, hb⟩ := scale_bound
  refine ⟨2 * C, mul_pos zero_lt_two hC, ?_⟩
  have h := hu.norm
  rw [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg period_pos.le] at h
  filter_upwards [h.eventually_const_lt (half_lt_self period_pos), eventually_gt_atTop 0]
    with k hk hk0
  rw [norm_mul] at hk
  have hk' := hk.trans_le (mul_le_mul_of_nonneg_right (hb k hk0) (norm_nonneg _))
  rw [show height k = k * periodLength by rw [height, periodLength, mul_div_assoc]] at hk'
  have hn : 0 < (k : ℝ) := by exact_mod_cast hk0
  rw [div_le_iff₀ hn, ← mul_le_mul_iff_right₀ period_pos]
  linarith only [hk']

/-- Absolute convergence of the modes inside one contour cannot be extended
to absolute summability of the different contours. -/
theorem not_summable_contour_norm {t θ : ℝ} (ht : 0 < t) (hθ : 0 < θ) (hθ' : θ < π / 2) :
    ¬ Summable (fun k : ℕ => ‖contourIntegral t (channel θ k) (channel θ (k+1))‖) := by
  obtain ⟨B, _, hB⟩ := harmonic_lower (u := fun k =>
    contourIntegral t (channel θ k) (channel θ (k+1))) (scaled_contour_limit ht hθ hθ')
  intro hs
  apply Real.not_summable_one_div_natCast
  refine Summable.of_norm_bounded_eventually_nat (hs.mul_left B) ?_
  filter_upwards [hB] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact hk

private theorem analytic_divisor (z : ℂ) : AnalyticAt ℂ divisor z := by
  have hi : AnalyticAt ℂ inner z := (analyticAt_const.fun_mul analyticAt_id).cexp
  exact analyticAt_const.fun_add (analyticAt_const.fun_mul hi).cexp

private theorem simple_zero_factor (k : ℕ) : -(c : ℂ)^2 * order k ≠ 0 := by
  have hc := Complex.ofReal_ne_zero.mpr (Real.log_pos (one_lt_two : (1 : ℝ) < 2)).ne'
  rw [← inner_location]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hc)) (Complex.exp_ne_zero _)

/-- Nonvanishing of the individual value prevents cancellation of the simple zero. -/
theorem pole_of_contour_ne {t θ : ℝ} (ht : 0 < t) (hθ : 0 < θ) (hθ' : θ < π / 2)
    (k : ℕ) (hne : contourIntegral t (channel θ k) (channel θ (k+1)) ≠ 0) :
    meromorphicOrderAt (numerator t θ / divisor) (location k) = -1 := by
  have hn := analyticAt_numerator ht hθ hθ' k
  have hd := analytic_divisor (location k)
  have hn0 : numerator t θ (location k) ≠ 0 := by
    rw [numerator, displacement_location, inner_location, shiftedIntegral_eq]
    exact mul_ne_zero (simple_zero_factor k) hne
  have hd1 := hd.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (divisor_zero k)
    (by rw [(divisor_deriv k).deriv]; exact simple_zero_factor k)
  rw [meromorphicOrderAt_div hn.meromorphicAt hd.meromorphicAt,
    hn.meromorphicOrderAt_eq, hd.meromorphicOrderAt_eq, hn.analyticOrderAt_eq_zero.mpr hn0, hd1]
  simp

/-- For each fixed real input every sufficiently high channel gives a genuine simple pole. -/
theorem eventually_simple_pole {t θ : ℝ} (ht : 0 < t) (hθ : 0 < θ) (hθ' : θ < π / 2) :
    ∀ᶠ k : ℕ in atTop, contourIntegral t (channel θ k) (channel θ (k+1)) ≠ 0 ∧
      meromorphicOrderAt (numerator t θ / divisor) (location k) = -1 := by
  have h : -(↑periodLength * I) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr period_pos.ne') I_ne_zero)
  filter_upwards [(scaled_contour_limit ht hθ hθ').eventually_ne h] with k hk
  have hn : contourIntegral t (channel θ k) (channel θ (k+1)) ≠ 0 := by
    intro e
    exact hk (by rw [e, mul_zero])
  exact ⟨hn, pole_of_contour_ne ht hθ hθ' k hn⟩

end ResiduesAtInfinity
end
end

namespace ResiduesAtInfinity

#print axioms pull_eq
#print axioms ray_deriv
#print axioms seam_deriv
#print axioms contour_expansion
#print axioms adjacent_contour_expansion
#print axioms individual_contour_formula
#print axioms angle_independent
#print axioms contour_limit_of_ends_independent
#print axioms scaled_contour_limit
#print axioms eventually_simple_pole
#print axioms not_summable_contour_norm

end ResiduesAtInfinity
