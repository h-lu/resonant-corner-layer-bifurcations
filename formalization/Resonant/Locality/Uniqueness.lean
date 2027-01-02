module
public import Resonant.Locality.Limit
public import Resonant.NormalODE.Scaled

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Zoom
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {x y z : E N} {D Ω : Set (E N)} {U V : Family N}
  {v : Normal} {u w f g : Field N} {A B : Coeff N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {l : Filter ι}


lemma order_bound (hA : Expansion v d D U A) (hy : y ∈ d.surface) (k : ℕ) :
    ContDiff ℝ 2 (A k y) ∧ PolynomialGrowth (A k y) := by
  obtain ⟨C,hC,h⟩ := hA.2.2.1 k
  refine ⟨contDiff_iff_contDiffAt.mpr fun t =>
    ((hA.2.1 k y hy t).comp (f := fun u => (y,u)) t
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp),C,hC,k+1,fun t => ?_⟩
  refine (h y hy t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ _) hC.le)
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by nlinarith [abs_nonneg t,sq_abs t]⟩

theorem Linked.coefficients (p : Linked v d e D U V) (hv : Calibrated v)
    (hA : Expansion v d D U A) (hB : Expansion v e D V B) :
    ∀ k, ∀ y ∈ D, A k y = B k y := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro y hy
    have h := p.label.1 hy
    obtain ⟨h₁,h₂⟩ := order_bound hA h k
    obtain ⟨h₃,h₄⟩ := order_bound hB (p.label'.1 hy) k
    obtain ⟨hr,hr',_⟩ := root_laws (p.left.positive y h)
    let W := NormalODE.scaled v.lower (d.κ y ^ (1/3:ℝ))
    have he : W₀ v d D y = W := by
      rw [W_value p.left p.label h,ite_eq_left hy,← hr']
      rfl
    refine NormalODE.solve_tilt hr hv.lower hv.no_zero (f := Corner.A W (B k y))
      h₁ h₂ (fun s => ?_) h₃ h₄ (fun _ => rfl)
    apply sub_eq_zero.mp
    change Corner.A W (A k y) s - Corner.A W (B k y) s = 0
    rw [← A_sub W h₁ h₃,Corner.A,p.ode hA hB ih hy,he,neg_add_cancel]
end Corner.Locality
