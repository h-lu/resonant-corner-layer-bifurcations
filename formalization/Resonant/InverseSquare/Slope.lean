module
public import Resonant.Azimuth.Different

@[expose] public noncomputable section
namespace Corner.InverseSquare
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F : Bool → Line} {f g : Line} {a b x y h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
open Centers Azimuth
variable {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}


def inverse (f : Line) : Line := fun x => (f x ^ 2)⁻¹

lemma compose (hf : LocallyLipschitzOn K f) (hp : MapsTo f K (Ioi 0))
    (hg : LocallyLipschitzOn (Ioi 0) g) : LocallyLipschitzOn K (g ∘ f) := by
  intro x hx
  obtain ⟨A,s,hs,he⟩ := hf hx
  obtain ⟨B,t,ht,hu⟩ := hg (hp hx)
  have ht' := ((hf.continuousOn x hx).tendsto_nhdsWithin hp) ht
  exact ⟨B*A,s ∩ f ⁻¹' t,inter_mem hs ht',hu.comp (he.mono inter_subset_left)
    (fun _ hy => hy.2)⟩

lemma inverse_lip (hf : LocallyLipschitzOn K f) (hp : ∀ x ∈ K, 0 < f x) :
    LocallyLipschitzOn K (inverse f) := by
  refine compose (g := fun x => (x^2)⁻¹) hf (fun x hx => hp x hx)
    (ContDiffOn.locallyLipschitzOn (convex_Ioi _) ?_)
  exact (contDiffOn_id.pow 2).inv (fun x hx => pow_ne_zero 2 (ne_of_gt hx))

lemma inverse_speed (hA : 0 < A) (hx : 0 < x) (hp : 0 < f x)
    (hf : DifferentiableAt ℝ f x)
    (he : |logD 1 f x / f x + (f x*x*n)^2/A| ≤ C*(f x)^2) :
    DifferentiableAt ℝ (inverse f) x ∧
      |deriv (inverse f) x - 2*x*(n:ℝ)^2/A| ≤ 2*C/x := by
  have hd := (hf.hasDerivAt.pow 2).inv (pow_ne_zero 2 hp.ne')
  refine ⟨hd.differentiableAt,?_⟩
  have hi : deriv (inverse f) x - 2*x*(n:ℝ)^2/A =
      -(2/(x*f x^2))*(logD 1 f x / f x + (f x*x*n)^2/A) := by
    rw [show deriv (inverse f) x = _ from hd.deriv,RefBuild.log_one hf]
    norm_num
    field_simp
    ring
  rw [hi,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < 2/(x*f x^2))]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2/(x*f x^2))).trans
    (le_of_eq (by field_simp))


end Corner.InverseSquare
