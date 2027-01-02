module
public import Resonant.EndGraph.Uniform
public import Resonant.Reduce.Bijection
public import Corner.Endpoint

@[expose] public noncomputable section
namespace Corner.LayerMatch
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} 
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable  {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var
  shrink_fst inv_power)
open LogBounds (ref)
variable {F₀ : ι → Frame B k} {M₀ : ι → MatrixR k} {l : ι → Cluster.Levels k}
  {d : ℝ}

open CenterMotion
variable {M' : ℕ} {θ H T' J' L' P A' : ℝ}
    {ν₀ : Normal} {Y₀ : Cylinder} {L₁ : Corner.Levels} {ψ : Traveling}
    {P₃ : Feet N 1} {e₁ : ι → Fin k → Packet 1} {n₁ m₁ : ι → ℕ}

lemma recovery (he : WFrame B.d U β.field c h I (C.frame t))
    (hc : ClusterEquation B.d U β.field c h t C ξ) :
    coeffs B.d β.field c h (C.frame t) (C.w t ξ) = ξ := by
  let e := C.frame t
  let u := fun i => res B (classical_cont (he.2.1 i))
  let p := res B (classical_cont hc.1)
  have hu (i : Fin k) : Reduce.Realizes B (e i) (u i) := fun _ => rfl
  have hp : Reduce.Realizes B (C.z t ξ) p := fun _ => rfl
  have hv : Reduce.Realizes B (synth e ξ) (∑ j, ξ j • u j) := by
    intro x
    rw [ContinuousMap.sum_apply]
    simp only [ContinuousMap.smul_apply,smul_eq_mul,synth]
    exact Finset.sum_congr rfl fun j _ => congrArg (ξ j * ·) (hu j x)
  ext i
  have hz : weighted B.d β.field c h (e i) (C.z t ξ) = 0 :=
    congrArg (fun y : E k => y i) hc.2.1
  rw [Cluster.weight_eq,← β.represented (hu i) hp] at hz
  have ho (j : Fin k) : c h * β.mass (u i) (u j) = if i = j then 1 else 0 := by
    rw [β.represented (h := h) (hu i) (hu j),← Cluster.weight_eq]
    exact he.2.2.1 i j
  change weighted B.d β.field c h (e i) (synth e ξ + C.z t ξ) = _
  rw [Cluster.weight_eq,← β.represented (hu i) (hv.add hp),map_add,mul_add,hz,add_zero,map_sum,
    Finset.mul_sum]
  simp only [map_smul,smul_eq_mul,mul_left_comm (c h),ho]
  simp

lemma same (hh : 0 < h) (he : WFrame B.d U β.field c h I (C.frame t))
    (hx : ClusterEquation B.d U β.field c h t C ξ)
    (hy : ClusterEquation B.d U β.field c h t C η)
    (hf : Same B.d (lift U h (C.w t ξ)) (lift U h (C.w t η))) : ξ = η := by
  have hw : Same B.d (C.w t ξ) (C.w t η) := by
    intro x hx
    have ht := hf hx
    simp only [lift,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_right_inj] at ht
    exact mul_left_cancel₀ hh.ne' ht
  refine (recovery he hx).symm.trans (Eq.trans ?_ (recovery he hy))
  ext i
  change weighted B.d β.field c h _ _ = weighted B.d β.field c h _ _
  apply setIntegral_congr_fun B.ok.2.1.1.measurableSet
  exact fun _ hx => congrArg (_ * ·) (hw (subset_closure hx))

end Corner.LayerMatch
