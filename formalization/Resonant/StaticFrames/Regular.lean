module
public import Resonant.FieldEnergy.Match

@[expose] public noncomputable section
namespace Corner.StaticFrames
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} {D : MatrixR k}
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable {P₀ : Cluster.System B k} {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}
open RayEnergy
open JetEnergy
variable {r₀ : ℕ} {𝓜 : Fin r₀ → Cylinder} {𝓔 : Fin k → Packet r₀} {ν₀ : Normal}
open Crossing Up

lemma coefficient (ht : At B U h) (n : ℕ) :
    Up.Curve (⊤ : Opens ℝ) B n (fun _ => 1-Crossing.potential B U h) := by
  have hg : Smooth B.d.closed (fun x => 1-scalarPot B.d U h x) := by
    intro x hx
    exact contDiffAt_const.sub (((contDiffAt_const.mul
      ((joint_slice (ht.smooth x hx)).sub (B.ok.mean_smooth x hx))).div_const h).div_const (h^2))
  apply (curve_const B hg n ⊤).congr
  intro _ _
  exact ContinuousMap.ext fun y => congrArg (fun v : ℝ => 1-v) (ht.eval y).symm

lemma mode_curve (ht : At B U h) (he : Acts h (LogBounds.ref B U h) w (β.density * (a • w)))
    (n : ℕ) : Up.Curve (⊤ : Opens ℝ) B n (fun _ => w) := by
  induction n with
  | zero => exact contDiffOn_const
  | succ n ih =>
    have hi : Up.Curve (⊤ : Opens ℝ) B n (fun _ => β.inv) :=
      curve_const B (f := fun x => (β.field x)⁻¹) (fun _ hx => (β.smooth _ hx).inv (β.pos _ hx).ne') n ⊤
    have hd : Up.Curve (⊤ : Opens ℝ) B n (fun _ => β.density) := hi.mul hi
    apply (((coefficient ht n).mul ih).add ((hd.mul
      (ih.smul (contDiffOn_const (c := a)))).smul (contDiffOn_const (c := (h^2)⁻¹)))).S.congr
    intro _ _
    have hx : Forced (Crossing.potential B U h) w ((h^2)⁻¹ • (β.density * (a • w))) := by
      rw [← pot_eq ht,acts_iff ht.pos,smul_inv_smul₀ (pow_ne_zero 2 ht.pos.ne')]
      exact he
    exact hx.symm

lemma regular (ht : At B U h) (hm : WMode B.d U β.field c h a f) (hw : Reduce.Realizes B f w) :
    ∃ g, Smooth B.d.closed g ∧ ClassicalField B.d g ∧ Reduce.Realizes B g w := by
  obtain ⟨A⟩ := Cluster.spectrum β ht.pos ht.field
  have he := A.eigen hm hw
  rw [A.ref_eq ht] at he
  obtain ⟨W,hW,hs⟩ := represent_curve (mode_curve ht he) (by trivial)
  have hg : Smooth B.d.closed (W 0) := fun _ hx => joint_slice (hs.self_of_nhds _ hx)
  have hu : Reduce.Realizes B (W 0) w := hW.self_of_nhds
  exact ⟨W 0,hg,field_congr hm.1 (hw.eq hu) (fun _ hx => (hg _ hx).of_le (by simp)),hu⟩

end Corner.StaticFrames
