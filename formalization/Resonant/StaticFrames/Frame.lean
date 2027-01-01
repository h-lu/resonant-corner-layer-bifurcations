module
public import Resonant.StaticFrames.Regular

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

def Ready (β : Weight B) (U : Family N) (c : Line) (h : ℝ) (I : Set ℝ)
    (e : Fin k → Field N) :=
  WFrame B.d U β.field c h I e ∧ ∀ i, Smooth B.d.closed (e i)

lemma choose_frame (ht : At B U h) (hc : 0 < c h) (hi : BddAbove I)
    (hw : WCount B.d U β.field c h I k) : ∃ e : Fin k → Field N, Ready β U c h I e := by
  obtain ⟨A⟩ := Cluster.spectrum β ht.pos ht.field
  obtain ⟨M⟩ := band_of_count A hi hc hw
  let s := Real.sqrt (c h)
  have hs : 0 < s := Real.sqrt_pos.mpr hc
  choose e he he' hr using fun i => regular ht (A.mode (M.ix i)) (A.field_eq (M.ix i))
  refine ⟨fun i => s⁻¹ • e i,M.spans.frame (Real.sq_sqrt hc.le) hs.ne' hw
    (fun i => smul_field (he' i) _) ?_,fun i _ hx => contDiffAt_const.smul (he i _ hx)⟩
  intro i
  rw [put_apply,M.put_axis]
  exact (hr i).smul _

lemma from_slice (hC : ClusterSlice B.d U β.field c b h 0 L L₀ I C) :
    Ready β U c h I (C.frame 0) :=
  ⟨hC.1,fun i x hx => (hC.2.1 i x hx).comp (f := fun y => ((0:ℝ),y)) x
    (contDiffAt_const.prodMk contDiffAt_id)⟩

def bare (e : Fin k → Field N) : ChartData B k :=
  ⟨fun _ => ⟨0,0,0,0,0⟩,0,fun _ => e,0⟩

lemma fallback (E : Setting β U c)
    (hs : ∀ᶠ i in R.l, BddAbove (S₀ i) ∧ WCount B.d U β.field c (R.h i) (S₀ i) k) :
    ∃ A : ι → ChartData B k, ∀ᶠ i in R.l, Ready β U c (R.h i) (S₀ i) ((A i).basis 0) := by
  have he : ∀ᶠ i in R.l, ∃ e : Fin k → Field N, Ready β U c (R.h i) (S₀ i) e := by
    filter_upwards [hs,E.regular R,E.positive R] with i hi ht hc
    exact choose_frame ht hc hi.1 hi.2
  classical
  let e (i : ι) := if h : ∃ e : Fin k → Field N, Ready β U c (R.h i) (S₀ i) e then h.choose else 0
  refine ⟨fun i => bare (e i),?_⟩
  filter_upwards [he] with i hi
  change Ready _ _ _ _ _ (e i)
  rw [show e i = hi.choose by simp [e,hi]]
  exact hi.choose_spec

end Corner.StaticFrames
