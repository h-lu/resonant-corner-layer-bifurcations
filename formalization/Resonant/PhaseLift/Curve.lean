module
public import Resonant.PhaseLift.Return
public import Resonant.TubeWeight.Single

@[expose] public noncomputable section
namespace Corner.PhaseLift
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
open LayerMatch
variable {tor : Bool} {o j l' : ℕ} {J₀ : E k →L[ℝ] E k}
    {E₀ : E k → ℝ} {F : E k → E k} {B₁ B₂ : ι → ℝ}
open MovingJet
variable {d₂ : Corner.Data 2}

def Criterion :=
  ∀ a b : ℝ, 0 < a → 0 < b → DilateField.Sufficient a b

lemma phases (hr : Criterion) (G : Source ν₀ Y₀ L₁ ψ β U P₃)
    (hc : CentersAt R Y₀ L₁ n₁ (fun _ => 0) 2)
    (ho : OnePair ν₀ Y₀ L₁ ψ) (h₃ : CubicDecay.Third ν₀ Y₀ L₁) :
    EndCriteria.Ready R ν₀ Y₀ β U P₃ 2 false 0 0 := by
  intro L P A e D
  obtain ⟨b,hb,hj⟩ := RadialJet.plane D G hc ho h₃
  obtain ⟨ε,hε,r,hr',h⟩ := planar (hr (2*ν₀.a) b (mul_pos two_pos G.hv.a_pos) hb)
  filter_upwards [SpatialJet.tiny_radial D hb hj,MovingJet.plane D G hc hj] with T ht hp
  refine ⟨ht,?_⟩
  filter_upwards [hp,eventually_ge_atTop (2*(T+1))] with p hh hl
  filter_upwards [hh _ hε,R.down.eventually (DilateField.radius T hl hr')]
    with i hi he t ht₁ ht₂
  exact h (he _ ⟨ht₁,ht₂⟩) (hi t ⟨ht₁,ht₂⟩)

theorem curve (hr : Criterion) (hv : Calibrated ν₀) (hd : Geometry d₂)
    (hc : IsConnected d₂.surface) : PlaneEnds ν₀ d₂ := by
  obtain ⟨M,L,ψ,hm,hw,hl,ho,h₃⟩ := CubicDecay.plane hv hd (TubeWeight.all_label _) hc
  obtain ⟨b,hb,ha⟩ := TubeWeight.plane_data hd hm hv
  refine ⟨M,L,ψ,hm,hw,hl,ho,b,hb,fun U hu => ?_⟩
  let B : Base 2 := ⟨d₂,hd⟩
  let β : Weight B := ⟨b,hb.1,hb.2.1⟩
  have G : Source ν₀ M L ψ β U (fun _ : Fin 1 => fun x _ => M.γ x) :=
    ⟨ha _ hu,hw,fun ht => by simp [hm.2.1] at ht⟩
  exact EndCriteria.plane G hm.2.1 (phases hr G (SpatialJet.zero_degree hm.2.1) ho h₃)

end Corner.PhaseLift
