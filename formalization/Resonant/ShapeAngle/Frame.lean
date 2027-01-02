module
public import Resonant.ShapeAngle.Speed
public import Resonant.Strip.Frame

@[expose] public noncomputable section
namespace Corner.ShapeAngle
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G : ℝ → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def base (P : Revolution) (ρ : ℝ) : Cylinder where
  toroidal := true
  ρ := ρ
  γ := pull P P.γ ρ
  n := pull P P.normal ρ
  a := radius P ρ
  potential := 0
  first := 0
  cutoff := Curve.gate

lemma frame (hf : TorusFamily P) (hr : ρ ∈ P.I) : Strip.Frame (base P ρ) := by
  have hg := pulled hf hf.2.2.2.1
  have hn := pulled hf hf.2.2.2.2.1
  have ha := radius_smooth hf
  obtain ⟨hc,_,hm⟩ := Curve.gate_spec
  exact ⟨pos hf hr,slice hg hr,(hg _ hr).1,slice hn hr,(hn _ hr).1,slice ha hr,
    (ha _ hr).1,positive_radius hf hr,speed hf hr,hc,fun s => ⟨(hm s).1,(hm s).2.1⟩⟩

lemma jets (hf : TorusFamily P) (j : ℕ) :
    SmoothPeriodic P.I (pull P (P.qjet j)) ∧ SmoothPeriodic P.I (pull P (P.pjet j)) :=
  ⟨pulled hf (hf.2.2.2.2.2.1 j).1,pulled hf (hf.2.2.2.2.2.1 j).2⟩

lemma data (hf : TorusFamily P) (hr : ρ ∈ P.I) (x : ℝ) :
    pull P (P.qjet 0) ρ x = 0 ∧ pull P (P.qjet 1) ρ x = 1/(radius P ρ x)^3 ∧
    pull P (P.pjet 0) ρ x = 0 :=
  (hf.2.2.2.2.2.2 ρ hr).2 _

lemma reparametrize (hf : TorusFamily P) (hr : ρ ∈ P.I) :
    ContDiff ℝ ∞ (inverse P ρ) ∧
      ∀ x, 0 < deriv (inverse P ρ) x ∧ inverse P ρ (x+period) = inverse P ρ x + period :=
  ⟨inverse_smooth hf hr,fun x => ⟨forward hf hr x,shift hf hr x⟩⟩

lemma joint_frame (hf : TorusFamily P) (hr : ρ ∈ P.I) (x : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (inverse P)) (ρ,x) ∧
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (base P z.1).γ z.2) (ρ,x) ∧
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (base P z.1).n z.2) (ρ,x) ∧
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (base P z.1).a z.2) (ρ,x) :=
  ⟨regular_inverse hf hr x,(pulled hf hf.2.2.2.1 _ hr).2 x,
    (pulled hf hf.2.2.2.2.1 _ hr).2 x,(radius_smooth hf _ hr).2 x⟩

end Corner.ShapeAngle
