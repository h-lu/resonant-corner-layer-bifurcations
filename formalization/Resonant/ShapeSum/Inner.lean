module
public import Resonant.ShapeSum.Potential

@[expose] public noncomputable section
namespace Corner.ShapeSum
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G U : (ℝ × ℝ) → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalODE ShapeAngle
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set X} {H J : X → Line} {b₀ b₁ : X → ℝ} {m₀ m₁ : ℤ}
  {V : Line}
open ShapeODE ShapeDefect Sample Gauge
variable {S : ℕ → Profile} {θ : Line} {α : ℕ → ℝ} {z : ℝ}
  {ι : Type} {I : Set ℝ}
open ShapeCut
variable {h₀ : Chosen P K S θ α}

lemma recursion (hs : Profiles v P S) (hf : TorusFamily P) (hr : ρ ∈ P.I)
    (θ : Line) (α : ℕ → ℝ) :
    JetRecursion v P ρ (model P S θ α ρ) (inverse P ρ) (shaped S) :=
  ⟨(reparametrize hf hr).2,rfl,rfl,hs.lead_term _,fun _ _ => rfl,hs.exact_jet ρ hr⟩

theorem summed (h₀ : Chosen P K S θ α) (hs : Profiles v P S) (hf : TorusFamily P)
    (hk : K ⊆ P.I) (hc : IsCompact K) : InnerSum v P K (model P S θ α) := by
  refine ⟨inverse P,shaped S,Curve.gate,θ,α,h₀.cut,h₀.down,h₀.anti,fun ρ hr =>
    ⟨rfl,recursion hs hf (hk hr) θ α,joint_frame hf (hk hr)⟩,
    fun j _ hr => hs.regular j (hk hr),hs.estimate hf hk hc,?_⟩
  filter_upwards [self_mem_nhdsWithin] with h hh ρ hr z hz x
  exact ⟨joint_raw h₀ hs hf (hk hr) hh z x,rfl,h₀.estimate hr hh hz x⟩

lemma periodic (hs : Profiles v P S) (hf : TorusFamily P) (hr : ρ ∈ P.I)
    (θ : Line) (α : ℕ → ℝ) (h z : ℝ) : Function.Periodic (raw P S θ α ρ h z) period := by
  intro x
  unfold raw full
  rw [(growth hf (hs.data 0)).periodic ρ hr x]
  congr 2
  apply tsum_congr
  intro j
  change θ (h / α j) * h^(j+1) * ShapeCut.rad P (S (j+1)) (ρ,x+period) z =
    θ (h / α j) * h^(j+1) * ShapeCut.rad P (S (j+1)) (ρ,x) z
  rw [(growth hf (hs.data (j+1))).periodic ρ hr x]

end Corner.ShapeSum
