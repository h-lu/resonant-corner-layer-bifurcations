module
public import Resonant.ShapeWindow.Uniform

@[expose] public noncomputable section
namespace Corner.ShapeWindow
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside ShapeAngle TubeChart ShapeDefect ShapeLimit
variable {v : Normal} {P : Revolution} {K : Set ℝ} {S : ℕ → ShapeODE.Profile}
    {d : Data 3} {Λ : Set (E 3)} {U : Family 3} {A : Coeff 3} {g : Placement}
    {a b s t h r ρ x φ z C : ℝ} {i j k l : ℕ} {M : Cylinder}
    {θ : Line} {α : ℕ → ℝ}
open ShapePlace
open JetPull (Slot)
open ShapeTail ShapeSum Away Mixed JetPull
variable {n m : ℕ}
variable {ι : Type} {R : Regime ι} {p : ι → Space} {u : ι → Slot}

theorem torus_model (hv : Calibrated v) (hs : Profiles v P S) (hf : TorusFamily P)
    (hk : K ⊆ P.I) (h₀ : Selection P K S θ α) (hr : ρ ∈ K) :
    TorusModel v P ρ (model P S θ α ρ) := by
  refine ⟨ShapeSum.smooth h₀.toChosen hs hf (hk hr),rfl,rfl,fun _ => rfl,?_,?_⟩
  · obtain ⟨hy,hy'⟩ := reparametrize hf (hk hr)
    exact ⟨inverse P ρ,hy,hy',rfl,rfl⟩
  intro d g hd hD ha Λ hl hi U hu
  exact Agreement.summed ⟨hv,⟨hf,hk hr,hd,hD,ha⟩,hl,hi,hu,h₀,hs,hk,hr⟩

theorem models (hv : Calibrated v) (hf : TorusFamily P) (hk : K ⊆ P.I) (hc : IsCompact K) :
    ∃ Y, InnerSum v P K Y ∧ ∀ ρ ∈ K, TorusModel v P ρ (Y ρ) := by
  obtain ⟨S,hs⟩ := profiles hv hf
  obtain ⟨θ,α,h₀⟩ := ShapeTail.select hs hf hk hc
  exact ⟨model P S θ α,ShapeSum.summed h₀.toChosen hs hf hk hc,
    fun _ hr => torus_model hv hs hf hk h₀ hr⟩

end Corner.ShapeWindow
