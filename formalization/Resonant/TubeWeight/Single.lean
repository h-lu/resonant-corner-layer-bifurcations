module
public import Resonant.TubeWeight.Extension

@[expose] public noncomputable section
namespace Corner.TubeWeight
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N}   {g : Placement}
variable {l : ℕ} {P₀ : Feet N l} {𝓜 : Fin l → Cylinder} {β : Field N} {j k : Fin l}
  {ι : Type} {R₀ : Away.Regime ι} {w₀ : ι → Slot} {n : ℕ} {S : Meridian.Scale}
open TubeChart
variable {ε η L c₀ : ℝ} {x₀ y₀ : E N} {X₀ : Slot → E N}
open Mixed Away
variable {Z₀ : Type} [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
  {F : E N → Z₀} {f : ι → E N → Z₀} {b₀ : Bool}
open ChartDomain
open Locality
variable {d₂ : Data 2} {d₃ : Data 3} {D₂ : Set (E 2)} {D₃ : Set (E 3)}
  {f₃ : Revolution} {g₃ : Placement} {u₀ : Field N}

lemma all_label (δ : Data N) : Label δ δ.surface :=
  ⟨Subset.rfl,fun _ _ => connectedComponentIn_subset _ _⟩

lemma single (hΓ : Label δ Γ) (H : Layout δ Y M) (he : TubeChart.image Y = Γ) :
    Pieces δ Γ (fun _ : Fin 1 => Y) := by
  have hc : IsConnected (TubeChart.image Y) := isConnected_range H.base.continuous
  refine ⟨fun _ => ⟨show Label δ (TubeChart.image Y) from he.symm ▸ hΓ,hc⟩,fun i j h => (h (Subsingleton.elim i j)).elim,?_⟩
  simpa only [iUnion_const] using he.symm

lemma plane_one (hd : Geometry d₂) (hD : Label d₂ D₂) (hm : PlaneModel ν d₂ D₂ M) :
    Pieces d₂ D₂ (fun _ : Fin 1 => fun x _ => M.γ x) := by
  apply single hD (plane hd hD hm)
  rw [← hm.2.2.2.1]
  ext z
  exact ⟨fun ⟨p,h⟩ => ⟨p.1,h⟩,fun ⟨x,h⟩ => ⟨(x,0),h⟩⟩

lemma torus_one (hd : Geometry d₃) (hD : Label d₃ D₃)
    (hf : TorusFamily f₃) (hr : ρ ∈ f₃.I) (hm : TorusModel ν f₃ ρ M)
    (he : D₃ = Corner.torus f₃ ρ g₃) (hg : Realizes f₃ ρ g₃ d₃.q (Lap d₃.p)) :
    Pieces d₃ D₃ (fun _ : Fin 1 => Placed M g₃) := by
  have hs := ((revolve hf hr hm).image_eq g₃).trans he.symm
  exact single hD (toroidal hd (hs.symm ▸ hD.1) hf hr hm hg) hs

theorem plane_data (hd : Geometry d₂) (hm : PlaneModel ν d₂ d₂.surface M)
    (hv : Calibrated ν) :
    ∃ b, WeightNear d₂ (fun _ : Fin 1 => fun x _ => M.γ x) (fun _ => M) b ∧
      ∀ U, Reference ν d₂ d₂.surface U →
      Assembly ν d₂ d₂.surface U (fun _ : Fin 1 => fun x _ => M.γ x) (fun _ => M) b := by
  have hp := plane_one hd (all_label _) hm
  have he : PlaneModel ν d₂ (Set.range M.γ) M := hm.2.2.2.1.symm ▸ hm
  obtain ⟨b,hb⟩ := curve (𝓜 := fun _ => M) hd (all_label _) hp (fun _ => he)
  exact ⟨b,hb,fun U hu => plane_assembly hv hd (all_label _) hu hp (fun _ => he) hb⟩

theorem torus_data (hd : Geometry d₃) (hv : Calibrated ν)
    (hf : TorusFamily f₃) (hr : ρ ∈ f₃.I) (hm : TorusModel ν f₃ ρ M)
    (he : d₃.surface = Corner.torus f₃ ρ g₃) (hg : Realizes f₃ ρ g₃ d₃.q (Lap d₃.p)) :
    ∃ b, WeightNear d₃ (fun _ : Fin 1 => Placed M g₃) (fun _ => M) b ∧
      ∀ U, Reference ν d₃ d₃.surface U →
      Assembly ν d₃ d₃.surface U (fun _ : Fin 1 => Placed M g₃) (fun _ => M) b := by
  have hp := torus_one hd (all_label _) hf hr hm he hg
  have hs := And.intro hf (And.intro hr (And.intro hm hg))
  obtain ⟨b,hb⟩ := torus (𝓜 := fun _ => M) (g₀ := fun _ => g₃)
    (F₀ := fun _ => f₃) (ρ₀ := fun _ => ρ) hd (all_label _) hp (fun _ => hs)
  exact ⟨b,hb,fun U hu => toroidal_assembly (F := fun _ => f₃) (ρ := fun _ => ρ)
    (g := fun _ => g₃) hv hd (all_label _) hu hp (fun _ => hs) hb⟩

end Corner.TubeWeight
