module
public import Resonant.TubeChart.Assembly

@[expose] public noncomputable section
namespace Corner.TubeChart
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N} {u v w : E N} {f : Revolution} {g : Placement}
variable {l : ℕ} {P₀ : Feet N l} {𝓜 : Fin l → Cylinder} {β : Field N} {j k : Fin l}
  {ι : Type} {R₀ : Away.Regime ι} {w₀ : ι → Slot} {n : ℕ} {S : Meridian.Scale}


theorem plane_assembly {d : Data 2} {G : Set (E 2)} {V : Family 2} {b : Field 2}
    (hv : Calibrated ν) (hd : Geometry d) (hG : Label d G) (hu : Reference ν d G V)
    (hp : Pieces d G (fun j x _ => (𝓜 j).γ x))
    (hm : ∀ j, PlaneModel ν d (Set.range (𝓜 j).γ) (𝓜 j))
    (hb : WeightNear d (fun j x _ => (𝓜 j).γ x) 𝓜 b) :
    Assembly ν d G V (fun j x _ => (𝓜 j).γ x) 𝓜 b := by
  have he (j) : image (fun x _ => (𝓜 j).γ x) = Set.range (𝓜 j).γ := by
    ext z
    exact ⟨fun ⟨p,h⟩ => ⟨p.1,h⟩,fun ⟨x,h⟩ => ⟨(x,0),h⟩⟩
  apply assemble hv hd hG hu hp hb
  · exact fun j => plane hd (he j ▸ (hp.1 j).1) (hm j)
  · intro j
    have hi : image (fun x _ => (𝓜 j).γ x) ⊆ G := piece_subset hp j
    exact (hm j).2.2.2.2.2 _ hG (he j ▸ hi) _ hu

theorem toroidal_assembly {d : Data 3} {G : Set (E 3)} {V : Family 3} {b : Field 3}
    {F : Fin l → Revolution} {ρ : Fin l → ℝ} {g : Fin l → Placement}
    (hv : Calibrated ν) (hd : Geometry d) (hG : Label d G) (hu : Reference ν d G V)
    (hp : Pieces d G (fun j => Placed (𝓜 j) (g j)))
    (hm : ∀ j, TorusFamily (F j) ∧ ρ j ∈ (F j).I ∧ TorusModel ν (F j) (ρ j) (𝓜 j) ∧
      Realizes (F j) (ρ j) (g j) d.q (Lap d.p))
    (hb : WeightNear d (fun j => Placed (𝓜 j) (g j)) 𝓜 b) :
    Assembly ν d G V (fun j => Placed (𝓜 j) (g j)) 𝓜 b := by
  apply assemble hv hd hG hu hp hb
  · intro j
    obtain ⟨hf,hρ,ht,hr⟩ := hm j
    exact toroidal hd (hp.1 j).1.1 hf hρ ht hr
  · intro j
    obtain ⟨hf,hρ,ht,hr⟩ := hm j
    exact toroidal_summed hd (hp.1 j).1 hf hρ ht hr hG (piece_subset hp j) hu


end Corner.TubeChart
