module
public import Resonant.PacketLift.Formula
public import Resonant.TubeChart.Inputs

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

lemma agrees (H : Layout δ Y M) (he : Y x φ = Y y θ) (t) :
    M.b t x = M.b t y := by
  have hp : Repeat (fun z => M.b t z.1) :=
    ⟨fun _ => H.frame.bp t, fun _ _ => rfl⟩
  obtain ⟨s,hs,α,hα,hx,hsx⟩ := PacketLift.reduce H hp x φ
  obtain ⟨r,hr,η,hη,hy,hry⟩ := PacketLift.reduce H hp y θ
  obtain ⟨rfl,_⟩ := H.unique _ hs _ hr _ hα _ hη (hx.symm.trans (he.trans hy))
  exact hsx.trans hry.symm

lemma well_defined (hd : Geometry δ) (hp : Pieces δ Γ P₀)
    (H : ∀ i, Layout δ (P₀ i) (𝓜 i)) (ht : |p.1| < δ.r₀) (hu : |q.1| < δ.r₀)
    (he : tube δ (P₀ j) p = tube δ (P₀ k) q) :
    (𝓜 j).b p.1 p.2.1 = (𝓜 k).b q.1 q.2.1 := by
  obtain ⟨T₀⟩ := Outside.collar hd
  have h₁ := T₀.inverse _ ((H j).mem p.2.1 p.2.2) p.1 (ht.trans T₀.radius)
  have h₂ := T₀.inverse _ ((H k).mem q.2.1 q.2.2) q.1 (hu.trans T₀.radius)
  unfold tube at he
  rw [he] at h₁
  have hf := h₁.2.symm.trans h₂.2
  have hj : j = k := by
    by_contra hn
    exact disjoint_left.mp (hp.2.1 hn) ⟨p.2,rfl⟩ ⟨q.2,hf.symm⟩
  subst k
  rw [h₁.1.symm.trans h₂.1]
  exact agrees (H j) hf _

def Extends (δ : Data N) (P₀ : Feet N l) (𝓜 : Fin l → Cylinder) (u : Field N) :=
  ∀ i p, |p.1| < δ.r₀ → u (tube δ (P₀ i) p) = (𝓜 i).b p.1 p.2.1

theorem local_field (hd : Geometry δ) (hp : Pieces δ Γ P₀)
    (H : ∀ i, Layout δ (P₀ i) (𝓜 i)) : ∃ u, Extends δ P₀ 𝓜 u := by
  have he (x : E N) : ∃ r : ℝ, ∀ j (p : Slot), |p.1| < δ.r₀ → x = tube δ (P₀ j) p →
      r = (𝓜 j).b p.1 p.2.1 := by
    by_cases hx : ∃ j, ∃ p : Slot, |p.1| < δ.r₀ ∧ x = tube δ (P₀ j) p
    · obtain ⟨j,p,ht,rfl⟩ := hx
      exact ⟨_,fun k _ hu h => well_defined hd hp H ht hu h⟩
    exact ⟨1,fun j p ht h => (hx ⟨j,p,ht,h⟩).elim⟩
  choose u hu using he
  exact ⟨u,fun j p ht => hu _ j p ht rfl⟩

end Corner.TubeWeight
