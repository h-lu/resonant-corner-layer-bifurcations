module
public import Resonant.TubeChart.Sector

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


structure Assembly (ν : Normal) (δ : Data N) (Γ : Set (E N)) (U : Family N)
    (P₀ : Feet N l) (𝓜 : Fin l → Cylinder) (β : Field N) : Prop where
  calibrated : Calibrated ν
  geometry : Geometry δ
  label : Label δ Γ
  reference : Reference ν δ Γ U
  pieces : Pieces δ Γ P₀
  weight : WeightNear δ P₀ 𝓜 β
  sector : ∀ i, Sector ν δ Γ U (P₀ i) (𝓜 i)

lemma piece_subset (hs : Pieces δ Γ P₀) (j) : image (P₀ j) ⊆ Γ :=
  hs.2.2.symm ▸ subset_iUnion (fun k => image (P₀ k)) j

lemma assemble (hv : Calibrated ν) (hd : Geometry δ) (hΓ : Label δ Γ)
    (hu : Reference ν δ Γ U) (hp : Pieces δ Γ P₀) (hb : WeightNear δ P₀ 𝓜 β)
    (hy : ∀ j, Layout δ (P₀ j) (𝓜 j)) (hs : ∀ j, Summed ν (𝓜 j) δ Γ U (P₀ j)) :
    Assembly ν δ Γ U P₀ 𝓜 β :=
  ⟨hv,hd,hΓ,hu,hp,hb,fun j => ⟨hy j,(hp.1 j).1,piece_subset hp j,hs j⟩⟩

namespace Assembly
variable (A : Assembly ν δ Γ U P₀ 𝓜 β)
include A

theorem control : ∃ S, PacketBounds.Control ν 𝓜 S := by
  obtain ⟨S,hs⟩ := Meridian.scale A.calibrated.1
  refine ⟨S,A.calibrated,fun j => (A.sector j).model,hs,fun j => ?_,fun {ι} R j => ?_⟩
  · exact Band.Tube.small A.calibrated (A.sector j).model
      ((A.sector j).bound A.geometry A.label A.reference) hs
  · exact (A.sector j).coefficients A.calibrated A.geometry A.label A.reference R S

lemma separate {x φ y θ} (he : P₀ j x φ = P₀ k y θ) : j = k := by
  by_contra h
  exact disjoint_left.mp (A.pieces.2.1 h) ⟨(x,φ),rfl⟩ ⟨(y,θ),he.symm⟩

lemma unique {p q : Slot} (hp : |p.1| < δ.r₀) (hq : |q.1| < δ.r₀)
    (he : tube δ (P₀ j) p = tube δ (P₀ k) q) :
    j = k ∧ p.1 = q.1 ∧ P₀ j p.2.1 p.2.2 = P₀ k q.2.1 q.2.2 := by
  obtain ⟨T₀⟩ := Outside.collar A.geometry
  have ht := T₀.inverse _ ((A.sector j).mem p.2.1 p.2.2) p.1 (hp.trans T₀.radius)
  have hu := T₀.inverse _ ((A.sector k).mem q.2.1 q.2.2) q.1 (hq.trans T₀.radius)
  unfold tube at he
  rw [he] at ht
  have hf := ht.2.symm.trans hu.2
  exact ⟨A.separate hf,ht.1.symm.trans hu.1,hf⟩
end Assembly


end Corner.TubeChart
