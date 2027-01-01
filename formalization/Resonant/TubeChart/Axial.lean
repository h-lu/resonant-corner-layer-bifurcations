module
public import Resonant.TubeChart.Assembly
public import Resonant.TubeWeight.Extension
public import Resonant.FibreModel.Small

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

def AxialMatch (δ : Data N) (U : Family N) (Y : ℝ → ℝ → E N) (M : Cylinder) :=
  ∀ K : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z : ℝ, |z| ≤ 2*Rlog h → ∀ x φ,
    |M.potential h z x - Z δ U h (δ.atR (Y x φ) (h * M.a x * z))| ≤ h^K

structure AxialSector (ν : Normal) (δ : Data N) (Γ : Set (E N)) (U : Family N)
    (Y : ℝ → ℝ → E N) (M : Cylinder) : Prop extends Layout δ Y M where
  label : Label δ (image Y)
  contained : image Y ⊆ Γ
  height : ∀ x φ t, tau (δ.atR (Y x φ) t) = FibreMultiplier.altitude M t x
  agreement : AxialMatch δ U Y M
  bound : Band.Tube ν M
  jets : ∀ {ι : Type} (R : Away.Regime ι), TubeJets.Controlled R (fun i => Strip.pot M (R.h i))

structure AxialAssembly (ν : Normal) (δ : Data N) (Γ : Set (E N)) (U : Family N)
    (P₀ : Feet N l) (𝓜 : Fin l → Cylinder) (β : Field N) : Prop where
  calibrated : Calibrated ν
  geometry : Geometry δ
  label : Label δ Γ
  pieces : Pieces δ Γ P₀
  weight : WeightNear δ P₀ 𝓜 β
  sector : ∀ i, AxialSector ν δ Γ U (P₀ i) (𝓜 i)

namespace AxialAssembly
variable (A : AxialAssembly ν δ Γ U P₀ 𝓜 β)
include A

theorem control : ∃ S, PacketBounds.Control ν 𝓜 S := by
  obtain ⟨S,hs⟩ := Meridian.scale A.calibrated.1
  refine ⟨S,A.calibrated,fun j => (A.sector j).model,hs,fun j => ?_,fun {ι} R j => ?_⟩
  · exact Band.Tube.small A.calibrated (A.sector j).model (A.sector j).bound hs
  exact TubeJets.coefficients (A.sector j).model ((A.sector j).jets R) S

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

end AxialAssembly

set_option linter.concreteInstances false
variable [warp : FibreGauge.Warp]

def AxialData (ν : Normal) (δ : Data N) (Γ : Set (E N)) (U : Family N) :=
  ∃ l, ∃ P₀ : Feet N l, ∃ 𝓜 : Fin l → Cylinder, ∃ β L ψ,
    AxialAssembly ν δ Γ U P₀ 𝓜 β ∧ BandRank.Models ν 𝓜 L ψ ∧ BandRank.AxialSufficient ν 𝓜

lemma axial_data (hv : Calibrated ν) (hd : Geometry δ) (hΓ : Label δ Γ)
    (hp : Pieces δ Γ P₀) (hM : ∀ i, AxialSector ν δ Γ U (P₀ i) (𝓜 i))
    (hw : ∀ i, ∃ L ψ, Waves ν (𝓜 i) L ψ ∧ MeanWindow.Separate ν (𝓜 i) ∧
      BlockDegree.AxialEnough ν (𝓜 i)) :
    AxialData ν δ Γ U := by
  obtain ⟨b,hb⟩ := TubeWeight.extension hd hΓ hp (fun i => (hM i).toLayout)
  choose L ψ he hs hg using hw
  have H : BandRank.Models ν 𝓜 L ψ := ⟨hv,fun i => (hM i).model,he,hs⟩
  exact ⟨l,P₀,𝓜,b,L,ψ,⟨hv,hd,hΓ,hp,hb,hM⟩,H,BlockDegree.axial_sufficient H hg⟩

end Corner.TubeChart
