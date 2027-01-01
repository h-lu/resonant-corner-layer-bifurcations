module
public import Resonant.OrthogonalTube.Response
public import Resonant.Outside.Collar

@[expose] public noncomputable section
namespace Corner.TubeChart
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N} {u v w : E N} {f : Revolution} {g : Placement}


def tube (δ : Data N) (Y : ℝ → ℝ → E N) (p : Slot) :=
  δ.atR (Y p.2.1 p.2.2) p.1

abbrev image (Y : ℝ → ℝ → E N) := Set.range (Function.uncurry Y)

structure Layout (δ : Data N) (Y : ℝ → ℝ → E N) (M : Cylinder) : Prop where
  model : ModelSmooth M
  surface : image Y ⊆ δ.surface
  scale : ∀ x φ, M.a x = (δ.κ (Y x φ))^(-1/3 : ℝ)
  periodic : Repeat (Function.uncurry Y)
  dummy : M.toroidal = false → ∀ x φ, Y x φ = Y x 0
  unique : ∀ x ∈ Ico 0 period, ∀ y ∈ Ico 0 period, ∀ φ ∈ Ico 0 period, ∀ θ ∈ Ico 0 period,
    Y x φ = Y y θ → x = y ∧ (M.toroidal = true → φ = θ)
  smooth : ContDiff ℝ ∞ (tube δ Y)
  regular : ∀ p : Slot, 0 < M.b p.1 p.2.1 → 0 < M.c p.1 p.2.1 → OrthogonalTube.Regular M (tube δ Y) p

lemma Layout.frame (H : Layout δ Y M) : Strip.Frame M := Strip.frame H.model

lemma Layout.mem (H : Layout δ Y M) (x φ) : Y x φ ∈ δ.surface :=
  H.surface ⟨(x,φ),rfl⟩

lemma Layout.metricAt (H : Layout δ Y M) (hb : 0 < M.b p.1 p.2.1) (hc : 0 < M.c p.1 p.2.1) :
    Metric M.toroidal (rate M) (radius M) (tube δ Y) p := by
  apply metric H.frame hc H.smooth.contDiffAt
  have ht : ContinuousAt CylinderOp.pairOf p := continuousAt_fst.prodMk continuousAt_snd.fst
  have hu := H.frame.bs.continuous.continuousAt.comp (f := CylinderOp.pairOf) ht
  have hv := (H.frame.cs (p := CylinderOp.pairOf p) hc).continuousAt.comp ht
  exact ((hu.eventually (lt_mem_nhds hb)).and (hv.eventually (lt_mem_nhds hc))).mono
    fun q h => H.regular q h.1 h.2

lemma Layout.metricScaled (H : Layout δ Y M) (hd : Strip.Valid M h)
    (hp : Strip.InBand h (CylinderOp.pairOf p)) :
    Metric M.toroidal (rate M) (radius M) (tube δ Y) (CylinderOp.scalePoint M h p) :=
  H.metricAt (hd.bpos _ hp) (hd.cpos _ hp)

lemma Layout.base (H : Layout δ Y M) : ContDiff ℝ ∞ (Function.uncurry Y) := by
  have hs := H.smooth.comp (f := fun x : JetPull.Angles => ((0:ℝ),x))
    (contDiff_const.prodMk contDiff_id)
  simpa [Function.comp_def,tube,Data.atR,Function.uncurry] using! hs

lemma Layout.normal (H : Layout δ Y M) :
    ContDiff ℝ ∞ (δ.normal ∘ Function.uncurry Y) := by
  have hs := H.smooth.comp (f := fun x : JetPull.Angles => ((1:ℝ),x))
    (contDiff_const.prodMk contDiff_id)
  simpa [Function.comp_def,tube,Data.atR,Function.uncurry] using (show ContDiff ℝ ∞ (fun x : JetPull.Angles => tube δ Y (1,x) - Function.uncurry Y x) from hs.sub H.base)


end Corner.TubeChart
