module
public import Resonant.Verge.Total

@[expose] public noncomputable section
namespace Corner.Verge
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C D : ℝ}
open Gauge Lens OuterPath Weave FirstTrace Plumb Physical
variable {q : ι → ℝ} {U : ι → X → ℝ} {B : ι → X → ℝ} {V : ι → Y → ℝ}
variable {N : ℕ} {M : Setup N} {b : ι → Probe M} {L A : ℝ}
    {p : Probe M} {u : Piece N} {v : Normal} {P : Product M v}
    {d : Data N} {y : E N} {s r t h : ℝ} {c : Sample.Path N} {R : Set (E N)}
variable {z n₀ : E N} {D₀ : Set (E N)}


def WallEstimate (P : Product M v) :=
  ∀ i : ℕ, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a ∈ M.P.S, ∀ D, Label a D →
    ∀ z ∈ frontier a.Ω, ∀ n, Outward a.Ω z n → ∀ s ∈ Ico 0 M.r,
      let x := z - s • n
      Along a (M.P.Y a) (fun e => logD i (fun u => P.U e D u x - e.m x -
        boundaryTerm e M.χb u z n s) h) (C*h^3/(h+|a.q x|))

def ExteriorEstimate (P : Product M v) :=
  ∀ i : ℕ, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a ∈ M.P.S, ∀ D, Label a D →
    ∀ x ∈ a.closed \ a.strip, M.r ≤ Metric.infDist x (frontier a.Ω) →
      Along a (M.P.Y a) (fun e => logD i (fun u => P.U e D u x - e.m x) h)
        (C*h^3/(h+|a.q x|))

lemma wall_estimate (P : Product M v) (hv : Calibrated v) : WallEstimate P := by
  intro i
  obtain ⟨C,hC,hc⟩ := edge_total P hv i
  obtain ⟨B,hB,hb⟩ := renorm M hC
  refine ⟨B,hB,?_⟩
  filter_upwards [RefBuild.small] with h hh d hd D hD z hz n hn s hs
  have hx := ((M.fits d hd).ray_in (M.P.compact.1 d hd) hz hn hs).1
  let q : Test M := ⟨d,hd,D,hD,z-s • n,hx,h,hh.1,hh.2.le⟩
  let T : Refs N := fun a F r x => logD i
    (fun u => P.U a F u x - a.m x - boundaryTerm a M.χb u z n s) r
  let f : Piece N := fun a F r x => logD i
    (fun u => P.f a F u x - a.d.m x - boundaryTerm a.d M.χb u z n s) r
  have he : Represents f T := by
    intro a F
    simp only [T,f,Product.U,family_site]
  exact q.along he fun g hg =>
    (hc (Test.probe ⟨q,g,hg⟩) rfl z hz n hn s hs rfl).mono (hb _)

lemma exterior_estimate (P : Product M v) (hv : Calibrated v) : ExteriorEstimate P := by
  intro i
  obtain ⟨C,hC,hc⟩ := outer_total P hv i
  obtain ⟨B,hB,hb⟩ := renorm M hC
  refine ⟨B,hB,?_⟩
  filter_upwards [RefBuild.small] with h hh d hd D hD x hx hs
  let q : Test M := ⟨d,hd,D,hD,x,hx.1,h,hh.1,hh.2.le⟩
  let T : Refs N := fun a F r y => logD i (fun u => P.U a F u y - a.m y) r
  let f : Piece N := fun a F r y => logD i (fun u => P.f a F u y - a.d.m y) r
  have he : Represents f T := by
    intro a F
    simp only [T,f,Product.U,family_site]
  exact q.along he fun g hg => (hc (Test.probe ⟨q,g,hg⟩) hx hs).mono (hb _)


end Corner.Verge
