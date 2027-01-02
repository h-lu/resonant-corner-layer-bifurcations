module
public import Resonant.JetPull.Tube

@[expose] public noncomputable section
namespace Corner.JetPull
open Set Filter Topology Metric MeasureTheory TopologicalSpace Away Mixed Isolate
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 430000
variable {ι X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x y : X} {f : X → Y} {R : Regime ι} {a w : ι → X} {F : ι → X → Y} {G : ι → Y → Z}
  {n k : ℕ} {b : Bool} {M r h : ℝ}
open Physical Folds Crossing Outside
variable {N : ℕ} {d e : Data N} {B : Base N} {v : Normal} {D S T : Set (E N)}
  {U V : Family N} {σ : ι → ℝ} {ξ : ι → E N}
variable {A : Line} {g : ℝ × ℝ → E N}
variable {p : ι → Space} {u : ι → Slot}

namespace Panel
variable (P : Panel d D g A)
include P

lemma normal (hd : Geometry d) (hD : Label d D) :
    ContDiff ℝ ∞ (d.normal ∘ g) ∧ Repeat (d.normal ∘ g) :=
  ⟨contDiff_iff_contDiffAt.mpr fun q =>
      (Zoom.normal_inf hd (hD.1 (P.mem q))).comp _ P.smooth.contDiffAt,
    fun x t => congrArg d.normal (P.per.1 x t),fun x t => congrArg d.normal (P.per.2 x t)⟩

lemma path (hd : Geometry d) (hD : Label d D) (H : Window R p) (n : ℕ) :
    Path R p false n (physical d g A R) := by
  obtain ⟨hs,hp⟩ := P.normal hd hD
  have hA := (repeat_fst P.cyc).path (P.scale.comp contDiff_fst) R p n
  have hr := (H.clock n).mul (hA.mul (H.vertical n))
  exact (H.time n).prod ((P.per.path P.smooth R p n).add ((hp.path hs R p n).smul hr))

lemma evaluate (hv : Calibrated v) (hd : Geometry d) (hD : Label d D)
    (hS : Label d S) (hu : Reference v d S U) (H : Window R p) (n : ℕ) :
    Path R p false n (field d U g A R) :=
  chain (F := physical d g A R) (G := timed d U R)
    (timed_path (B := ⟨d,hd⟩) hv hS hu H.zero (H.interior hd hD P) n) (P.path hd hD H n)

lemma controlled (hv : Calibrated v) (hd : Geometry d) (hD : Label d D)
    (hS : Label d S) (hu : Reference v d S U) (ht : Tube R u) :
    Controlled R (fun i => ((0:ℝ),u i)) (field d U g A R) :=
  fun _ hw n => P.evaluate hv hd hD hS hu (ht.near hw) n

end Panel

end Corner.JetPull
