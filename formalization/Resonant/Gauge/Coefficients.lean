module
public import Resonant.Gauge.Central

@[expose] public noncomputable section
namespace Corner.Gauge
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C D : ℝ}
variable {N : ℕ} {d : Data N} {x y : E N} {f₀ : ℝ → Field N}
  {P : Pool N} {v : Normal} {R : Whorl.Branches P v}
  {d₀ : ι → Data N} {u : ι → E N} {B : ι → Field N}
  {b : ι → Spot P} {c : Sample.Path N} {D : Set (E N)}


lemma relax {a b : ℝ} {U : Data N → Field N} {K : Set (E N)}
    {L : Field N → ℝ} {Y : Set (Field N)} (h : AlongField d Y K U L a) (he : a ≤ b) :
    AlongField d Y K U L b := by
  refine ⟨h.1,h.2.1.trans he,fun g hg => ?_⟩
  obtain ⟨f,hf,hl⟩ := h.2.2 g hg
  exact ⟨f,hf,hl.trans he⟩

lemma coefficients (R : Whorl.Branches P v) : UniformCoefficients P.S P.Y (jets R) := by
  intro l j k
  obtain ⟨C,hC,h⟩ := (Face.test_bound R l k).surface Face.member Face.surface
    (Face.joint R l k) j
  let m := (l:ℤ)+1-k
  refine ⟨C*2^m.toNat,by positivity,fun d hd D hD y hy s => ?_⟩
  refine relax (h ⟨d,hd,D,hD,y,hy,s⟩) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (PulseEntry.compare_weight s m) hC.le

lemma common_jets (R : Whorl.Branches P v) (hd : d ∈ P.S) (hD : Label d D)
    {g : Field N} (hg : g ∈ P.Y d) (t : ℝ) (j : ℕ) (hy : y ∈ d.surface) (s : ℝ) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × E N) × ℝ =>
      jets R (vary d g z.1.1) D j z.1.2 z.2) ((t,y),s) :=
  jets_joint (c := ⟨⟨d,P.compact.1 _ hd⟩,g,P.directions.1 d hd g hg⟩) R hD j t hy s


end Corner.Gauge
