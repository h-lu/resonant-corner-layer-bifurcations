module
public import Resonant.ShapeBox.Correction

@[expose] public noncomputable section
namespace Corner.ShapeBox
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Away Mixed JetPull Strip
open ShapeStrip ShapeCut ShapeKinetic ShapeSlide
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {ι : Type} {R : Regime ι} {p : ι → Plane} {d : ι → ℝ}
  {S : Scale} {i j : Axis} {m n k : ℕ} {ρ h t z x C : ℝ} {q : Plane}
  {v : Normal} {P : Revolution} {B : Block v P} {U : ShapeODE.Profile}
  {F : ι → ShapeCut.Box → ℝ}

abbrev Hub := Plane × Orbit.Param

def embed (p : Plane) (y : Hub) : ShapeCut.Box := (y.1.2,y.1.1,y.2.1+p)
def shift (d : ι → ℝ) (R : Regime ι) (l : ι) (y : Hub) : Plane :=
  (d l * Real.exp y.1.2,R.h l * Real.exp y.1.1)

lemma embed_zero (p : Plane) : embed p 0 = (0,0,p) := by simp [embed]

lemma shift_zero (d : ι → ℝ) (R : Regime ι) (l : ι) : shift d R l 0 = (d l,R.h l) :=
  by simp [shift]

lemma shift_smooth (d : ι → ℝ) (R : Regime ι) (l : ι) : ContDiff ℝ ∞ (shift d R l) :=
  (contDiff_const.mul contDiff_fst.snd.exp).prodMk (contDiff_const.mul contDiff_fst.fst.exp)

lemma hub (R : Regime ι) (n : ℕ) : Path R (fun _ => (0:Hub)) false n (fun _ x => x) :=
  identity (Cost.const R (0:Hub)) n

lemma embed_path (H : Sample B R d p) (n : ℕ) :
    Path R (fun _ => (0:Hub)) false n (fun l => embed (p l)) := by
  have hf := (hub R n).clm (ContinuousLinearMap.fst ℝ Plane Orbit.Param)
  have hg := ((hub R n).clm (ContinuousLinearMap.snd ℝ Plane Orbit.Param)).clm
    (ContinuousLinearMap.fst ℝ Plane ℝ)
  exact (hf.clm (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
    ((hf.clm (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (hg.add (Run.fixed (H.cost_z.prod H.cost_x))))

lemma center (hd : ∀ᶠ l in R.l, d l ∈ interior B.K) :
    Sample B R d (fun _ => 0) := by
  refine ⟨hd,Eventually.of_forall fun _ => ?_,Eventually.of_forall fun _ => ?_⟩
  · change |(0:ℝ)| ≤ _
    rw [abs_zero,Rlog]; positivity
  exact ⟨le_rfl,Meridian.positive.le⟩

lemma data (hd : ∀ᶠ l in R.l, d l ∈ interior B.K) :
    OperatorJets.DataAt B R (fun _ => (0:Hub)) (shift d R) (fun _ => Prod.snd) := by
  refine ⟨?_,Eventually.of_forall fun _ => rfl,?_,fun n =>
    (hub R n).clm (ContinuousLinearMap.snd ℝ Plane Orbit.Param)⟩
  · filter_upwards [hd,R.down.eventually B.open_at] with l hl hh
    rw [shift_zero]
    exact ⟨hh _ hl,Eventually.of_forall fun _ => (shift_smooth d R l).contDiffAt,
      Eventually.of_forall fun _ => contDiffAt_snd⟩
  intro n
  have hs := center hd
  refine chain (G := place d R) ?_ (embed_path hs n)
  simp only [embed_zero]
  exact hs.place_path n

def field (B : Block v P) (S : Scale) (d : ι → ℝ) (R : Regime ι) (i j : Axis)
    (p : ι → Plane) (l : ι) (y : Hub) :=
  OperatorJets.shifted B S i j (shift d R l) Prod.snd y (p l)

lemma sample (H : Sample B R d p) (hs : S.L.potential = v.lower) (i j : Axis) (n : ℕ) :
    Path R (fun _ => (0:Hub)) false n (field B S d R i j p) := by
  refine chain (G := patch B S d R i j) ?_ (embed_path H n)
  simp only [embed_zero]
  exact H.correction hs i j n

end Corner.ShapeBox
