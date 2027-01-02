module
public import Resonant.Reference.Action

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y e : E N} {r h s t σ a b : ℝ} {i j k l n : ℕ}

/-- The third argument is s in the inner expansion, r in a physical trace.
A trace has a chosen side for the extension through r = 0. -/
inductive Mode
  | fast
  | trace (σ : ℝ)

def distVar : Mode → ℝ → Line
  | .fast => fun h s => h*s
  | .trace _ => fun _ r => r

def lineVar : Mode → ℝ → Line
  | .fast => fun _ s => s
  | .trace _ => fun h r => r/h

def sector : Mode → ℝ → Prop
  | .fast => fun _ => True
  | .trace σ => fun r => 0 ≤ σ*r

abbrev Coord (N : ℕ) := ℝ × E N × ℝ
abbrev TraceFn (N : ℕ) := Coord N → ℝ

def valid (d : Data N) (m : Mode) (h s : ℝ) := |distVar m h s| ≤ d.r₀ ∧ sector m s

inductive Letter (N : ℕ)
  | scale
  | base (e : E N)
  | line

def vector (m : Mode) (o : Letter N) (z : Coord N) : Coord N :=
  match o with
  | .scale => (z.1,0,0)
  | .base e => (0,e,0)
  | .line => match m with
    | .fast => (0,0,1)
    | .trace _ => 0

def stepD (m : Mode) (o : Letter N) (F : TraceFn N) (z : Coord N) :=
  fderiv ℝ F z (vector m o z)

variable {m : Mode} {F G : TraceFn N} {w u : ℝ → Line} {o : Letter N} {z : Coord N}

def OnTrace (d : Data N) (m : Mode) (p : Coord N → Prop) :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y ∈ d.surface, ∀ s, valid d m h s → p (h,y,s)

def TraceNear (d : Data N) (m : Mode) (F G : TraceFn N) :=
  OnTrace d m fun z => F =ᶠ[𝓝 z] G

def TraceReg (d : Data N) (m : Mode) (F : TraceFn N) :=
  OnTrace d m fun z => ContDiffAt ℝ ∞ F z

def TraceSize (d : Data N) (m : Mode) (w : ℝ → Line) (F : TraceFn N) :=
  ∃ C > 0, OnTrace d m fun z => |F z| ≤ C * |w z.1 z.2.2|

def Run (d : Data N) (m : Mode) (w : ℝ → Line) : ℕ → TraceFn N → Prop
  | 0,F => TraceReg d m F ∧ TraceSize d m w F
  | n+1,F => Run d m w n F ∧ ∀ o, Run d m w n (stepD m o F)

lemma vector_smooth (m : Mode) (o : Letter N) : ContDiffAt ℝ ∞ (vector m o) z := by
  cases o with
  | scale => exact contDiffAt_fst.prodMk contDiffAt_const
  | base => exact contDiffAt_const
  | line => cases m <;> exact contDiffAt_const

lemma step_smooth (hf : ContDiffAt ℝ ∞ F z) (m : Mode) (o : Letter N) :
    ContDiffAt ℝ ∞ (stepD m o F) z :=
  (hf.fderiv_right (by simp)).clm_apply (vector_smooth m o)

lemma TraceNear.step (he : TraceNear d m F G) (o : Letter N) :
    TraceNear d m (stepD m o F) (stepD m o G) := by
  filter_upwards [he] with h hh y hy s hs
  exact (hh _ hy _ hs).eventuallyEq_nhds.mono fun z hz => DFunLike.congr_fun hz.fderiv_eq _

lemma Run.down (hf : Run d m w (n+1) F) : Run d m w n F := hf.1
lemma Run.step (hf : Run d m w (n+1) F) (o : Letter N) : Run d m w n (stepD m o F) :=
  hf.2 o

lemma Run.reg (hf : Run d m w n F) : TraceReg d m F := by
  induction n with
  | zero => exact hf.1
  | succ n ih => exact ih hf.down

lemma Run.size (hf : Run d m w n F) : TraceSize d m w F := by
  induction n with
  | zero => exact hf.2
  | succ n ih => exact ih hf.down

lemma Run.congr (hf : Run d m w n F) (he : TraceNear d m F G) :
    Run d m w n G := by
  induction n generalizing F G with
  | zero =>
    obtain ⟨hr,C,hC,hb⟩ := hf
    refine ⟨?_,C,hC,?_⟩
    · filter_upwards [hr,he] with h hr he y hy s hs
      exact (hr y hy s hs).congr_of_eventuallyEq (he y hy s hs).symm
    · filter_upwards [hb,he] with h hh he y hy s hs
      exact (he y hy s hs).eq_of_nhds ▸ hh y hy s hs
  | succ n ih =>
    exact ⟨ih hf.down he,fun o => ih (hf.step o) (he.step o)⟩

end Corner.RefBuild
