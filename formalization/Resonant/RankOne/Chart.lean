module
public import Resonant.RankOne.Classical
public import Resonant.Isolate.Band

@[expose] public noncomputable section
namespace Corner.RankOne
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 380000
variable {N : ℕ} {d : Data N} {y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing Away Isolate
variable {B : Base N} {f g φ ψ : Field N} {u v w p q z : X B} {U F : Family N}
    {a b c k t ε s x : ℝ} {i j n : ℕ}
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {V₁ P₁ Q₁ W₁ : ι → X B} {α β κ : ι → ℝ} {flat : Bool}
variable {D T m : ℝ} {V : Normal} {Ω : Set (E N)} {M : ℕ} {θ : ℝ}


variable {W : ℝ × ℝ → Field N} {Y R₀ : ℝ → Line} {m' : Line} {H₀ : ℝ}

def field (W : ℝ × ℝ → Field N) (H₀ : ℝ) (t x : ℝ) := W (timeH H₀ t,x)
def graphG (B : Base N) (U : Family N) (i : ℕ) (H₀ s t : ℝ) := reducedG B U i (timeH H₀ t) s
def mass (B : Base N) (U : Family N) (i : ℕ) (H₀ t : ℝ) := moment (vector B U i (timeH H₀ t))
def height (B : Base N) (U : Family N) (i : ℕ) (H₀ s t x : ℝ) :=
  mass B U i H₀ t * graphG B U i H₀ s t x

def chart (B : Base N) (U : Family N) (i : ℕ) (H₀ s : ℝ) (F : Family N)
    (W : ℝ × ℝ → Field N) (Y : ℝ → Line) (m' : Line) (R₀ : ℝ → Line) : RealChart N :=
  ⟨value B U H₀ i,F,fun t x => field W H₀ t x - x • F t,
    graphG B U i H₀ s,Y,m',fun t y => lift U (timeH H₀ t) (field W H₀ t (R₀ t y))⟩

lemma chart_w (B : Base N) (U : Family N) (i : ℕ) (H₀ s : ℝ) (F : Family N)
    (W : ℝ × ℝ → Field N) (Y : ℝ → Line) (m' : Line) (R₀ : ℝ → Line) (t x : ℝ) :
    (chart B U i H₀ s F W Y m' R₀).w t x = field W H₀ t x :=
  add_sub_cancel ..

structure GraphPoint (B : Base N) (U : Family N) (i : ℕ) (H₀ s : ℝ) (F : Family N)
    (W : ℝ × ℝ → Field N) (t x : ℝ) : Prop where
  sec : SectionAt B U i (timeH H₀ t)
  good : Valid B U i (timeH H₀ t) s x
  vec : Realizes B (F t) (vector B U i (timeH H₀ t))
  cls : ClassicalField B.d (F t)
  joint : ∀ y ∈ B.d.closed, ContDiffAt ℝ ∞ (Function.uncurry F) (t,y)
  reg : ContDiffAt ℝ ∞ (response B U i s) (timeH H₀ t,x)
  repr : ∀ᶠ a in 𝓝 x, Represents B U i s W (timeH H₀ t,a)

namespace GraphPoint
variable (hg : GraphPoint B U i H₀ s F W t x)
include hg

lemma rep : Realizes B (field W H₀ t x) (profile B U i (timeH H₀ t) s x) :=
  hg.repr.self_of_nhds.1

lemma classical : ClassicalField B.d (field W H₀ t x) :=
  hg.sec.classical hg.good hg.vec hg.cls hg.rep hg.repr.self_of_nhds.spatial

lemma projection : Pairing B.d (F t) (field W H₀ t x - x • F t) = 0 :=
  (pair_rep hg.vec (hg.rep.sub (hg.vec.smul x))).symm.trans (hg.sec.orth hg.good)

lemma smoothG : ContDiffAt ℝ ∞ (Function.uncurry (graphG B U i H₀ s)) (t,x) :=
  hg.reg.comp (f := fun z : ℝ × ℝ => (timeH H₀ z.1,z.2)) (t,x)
    (((time_smooth _).contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd)

lemma smoothZ (hy : y ∈ B.d.closed) :
    ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × E N =>
      (field W H₀ p.1.1 p.1.2 - p.1.2 • F p.1.1) p.2) ((t,x),y) ∧
    AnalyticAt ℝ (fun b => (field W H₀ t b - b • F t) y) x := by
  let G := fun p : (ℝ × ℝ) × E N => ((timeH H₀ p.1.1,p.1.2),p.2)
  have hG : ContDiffAt ℝ ∞ G ((t,x),y) :=
    (((time_smooth _).contDiffAt.comp _ contDiffAt_fst.fst).prodMk
      contDiffAt_fst.snd).prodMk contDiffAt_snd
  have hw := (hg.repr.self_of_nhds.2 y hy).comp (f := G) ((t,x),y) hG
  have hv := (hg.joint y hy).comp (f := fun p : (ℝ × ℝ) × E N => (p.1.1,p.2))
    ((t,x),y) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact ⟨hw.sub (contDiffAt_fst.snd.mul hv),
    ((analytic_rep hg.good hg.repr hy).sub (contDiffAt_id.mul contDiffAt_const)).analyticAt⟩


lemma scalarGraph (hY : ContDiffAt ℝ ∞ (Function.uncurry Y) (t,x))
    (hpos : 0 < deriv (Y t) x) (hval : height B U i H₀ s t x = m' t + (Y t x)^2)
    (hinv : R₀ t (Y t x) = x) :
    ScalarGraph B.d U H₀ t x (chart B U i H₀ s F W Y m' R₀) := by
  unfold ScalarGraph
  simp only [chart_w]
  have he := hg.sec.project hg.good hg.vec hg.rep hg.classical
  refine ⟨sub_classical hg.classical (smul_field hg.cls _),hg.projection,he.1,
    fun _ hy => he.2 _ (subset_closure hy),hg.smoothG,(analytic hg.good).2.analyticAt,
    fun _ hy => hg.smoothZ hy,hY,hpos,?_,?_⟩
  · change cube B.d (F t) * graphG B U i H₀ s t x = _
    rw [← pair_cube hg.vec]
    exact hval
  · change Same B.d (lift U _ (field W H₀ t (R₀ t (Y t x)))) _
    rw [hinv]
    exact fun _ _ => rfl
end GraphPoint

end Corner.RankOne
